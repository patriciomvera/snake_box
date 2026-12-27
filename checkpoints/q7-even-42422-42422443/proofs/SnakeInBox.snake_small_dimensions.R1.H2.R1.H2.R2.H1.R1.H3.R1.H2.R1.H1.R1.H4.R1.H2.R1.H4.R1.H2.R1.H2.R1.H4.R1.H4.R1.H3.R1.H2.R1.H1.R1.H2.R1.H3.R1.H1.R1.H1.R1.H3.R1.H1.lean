import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s31746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227955) (lf 93467883945996) (lf 57349)) (node (lf 10805813393) (lf 10469212184) (lf 990899677946413124) (lf 10805813393)) (node (lf 43435743043599) (lf 864791189114060854) (lf 43435743043599) (lf 43435743043599)) (node (lf 1925227) (lf 1004400583371014164) (lf 1925227) (lf 1925227))) (node (node (lf 92918464454791) (lf 3375457) (lf 108861583835156) (lf 92918464454791)) (node (lf 59927477723149) (lf 116553870311448) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852499029) (lf 981890277923455040) (lf 7852499029) (lf 7852499029)) (node (lf 141303419347177) (lf 13289119814) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 79724190736521) (lf 13086851096) (lf 8707664936990316838954) (lf 79724190736521)) (node (lf 16711622839) (lf 954848888547278876) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057755) (lf 1117009263874179148) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 1004411581708681284) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 1008922877850550356) (lf 936846584397135922) (lf 12550643867)) (node (lf 11953868503918561476612) (lf 954863182198259756) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1876163) (lf 747672311309844488) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 7453115184498247565320) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597579) (lf 3350935) (lf 7748434228663000907788) (lf 1597579)) (node (lf 56628540137479) (lf 95660598984728) (lf 56628540137479) (lf 56628540137479)) (node (lf 53331750412365) (lf 7822347328837284118582) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941613) (lf 990873288258060308) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3309929) (lf 8707691946493453205524) (lf 13624254603)) (node (lf 1466419) (lf 1117010363385823256) (lf 1466419) (lf 1466419)) (node (lf 117112082825364) (lf 9150666030031676768320) (lf 117112082825364) (lf 117112082825364)) (node (lf 7718199347) (lf 15571083368) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422773267) (lf 1116999920441557020) (lf 12348522552) (lf 3422773267)) (node (lf 102816351084699) (lf 819747494782402600) (lf 102816351084699) (lf 102816351084699)) (node (lf 105181121531399715726983196) (lf 7896161339924160348238) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 68727732084845) (lf 1004417079401119814) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663780156267462668) (lf 963849490866044944) (lf 8707854092572713254962) (lf 85837127663780156267462668)) (node (lf 118211393151111) (lf 13825065004) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241477) (lf 909801897895477256) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 8707610875103090622472) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 7674728317161321299980) (lf 13221601413)) (node (lf 31338833174537) (lf 1008901980485435416) (lf 31338833174537) (lf 31338833174537)) (node (lf 131956429430990) (lf 9150449853951027707962) (lf 131956429430990) (lf 131956429430990)) (node (lf 131957302051044) (lf 1004423674323501094) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 86321394720907) (lf 3228021) (lf 8560280123490093989908) (lf 86321394720907)) (node (lf 12349489300) (lf 954848888547016732) (lf 12349489300) (lf 12349489300)) (node (lf 6510272597) (lf 136353267253326) (lf 6510272597) (lf 6510272597)) (node (lf 2023543) (lf 1062972119552196658) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 1008913531129298998) (lf 15570108476) (lf 10182981044251920580612)) (node (lf 68723839311901) (lf 105564391079976) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135028616763703452) (lf 8855401042256591503444) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105000063196) (lf 1062960569982378058) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 270351) (lf 7822284257551779889168) (lf 7748569360841078079544) (lf 270351)) (node (lf 129206509461643) (lf 981901273039798316) (lf 129206509461643) (lf 129206509461643)) (node (lf 15638257831) (lf 14966423564) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 7231925392399170682888) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3342675) (lf 1062926485658894348) (lf 11208351879)) (node (lf 32438747504683) (lf 12885426200) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361377491) (lf 8855446063959214129210) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911055) (lf 1004418177033715754) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 3408255) (lf 891803990382575654) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 105563585773596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 138553095848026) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147509) (lf 990893079467360312) (lf 8121147509) (lf 8121147509))) (node (node (lf 14429642899) (lf 16107724912) (lf 115462680232016) (lf 14429642899)) (node (lf 11806492703664705568800) (lf 1134999473396219944) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 141302345474257) (lf 9298276023513268551766) (lf 141302345474257) (lf 141302345474257)) (node (lf 2056415) (lf 122609640308818) (lf 2056415) (lf 2056415))) (node (node (lf 1564823) (lf 9150512881256066826256) (lf 1062970465587003452) (lf 1564823)) (node (lf 51132727140421) (lf 9150422825756193669166) (lf 51132727140421) (lf 51132727140421)) (node (lf 13282196222757368004648) (lf 1004417075508805644) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522847) (lf 8707745983091911983112) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155655) (lf 3359031) (lf 107761535320076) (lf 155655)) (node (lf 15100813457) (lf 1134992876326060056) (lf 8707773038774536716358) (lf 15100813457)) (node (lf 114912858300615) (lf 9298023804341949300790) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255266859) (lf 122605479100436) (lf 8255266859) (lf 8255266859))) (node (node (lf 92368171745412) (lf 3490145) (lf 120956211920916) (lf 92368171745412)) (node (lf 25841409253391) (lf 131948912148504) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852433429) (lf 1135012667535753280) (lf 7852433429) (lf 7852433429)) (node (lf 9445818464107210014928) (lf 13556768842) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114908697043081) (lf 119859854393368) (lf 882798990016872490) (lf 114908697043081)) (node (lf 16711688377) (lf 1134992876326453276) (lf 16711688377) (lf 16711688377)) (node (lf 51133398229021) (lf 1117010363385823308) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255135803) (lf 1004417079266902084) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 1080981571400237142) (lf 1062947375842558002) (lf 12550627467)) (node (lf 125358554259650) (lf 12482723884) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990891) (lf 9127583752) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 8707493781512778776584) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3473729) (lf 828739301277106188) (lf 872488965)) (node (lf 96218610196615) (lf 360472) (lf 96218610196615) (lf 96218610196615)) (node (lf 53331750412305) (lf 9150539923744552026166) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727060930637) (lf 1062972117538930708) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624369291) (lf 3260781) (lf 81371645575188) (lf 13624369291)) (node (lf 12282388627) (lf 1135026961187029016) (lf 12282388627) (lf 12282388627)) (node (lf 5839151175) (lf 14227767372) (lf 5839151175) (lf 5839151175)) (node (lf 16846315699) (lf 15839518828) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 1116999921246863400) (lf 114361557975096) (lf 12013707411)) (node (lf 1126004372998078634) (lf 1008898681950535720) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709890977949) (lf 9298113889528636407886) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329235005) (lf 1004423676470984774) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572230797) (lf 7822122127965194256400) (lf 1044936275599523896) (lf 121506572230797)) (node (lf 1035945575395639430) (lf 15033172012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876165) (lf 1044940126038065160) (lf 1876165) (lf 1876165)) (node (lf 3178761) (lf 7231889363602151653384) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3195211) (lf 882782500563746828) (lf 1105927)) (node (lf 12416524455) (lf 12214255640) (lf 12416524455) (lf 12416524455)) (node (lf 1080987069898670224) (lf 131953878499386) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584211051) (lf 12819185706) (lf 7584211051) (lf 7584211051))) (node (node (lf 79174300680324) (lf 3252619) (lf 97867675353126) (lf 79174300680324)) (node (lf 93696104730989123407757334) (lf 9297942725255005323292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510272537) (lf 123159530176596) (lf 6510272537) (lf 6510272537)) (node (lf 7986667575) (lf 882810542673657912) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670547) (lf 13087752250) (lf 114362363281476) (lf 117108525670547)) (node (lf 516155) (lf 8855301938875533361192) (lf 516155) (lf 516155)) (node (lf 778331) (lf 8855446078252865290324) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 945870277333106768) (lf 1056863) (lf 1056863))) (node (node (lf 778255) (lf 116557896908816) (lf 8707908139066776682552) (lf 778255)) (node (lf 1053962173196812426) (lf 1008923970718318636) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781927) (lf 828739303625916428) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 8707664918298619166728) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3277145) (lf 7231889370199221420052) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 1080969471201902616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206032956583854226) (lf 12885524544) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 62129856946281) (lf 122606955954218) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706443) (lf 107212047581200) (lf 11408998442) (lf 13892706443)) (node (lf 66524816023607) (lf 8855301932278463594524) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 136355548954736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306077753) (lf 107758515421244) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 963870385950048390) (lf 116561319460940) (lf 13959594064) (lf 963870385950048390)) (node (lf 140750441922720) (lf 8855419032465845207080) (lf 140750441922720) (lf 140750441922720)) (node (lf 1153045214564941984) (lf 9150666047623862812768) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023615) (lf 122610311397468) (lf 2023615) (lf 2023615))) (node (node (lf 8191210140627507527822) (lf 8265105194513416765456) (lf 7453376426261984362564) (lf 8191210140627507527822)) (node (lf 51132727140365) (lf 11677564974) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789404841) (lf 1004423672578670604) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162411) (lf 945830696323792904) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3309881) (lf 115458116829196) (lf 1106053)) (node (lf 417827) (lf 864783491727163416) (lf 8707809069770579001418) (lf 417827)) (node (lf 131405532717255) (lf 123157516910646) (lf 131405532717255) (lf 131405532717255)) (node (lf 15906726091) (lf 891794096455729172) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 3228003) (lf 7231925398996240449556) (lf 1006739467)) (node (lf 96218744414351) (lf 981897974504865816) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 8265096213702441074752) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731804368) (lf 14966980688) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7674566190327676371080) (lf 878294296783290396) (lf 11945869362) (lf 7674566190327676371080)) (node (lf 1531963) (lf 8855392004271011168284) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 1117012562409111628) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 1004423676336767044) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944730714125) (lf 1080987068958376032) (lf 8707746006181656166450) (lf 15944730714125)) (node (lf 1630279) (lf 1116994970222805036) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 828737104602660872) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 666607515668217864) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 8117396131735627300876) (lf 4630618117)) (node (lf 127004935774343) (lf 123151745122328) (lf 127004935774343) (lf 127004935774343)) (node (lf 62127843418129) (lf 9298167919530025418806) (lf 62127843418129) (lf 62127843418129)) (node (lf 110016824881924623630630988) (lf 1004400584578973734) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 24740957921293) (lf 3375473) (lf 8560172037099036901396) (lf 24740957921293)) (node (lf 16308920467) (lf 1117024657037197336) (lf 16308920467) (lf 16308920467)) (node (lf 118211661586583) (lf 16107044940) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867109) (lf 122607492366386) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013756563) (lf 138546787147820) (lf 129754720993336) (lf 12013756563)) (node (lf 35738222026797) (lf 7084369471799921393704) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218709) (lf 8855419053356566134862) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852565098911132447113276) (lf 108864469893190) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506572181645) (lf 9150341744470226436112) (lf 7674728341350577111096) (lf 121506572181645)) (node (lf 58829979639883) (lf 113254932774956) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274567) (lf 122604674252808) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 101164197019656) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 8117477196528920117260) (lf 4764803079)) (node (lf 128105521160359) (lf 1116992771199516696) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033618214931) (lf 1135009369000869946) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449927759) (lf 105014769451050) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 3375485) (lf 108862791794726) (lf 1171471)) (node (lf 135802102669479) (lf 9297978754052024352796) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120868889) (lf 119861129461846) (lf 8120868889) (lf 8120868889)) (node (lf 16712130743) (lf 1004411580903374904) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295474325) (lf 622659) (lf 13154287684) (lf 14295474325)) (node (lf 1564859) (lf 116559507521576) (lf 1564859) (lf 1564859)) (node (lf 1827035) (lf 9298239993616737894484) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 1062963868517261392) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319055) (lf 131951059927056) (lf 909834881834975292) (lf 1319055)) (node (lf 59928820162635) (lf 1117015860944044076) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528037642343) (lf 882782499154460684) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440925) (lf 909801896486076424) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541666164741) (lf 3440987) (lf 7748398204264028389396) (lf 22541666164741)) (node (lf 102266259726474) (lf 13825064984) (lf 102266259726474) (lf 102266259726474)) (node (lf 5704933445) (lf 119859653066816) (lf 5704933445) (lf 5704933445)) (node (lf 13577380161132323242088) (lf 12348809272) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 1008913528579162128) (lf 115460130095146) (lf 7600842263877932630150)) (node (lf 35737953443865) (lf 113260167282716) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733373595) (lf 963883575726948428) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456441) (lf 111057050353724) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214797321) (lf 136352529055820) (lf 14764900444) (lf 2214797321)) (node (lf 614467) (lf 9298239969427482083368) (lf 614467) (lf 614467)) (node (lf 942181) (lf 122606687084582) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 129757338304620) (lf 2105473) (lf 2105473))) (node (node (lf 4362346525) (lf 8265123208911926280208) (lf 8707773037675025088580) (lf 4362346525)) (node (lf 59928551661581) (lf 123156980039726) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 105012756643852) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391789) (lf 1062924286635638792) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 9396191244) (lf 1138823)) (node (lf 1368103) (lf 1008898681950502936) (lf 990907374527807570) (lf 1368103)) (node (lf 8781650092566125297806) (lf 954863182198439990) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846250187) (lf 936830092729516052) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3457383) (lf 828743699323617300) (lf 5033517067)) (node (lf 1071961176664260774) (lf 1080980466318344216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330671253) (lf 8265105220901695832128) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679251) (lf 14765514844) (lf 7852679251) (lf 7852679251))) (node (node (lf 936836693155217544) (lf 927848736091652124) (lf 120958225186866) (lf 936836693155217544)) (node (lf 67623924949035) (lf 8855446047466539712540) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556749) (lf 1135030259721961548) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846250171) (lf 1062972120760156228) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569877) (lf 756683904919994384) (lf 8707800049377184710706) (lf 51131384569877)) (node (lf 12027736546106338197510) (lf 1008911876090232876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852630117) (lf 882780300131205128) (lf 7852630117) (lf 7852630117)) (node (lf 17248821441) (lf 8559955857719852957704) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1122437) (lf 3293509) (lf 882782497342455820) (lf 1122437)) (node (lf 1035923583082487942) (lf 819750793317302296) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132506252353743) (lf 105565599039546) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104396091627) (lf 1004413778718703654) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42334217805837) (lf 3506545) (lf 8560199058696801173524) (lf 42334217805837)) (node (lf 1515699) (lf 92369446043676) (lf 1515699) (lf 1515699)) (node (lf 999917328870719638) (lf 117661569302606) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13724936103172250681428) (lf 909824987639660594) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 46731190542357) (lf 1008913530592428078) (lf 13556596796) (lf 46731190542357)) (node (lf 68723570860077) (lf 9150404808059149271080) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232520916) (lf 9150666037728258162766) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1153060609606910172) (lf 945866978798223434) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 990879889489084556) (lf 9150404794865009737744) (lf 8707746009480191049784) (lf 990879889489084556)) (node (lf 99740291233316286277107722) (lf 131948912148524) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 108203214782563847118569510) (lf 1004393985764278284) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375377) (lf 127552476479496) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3162451) (lf 8707800028486463782924) (lf 9597689991)) (node (lf 15637749897) (lf 102259682131992) (lf 15637749897) (lf 15637749897)) (node (lf 102158438020455122562727954) (lf 8265123232001670463546) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194319) (lf 909832139498405930) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154239495) (lf 3506557) (lf 11141021734) (lf 3154239495)) (node (lf 7010591510958326464662) (lf 7822257242551085383708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900407449786155032) (lf 138552827412566) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16577781943) (lf 936853738202202168) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 14362001443) (lf 120959835799626) (lf 3691192343)) (node (lf 35738222010401) (lf 136350717116456) (lf 35738222010401) (lf 35738222010401)) (node (lf 6510321745) (lf 9150593984532266614870) (lf 6510321745) (lf 6510321745)) (node (lf 2105567) (lf 1004423677276291154) (lf 2105567) (lf 2105567))) (node (node (lf 1269903) (lf 981863889644388368) (lf 1062957271447273532) (lf 1269903)) (node (lf 42336231399437) (lf 1135043453861691436) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642281) (lf 1004411577950584844) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 74774575808520) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740061023700435124228) (lf 3244381) (lf 97866467393556) (lf 9740061023700435124228)) (node (lf 1053944579064422538) (lf 15033171992) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327135158341) (lf 138551351017536) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380161132188991568) (lf 1826876) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10035389073414974177288) (lf 107214597963800) (lf 11409457194) (lf 10035389073414974177288)) (node (lf 11511308765289750265880) (lf 123155772080156) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956382669815962) (lf 963886874261880908) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754200477880) (lf 122610311200828) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 6107144219) (lf 1080977167783411747) (lf 828760191998033970) (lf 6107144219)) (node (lf 1663171) (lf 837769590141796396) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 129755190755423) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 6567671468958578475016) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830169) (lf 85764859985944) (lf 936856482417868868) (lf 6509830169)) (node (lf 1695823) (lf 954858784151928878) (lf 1695823) (lf 1695823)) (node (lf 1080992019110461608) (lf 765693306889125908) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457327) (lf 7231790286609372577804) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 97865930522636) (lf 90117)) (node (lf 12953329821) (lf 954848888546885656) (lf 8707908145663846449220) (lf 12953329821)) (node (lf 100949364644900102929465414) (lf 8265006136212335362102) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976939) (lf 860288693830090772) (lf 7449976939) (lf 7449976939))) (node (node (lf 92918464454789) (lf 3408225) (lf 111060607123476) (lf 92918464454789)) (node (lf 11068532865973856059404) (lf 117653516156952) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6241820693) (lf 1008911876090331200) (lf 6241820693) (lf 6241820693)) (node (lf 132507057856721) (lf 13288333382) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114908697059469) (lf 113262784528408) (lf 7231952432688632627242) (lf 114908697059469)) (node (lf 106115288719529) (lf 963856087936237596) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555816989) (lf 1135023662652096588) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 909834883244310596) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 1117009268907638868) (lf 945853783786094642) (lf 14698127515)) (node (lf 11953940561512599404548) (lf 1008906378532012076) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925351) (lf 1004393985495842824) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 7674476113383164837896) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597587) (lf 3375425) (lf 8117369110137863028748) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 100059182366744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434573) (lf 9150512902146787754038) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930667) (lf 1004423673115541524) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476787339) (lf 3342697) (lf 882786895388966932) (lf 11476787339)) (node (lf 11289920813158002606098) (lf 1008926169741606936) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 990909030104334484) (lf 9298239982621621616704) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880275) (lf 15838576703) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 1135014318951071772) (lf 107764488110136) (lf 5570453523)) (node (lf 138001260109995) (lf 864783491727196200) (lf 138001260109995) (lf 138001260109995)) (node (lf 105181121531399715324264476) (lf 8043735292514105196622) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 70926889558125) (lf 1004418178912763974) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663781805736230924) (lf 1008885487810838544) (lf 8707908135768241799218) (lf 85837127663781805736230924)) (node (lf 1035945575865442498) (lf 14227767340) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1908965) (lf 945830694914506760) (lf 1908965) (lf 1908965)) (node (lf 3219847) (lf 93467615510536) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1220741) (lf 3293511) (lf 7748515293456293724172) (lf 1220741)) (node (lf 57728185999399) (lf 1116988373152940056) (lf 57728185999399) (lf 57728185999399)) (node (lf 123159329751184) (lf 9298023806540972556346) (lf 123159329751184) (lf 123159329751184)) (node (lf 138554573168874) (lf 1044957720237375526) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 86321394720901) (lf 3277173) (lf 8707854076080038838292) (lf 86321394720901)) (node (lf 1499191) (lf 1008892084880769052) (lf 1499191) (lf 1499191)) (node (lf 8120885333) (lf 138552290541646) (lf 8120885333) (lf 8120885333)) (node (lf 8121147479) (lf 122607492825138) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 1080971125167358006) (lf 15838576700) (lf 10182981046450943836164)) (node (lf 68723570745373) (lf 864783492532666408) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135030266232471708) (lf 9150548947436481200212) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 140754468831452) (lf 1062972121162809418) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 778273) (lf 9150449830861283524624) (lf 8707800052675719594040) (lf 778273)) (node (lf 1053962173398212802) (lf 1008922871206674476) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911047) (lf 801717705861644300) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 7674647250169005228040) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3178841) (lf 91269397528596) (lf 13355835527)) (node (lf 25841543503883) (lf 105558217064472) (lf 25841543503883) (lf 25841543503883)) (node (lf 8929206034056162730178) (lf 9150593969139103825978) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040911023) (lf 1004423674591936554) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 3473791) (lf 1062940778772791334) (lf 11745239183)) (node (lf 1515577) (lf 864776895462899740) (lf 1515577) (lf 1515577)) (node (lf 67626206978123) (lf 131956428636256) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528440295481) (lf 1004423675531460664) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282159239) (lf 16644595832) (lf 120960238452816) (lf 12282159239)) (node (lf 106115624272032) (lf 8855392010868080934952) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709890896033) (lf 8855446081551400173658) (lf 123709890896033) (lf 123709890896033)) (node (lf 2056383) (lf 1044956066809110620) (lf 2056383) (lf 2056383))) (node (node (lf 1826967) (lf 9298086833846011674640) (lf 1062977062656868412) (lf 1826967)) (node (lf 59928820162629) (lf 105564793733166) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282196226605860044840) (lf 945832893937762316) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162407) (lf 882780301540491272) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 108861046964236) (lf 155659)) (node (lf 15101075617) (lf 92361929850904) (lf 1062958371496099910) (lf 15101075617)) (node (lf 131405666967755) (lf 12214435894) (lf 131405666967755) (lf 131405666967755)) (node (lf 7181262891) (lf 882786897200971796) (lf 7181262891) (lf 7181262891))) (node (node (lf 92368641532038) (lf 3514795) (lf 127553281785876) (lf 92368641532038)) (node (lf 11142328850567594852390) (lf 136347495530520) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672045637) (lf 8043708263219759530048) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153054011731837160) (lf 14966931530) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 114909770817677) (lf 123158389325848) (lf 7453367404769078444074) (lf 114909770817677)) (node (lf 16711622825) (lf 8043708243428550230044) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605853) (lf 1135024762163740748) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 945863680263340100) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 1117010368419266646) (lf 7674728338052042227762) (lf 14698373275)) (node (lf 116561454579844) (lf 102259682132012) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925315) (lf 14966390792) (lf 1925315) (lf 1925315)) (node (lf 17249050849) (lf 630578722407284744) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 7231952416195958210572) (lf 1409359877)) (node (lf 127005338443943) (lf 5100634136) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843434513) (lf 8265105215404137693238) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727060930605) (lf 122605479559188) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624500363) (lf 3309933) (lf 7453367392674450538516) (lf 13624500363)) (node (lf 16308953267) (lf 1080987063388209176) (lf 16308953267) (lf 16308953267)) (node (lf 7986667591) (lf 14362001484) (lf 7986667591) (lf 7986667591)) (node (lf 16309182643) (lf 1564788) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 13086851116) (lf 115461069619256) (lf 14161191059)) (node (lf 1126004372998078618) (lf 1080956277062205480) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053766869) (lf 8855401038958056620110) (lf 139103053766869) (lf 139103053766869)) (node (lf 68726792364093) (lf 1062958376529264710) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521223348365) (lf 7895909104260166680592) (lf 1062950674377441336) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 16107044908) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 1044909887320743944) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 7453250292487068925960) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3244363) (lf 7453376395475658784780) (lf 1006706695)) (node (lf 11342766217) (lf 100060658843672) (lf 11342766217) (lf 11342766217)) (node (lf 131956429430928) (lf 136351925076026) (lf 131956429430928) (lf 131956429430928)) (node (lf 7584211047) (lf 11409285162) (lf 7584211047) (lf 7584211047))) (node (node (lf 85771571798154) (lf 3449251) (lf 101166210285606) (lf 85771571798154)) (node (lf 93696104730988573316399126) (lf 7084369465202851627036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120885273) (lf 131955623329876) (lf 8120885273) (lf 8120885273)) (node (lf 16712130803) (lf 882806688410271800) (lf 16712130803) (lf 16712130803))) (node (node (lf 14295408787) (lf 1116999922454822970) (lf 120959433146436) (lf 14295408787)) (node (lf 516151) (lf 9150449844055423057960) (lf 516151) (lf 516151)) (node (lf 778327) (lf 9150593983432754987092) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 1004418179583852624) (lf 1007727) (lf 1007727))) (node (node (lf 86441664369572614215221262) (lf 117657408552976) (lf 1044936276405190712) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 1117010363385823276) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15503777959) (lf 1004403881369075724) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 828737102253850632) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7305658333200028598407) (lf 3293529) (lf 7305676346494193844244) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 1116998268757737496) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 113262583201856) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926084186217) (lf 12819251250) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11745222791) (lf 13087408144) (lf 107763548586026) (lf 11745222791)) (node (lf 31339772715033) (lf 9150449837458353291292) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357895706) (lf 138554572243056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121131065) (lf 122608700391484) (lf 8121131065) (lf 8121131065))) (node (node (lf 31337759285257) (lf 117660831105100) (lf 129756465823826) (lf 31337759285257)) (node (lf 1153027620231119008) (lf 8855446054063609479208) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746397716005126304) (lf 9298240000213807661152) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1958111) (lf 1062977062656868447) (lf 1958111) (lf 1958111))) (node (node (lf 1318945) (lf 8855401004873196158992) (lf 7674755369545411149892) (lf 1318945)) (node (lf 59928820162573) (lf 113261375242286) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915945) (lf 1044912086343999500) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244331) (lf 8707854069482969071624) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 120955675049996) (lf 1138821)) (node (lf 1384581) (lf 11274616856) (lf 1062960570519355466) (lf 1384581)) (node (lf 113813078204559) (lf 131953610063926) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906726059) (lf 1004411578487455764) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 3260771) (lf 7453286327881157722132) (lf 2885787659)) (node (lf 131403384971431) (lf 1008919572671741976) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330785989) (lf 8855392024062220468288) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153054011597586640) (lf 14094426194) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 936828446616682632) (lf 878301993364799516) (lf 107764085456946) (lf 936828446616682632)) (node (lf 33539064487979) (lf 9150539909450900865052) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057741) (lf 1135026961187029068) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846315739) (lf 1044942878508122180) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537051025429) (lf 1117015865977405536) (lf 7748569357542543196210) (lf 33537051025429)) (node (lf 47834057990151) (lf 12885426220) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315726437) (lf 74771019038728) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 7231790284410349322248) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 8560117989505461846028) (lf 4630683653)) (node (lf 100617059360903) (lf 131948911886360) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192721) (lf 9150666024534118629430) (lf 62128917192721) (lf 62128917192721)) (node (lf 110016824881924623630630956) (lf 1004403883113906214) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 42333143965709) (lf 3408241) (lf 8707745989688981749780) (lf 42333143965709)) (node (lf 102816619585683) (lf 1135039055815114776) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164759) (lf 16643981388) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727597867093) (lf 882803389875388466) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161240211) (lf 138551552344108) (lf 12348981304) (lf 14161240211)) (node (lf 35738222026781) (lf 100066832859176) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890928797) (lf 9150566958536455831630) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792886373586534460) (lf 122608835002438) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 720662262378037388) (lf 9664036880) (lf 7748515317645549535288) (lf 720662262378037388)) (node (lf 99740291233317385855918146) (lf 116553870311468) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7047274535) (lf 666609717040283660) (lf 7047274535) (lf 7047274535)) (node (lf 3178765) (lf 9127297032) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3359055) (lf 8707773006888699510796) (lf 2617368583)) (node (lf 128104447402121) (lf 1135007169977434136) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438020456222141603906) (lf 8265096210403906191418) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449731119) (lf 122606955495466) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 3391869) (lf 114360350015526) (lf 3154255887)) (node (lf 100617327796375) (lf 7084387479601361141788) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967193) (lf 123159664394326) (lf 8120967193) (lf 8120967193)) (node (lf 16577880279) (lf 909832140437930040) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295408773) (lf 1597516) (lf 114362497499206) (lf 14295408773)) (node (lf 1564855) (lf 117659019165736) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 8265123247394833252438) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 1062972121565462608) (lf 2105595) (lf 2105595))) (node (node (lf 1564833) (lf 136349106503696) (lf 945863679390810172) (lf 1564833)) (node (lf 44535388921869) (lf 1135030259721961516) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454243881) (lf 1004410478438940684) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473693) (lf 945830694041911304) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541666230281) (lf 3490139) (lf 8117333085738890510356) (lf 22541666230281)) (node (lf 128655344124075) (lf 14227767320) (lf 128655344124075) (lf 128655344124075)) (node (lf 7852433491) (lf 123158187999296) (lf 7852433491) (lf 7852433491)) (node (lf 13577312605488510992464) (lf 14966784056) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1187857) (lf 1116999919636250640) (lf 120957688315946) (lf 1187857)) (node (lf 66524816023593) (lf 116558702215196) (lf 66524816023593) (lf 66524816023593)) (node (lf 8191345281055680184474) (lf 981897974504865868) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956185273) (lf 122609103093820) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3825410057) (lf 138551552344140) (lf 129757942218856) (lf 3825410057)) (node (lf 680003) (lf 11677319212) (lf 680003) (lf 680003)) (node (lf 876647) (lf 122608700391487) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 5460866824533992112136) (lf 8658067577) (lf 8658067577))) (node (node (lf 6509830173) (lf 9150593946049359642640) (lf 909834884653596740) (lf 6509830173)) (node (lf 59929625468941) (lf 131953073193006) (lf 59929625468941) (lf 59929625468941)) (node (lf 136905372803241) (lf 122604942688268) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457325) (lf 81373255860236) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 6789203536828359393292) (lf 1204359)) (node (lf 30239724216359) (lf 1080956277062172696) (lf 1062977063193772136) (lf 30239724216359)) (node (lf 8781650092566125265038) (lf 1080963973643862070) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846250155) (lf 1004417076045676564) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3178857) (lf 7231952420594004721684) (lf 9597722763)) (node (lf 1071961176664260750) (lf 1117009263874179096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120960574963908) (lf 8855446067257749012544) (lf 120960574963908) (lf 120960574963908)) (node (lf 7852679219) (lf 14967079004) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 963877533110681628) (lf 127555295051826) (lf 1204243)) (node (lf 94902964506261946789871642) (lf 9150593952646429409308) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718556701) (lf 1117024657037197388) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 122608700784708) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569869) (lf 819734300642705424) (lf 8560235103986494619698) (lf 51131384569869)) (node (lf 12027736550504384708614) (lf 1116998268757737516) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693637) (lf 1004410478170505224) (lf 7315693637) (lf 7315693637)) (node (lf 9482761497348356702400) (lf 8707529810309797806088) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 909804095509331980) (lf 13221568645)) (node (lf 1035927981128999046) (lf 837765192095219736) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 123709085573265) (lf 864793388137316410) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104396091621) (lf 1004417077253636134) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81000833945388945089052676) (lf 3539313) (lf 8707773011286746021908) (lf 81000833945388945089052676)) (node (lf 12416606357) (lf 9150341751067296202780) (lf 12416606357) (lf 12416606357)) (node (lf 1108007568553951382) (lf 119860592590926) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13724918087124272316500) (lf 1004417078058942514) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182728842672787832836) (lf 878307492667850806) (lf 13959299132) (lf 10182728842672787832836)) (node (lf 68723570860061) (lf 102265856147496) (lf 68723570860061) (lf 68723570860061)) (node (lf 1008927827197329564) (lf 9298239990318203011150) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 140754468946156) (lf 990902975072010314) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 990878240020267148) (lf 102264245534736) (lf 882806689819557944) (lf 990878240020267148)) (node (lf 99740291233317385788735498) (lf 136347495530540) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040927463) (lf 765688908842614796) (lf 16040927463) (lf 16040927463)) (node (lf 3408145) (lf 129751499767816) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134560903) (lf 3195219) (lf 936825696092291084) (lf 10134560903)) (node (lf 128105521160329) (lf 1080966172666970136) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410953392339) (lf 8855419042361449857082) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194287) (lf 936853737262678058) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723143) (lf 3539325) (lf 801731997163995174) (lf 5301723143)) (node (lf 9076653869361651925158) (lf 8264979100320919928860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549304248285167640) (lf 123159932829786) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16577650871) (lf 936849883938816056) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 14362894422) (lf 127556905664586) (lf 5838675991)) (node (lf 11806492703664705601592) (lf 138549740404776) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8657838173) (lf 9298167937122211463254) (lf 8657838173) (lf 8657838173)) (node (lf 2105535) (lf 1044950569250971730) (lf 2105535) (lf 2105535))) (node (node (lf 1564827) (lf 1116971880478769168) (lf 107759924707388) (lf 1564827)) (node (lf 59929625469003) (lf 7084369475098456277038) (lf 59929625469003) (lf 59929625469003)) (node (lf 13282196226605860044900) (lf 909804096918732812) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440927) (lf 7453367386077380771848) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740061028098481635332) (lf 3277149) (lf 101165002326036) (lf 9740061028098481635332)) (node (lf 33538124898317) (lf 16107044888) (lf 33538124898317) (lf 33538124898317)) (node (lf 46734814781461) (lf 927847081589702720) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192107241) (lf 13154902084) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035389081661512728588) (lf 107214866432024) (lf 6789203553321033809962) (lf 10035389081661512728588)) (node (lf 11511308769138242289688) (lf 131951865233436) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1810525) (lf 981901273039798348) (lf 1810525) (lf 1810525)) (node (lf 136905708339384) (lf 129757338239036) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 6107389979) (lf 1080977173353726030) (lf 8707691962986127622194) (lf 6107389979)) (node (lf 1728707) (lf 864791188308672556) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 630578720997998600) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 6789032397843495747592) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346513) (lf 819740897712504856) (lf 8117513256112264724548) (lf 4362346513)) (node (lf 44535523139655) (lf 9298113871936450363438) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117020816129425576) (lf 1004396185324437524) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522863) (lf 8559955859918876213260) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 101164465455116) (lf 155653)) (node (lf 15100813469) (lf 1008892084880637976) (lf 1044942873474957380) (lf 15100813469)) (node (lf 100949364644900102929465358) (lf 8855301946572114755638) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742795) (lf 828743701672427540) (lf 7315742795) (lf 7315742795))) (node (node (lf 79174032212100) (lf 3440993) (lf 114359142055956) (lf 79174032212100)) (node (lf 1351139265865949196) (lf 119852807847960) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 7852433477) (lf 1080969471202000960) (lf 7852433477) (lf 7852433477)) (node (lf 141303419347153) (lf 14966898758) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114908697059465) (lf 116561319460888) (lf 8560118005998136262698) (lf 114908697059465)) (node (lf 136902151184567) (lf 981870486714155036) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605909) (lf 981902372551442508) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615675) (lf 1004413780731969604) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 981902379597906006) (lf 990889780730888242) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 1116992771199516716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990887) (lf 860280996443275272) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 7748263089678137262088) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 873778601320824964) (lf 3408193) (lf 8560090967907697573900) (lf 873778601320824964)) (node (lf 88859811120682653817520134) (lf 102258474057752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523155985) (lf 8265096208204882935862) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722712141) (lf 1044916484390510612) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13624270987) (lf 3178861) (lf 1044916484390223892) (lf 13624270987)) (node (lf 11289920815357025861650) (lf 1080983764853276696) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 120960574849172) (lf 9298276011418640646208) (lf 120960574849172) (lf 120960574849172)) (node (lf 16577880243) (lf 15839256684) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 878301994170105896) (lf 108863999754296) (lf 10134659219)) (node (lf 138001260109979) (lf 11274649640) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890978005) (lf 8265096221399022469198) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329366109) (lf 990900782491205702) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86322065875085) (lf 1116971880478343184) (lf 882806686598266936) (lf 86322065875085)) (node (lf 963883583311200390) (lf 14362001452) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906676933) (lf 990866691188293640) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 6789167505832317108232) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 8117450174931155845132) (lf 13221666949)) (node (lf 57727112241161) (lf 837769590141796376) (lf 57727112241161) (lf 57727112241161)) (node (lf 131955422773392) (lf 12482871354) (lf 131955422773392) (lf 131955422773392)) (node (lf 138554371817700) (lf 1062972118746890278) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 702640716170477700) (lf 3309941) (lf 8707908119275567382548) (lf 702640716170477700)) (node (lf 31339772796967) (lf 1116978477548273692) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167513) (lf 117661971955796) (lf 5839167513) (lf 5839167513)) (node (lf 8121147447) (lf 105015708975160) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046451145187332) (lf 1116999922186387510) (lf 950332) (lf 10182981046451145187332)) (node (lf 11658900734477227884572) (lf 7822284270745919422504) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1826911) (lf 8265123246295321624660) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 111063493148746) (lf 1056891) (lf 1056891))) (node (node (lf 221199) (lf 9664299024) (lf 945857084602859576) (lf 221199)) (node (lf 981897982089117834) (lf 1117009263874179116) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911015) (lf 1004400582834143244) (lf 16040911015) (lf 16040911015)) (node (lf 3195157) (lf 8117369107938839773192) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208417415) (lf 3211609) (lf 93468420816916) (lf 11208417415)) (node (lf 58827026571307) (lf 963875879145439256) (lf 58827026571307) (lf 58827026571307)) (node (lf 8043744303020015894674) (lf 9298167921729048674362) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040714415) (lf 1044940128319766570) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 3506559) (lf 8707908129171172032550) (lf 13892722831)) (node (lf 35737953558569) (lf 7822284264148849655836) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398212635) (lf 136354475212896) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926621122665) (lf 1062950674377728056) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429642887) (lf 16913031292) (lf 127557308317776) (lf 14429642887)) (node (lf 140750441922744) (lf 9150539916047970631720) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564942032) (lf 9150593986731289870426) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2023663) (lf 1062970465587028060) (lf 2023663) (lf 2023663))) (node (node (lf 1564815) (lf 7896161305839299887120) (lf 127551134302268) (lf 1564815)) (node (lf 44535388872717) (lf 8265006131814288850990) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196226605860028456) (lf 1004418175020449804) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3211559) (lf 8707773004689676255240) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 111060070252556) (lf 286739)) (node (lf 319523) (lf 819747494782369816) (lf 8117504252211544850506) (lf 319523)) (node (lf 114912858300559) (lf 116560447045686) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040960235) (lf 1004410478975811604) (lf 16040960235) (lf 16040960235))) (node (node (lf 92368641532036) (lf 3162467) (lf 129752305074196) (lf 92368641532036)) (node (lf 11142328850567594852366) (lf 138546787221528) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 9150512907644345892928) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085498367919587536) (lf 13960208464) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114909770817673) (lf 131954482479128) (lf 1062942978333311018) (lf 114909770817673)) (node (lf 136902151184553) (lf 9150512887853136592924) (lf 136902151184553) (lf 136902151184553)) (node (lf 53332555767885) (lf 1008926169741606988) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980599019) (lf 1004418178778546244) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 1008926176385433690) (lf 8117450195821876772914) (lf 8043618171440365453450)) (node (lf 125357547602052) (lf 954865381221548076) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990851) (lf 860285394489851912) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 81372987424776) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 7453313345080875483148) (lf 4630585349)) (node (lf 100616656707719) (lf 116553870049304) (lf 100616656707719) (lf 100616656707719)) (node (lf 62128917192781) (lf 8855446061760190873654) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722466349) (lf 12819152934) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7453250302387237781643) (lf 3342701) (lf 7748515297854340235284) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 1117015860944044056) (lf 12550824083) (lf 12550824083)) (node (lf 5839052823) (lf 14630469708) (lf 5839052823) (lf 5839052823)) (node (lf 1126035163082014898) (lf 950367) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 12013723795) (lf 113262784528428) (lf 120958627840056) (lf 12013723795)) (node (lf 1126004372998013082) (lf 1116985074618040360) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 121510733455517) (lf 9150548944137946316878) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658419772) (lf 1062958370959122502) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506840682645) (lf 7084306408210998558736) (lf 101162854875192) (lf 121506840682645)) (node (lf 1663051) (lf 16643981356) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 1062924286098661384) (lf 7449944167) (lf 7449944167)) (node (lf 3260681) (lf 8707628889501600137224) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1543577607) (lf 3260747) (lf 7674755338759085572108) (lf 1543577607)) (node (lf 15637749927) (lf 1008906378532012056) (lf 15637749927) (lf 15637749927)) (node (lf 1728595) (lf 138550948364346) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 14966669354) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771370446980) (lf 3187075) (lf 11140562982) (lf 85771370446980)) (node (lf 101717107957927) (lf 7822239228152575868956) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967253) (lf 136353669906516) (lf 8120967253) (lf 8120967253)) (node (lf 16712130791) (lf 1004410481391730744) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 13087801408) (lf 127556503011396) (lf 10537312389)) (node (lf 516143) (lf 11274911784) (lf 516143) (lf 516143)) (node (lf 778319) (lf 9298167936022699835476) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 990906273606893648) (lf 1007711) (lf 1007711))) (node (node (lf 1319067) (lf 119856431841296) (lf 1062950674914705464) (lf 1319067)) (node (lf 44535388921925) (lf 1008926169741606956) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266164902) (lf 76972189777932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 8707691939896383438856) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3342681) (lf 7453250299084138692628) (lf 1122313)) (node (lf 129205167055019) (lf 1135012667535654936) (lf 129205167055019) (lf 129205167055019)) (node (lf 1744981) (lf 116561118134336) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 14966734898) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706439) (lf 954870333050617872) (lf 111062083518506) (lf 13892706439)) (node (lf 66524279136297) (lf 9298023790048298139676) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439179) (lf 138555109113976) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034793) (lf 108864469516348) (lf 8658034793) (lf 8658034793))) (node (node (lf 1677893641) (lf 119859854393420) (lf 14093811794) (lf 1677893641)) (node (lf 565315) (lf 9150593959243499175976) (lf 565315) (lf 565315)) (node (lf 1153045214564843680) (lf 9298276029010826690656) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1958079) (lf 127556167565416) (lf 1958079) (lf 1958079))) (node (node (lf 2214830105) (lf 9150548910053085855760) (lf 7748542345840383574084) (lf 2214830105)) (node (lf 59929625468997) (lf 116559910174766) (lf 59929625468997) (lf 59929625468997)) (node (lf 136905372803301) (lf 1062926485121916940) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326251) (lf 990866692597579784) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 127552744914956) (lf 1204357)) (node (lf 1876137) (lf 92364077334552) (lf 8707854109065387671632) (lf 1876137)) (node (lf 8781650092566125297862) (lf 136351656640566) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943819) (lf 909808494965243924) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 3309923) (lf 8560090972305744085012) (lf 5033271307)) (node (lf 131403384971407) (lf 1117005965339246616) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330785941) (lf 9150539929242110165056) (lf 121510330785941) (lf 121510330785941)) (node (lf 1990771) (lf 14093639762) (lf 1990771) (lf 1990771))) (node (node (lf 936836693155233932) (lf 13087506460) (lf 114361155321906) (lf 936836693155233932)) (node (lf 67624059232307) (lf 9298113862040845713436) (lf 67624059232307) (lf 67624059232307)) (node (lf 53332555702301) (lf 1080987063388209228) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315707) (lf 1044942872669577284) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537050976269) (lf 1117024662070427760) (lf 8117504239017405317170) (lf 33537050976269)) (node (lf 12027736550504854511682) (lf 105558217064492) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852597349) (lf 105012487749640) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 7748299118475156291592) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 8707691942095406694412) (lf 9463472261)) (node (lf 819750800968704134) (lf 136347495268376) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12396716473473078771788) (lf 9298239977124063477814) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 110016382146554406048989228) (lf 1004410480183771174) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42334217707533) (lf 3457393) (lf 7748542319452104507412) (lf 42334217707533)) (node (lf 133603213598867) (lf 1135043453861691416) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116066455) (lf 16912449612) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434676557187077582389332) (lf 1004410480989077554) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161436819) (lf 13087653934) (lf 13153894460) (lf 14161436819)) (node (lf 68723839311931) (lf 8264961092519480180776) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218653) (lf 9298140911126400680014) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 936859779543466058) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8117288054694580748428) (lf 954842291477250064) (lf 8117450199120411656248) (lf 8117288054694580748428)) (node (lf 99739700883462732043010058) (lf 119852807847980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927719) (lf 1004384090159480844) (lf 7449927719) (lf 7449927719)) (node (lf 3244301) (lf 107761266884616) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764917767) (lf 3211601) (lf 909804098328018956) (lf 4764917767)) (node (lf 12416524425) (lf 864793387331960856) (lf 12416524425) (lf 12416524425)) (node (lf 102157552558725185994768402) (lf 9298113878533520130106) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194347) (lf 882798991828877354) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 3416479) (lf 127554489745446) (lf 5301739535)) (node (lf 135801968418983) (lf 102265050841116) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549304248956272724) (lf 131955757547606) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16577880247) (lf 909828286174543928) (lf 16577880247) (lf 16577880247))) (node (node (lf 954848892909928580) (lf 13826023502) (lf 129755660517446) (lf 954848892909928580)) (node (lf 1564847) (lf 123156577386536) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 9150566962934502342742) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 122609506091088) (lf 2105591) (lf 2105591))) (node (node (lf 1826977) (lf 138548129792016) (lf 990899676335603772) (lf 1826977)) (node (lf 51132458688581) (lf 1117024657037197356) (lf 51132458688581) (lf 51132458688581)) (node (lf 66527500754985) (lf 891817738975625228) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490077) (lf 990866690986704904) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79790579942186610048679940) (lf 3539291) (lf 8560054943508725055508) (lf 79790579942186610048679940)) (node (lf 128654538793098) (lf 14362001432) (lf 128654538793098) (lf 128654538793098)) (node (lf 5704933397) (lf 131954281152576) (lf 5704933397) (lf 5704933397)) (node (lf 13577380161132323242064) (lf 1564732) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 44531361882121) (lf 107212852920344) (lf 127554758180906) (lf 44531361882121)) (node (lf 66524816023577) (lf 117658213859356) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675162) (lf 1117005965339246668) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754200477928) (lf 114355585286204) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1269787) (lf 963883583041880142) (lf 15570206824) (lf 1269787)) (node (lf 1614019) (lf 1116988373152940076) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 122608834625599) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 6272523563778688778248) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214797329) (lf 9150666003643397701648) (lf 8117504248913009967172) (lf 2214797329)) (node (lf 100344827939109294114947084) (lf 136351119769646) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117024664621465828) (lf 1004393986301149204) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359023) (lf 6567707499954620760076) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 7231925394598193938444) (lf 1597575)) (node (lf 30239321546759) (lf 1116985074618007576) (lf 30239321546759) (lf 30239321546759)) (node (lf 8781650092016033906830) (lf 1116992771199696950) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15772246187) (lf 945837291984273428) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3211625) (lf 7748461254658811691028) (lf 10403029131)) (node (lf 1071961176664227982) (lf 1008923970718318616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990909030104334484) (lf 9150593972437638709312) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986896979) (lf 15570821224) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422724115) (lf 1008913529384468508) (lf 129754318340146) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 9298239962830412316700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718491165) (lf 1135039055815114828) (lf 68725718491165) (lf 68725718491165)) (node (lf 9298289549712696230074) (lf 909835982755938374) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280084) (lf 864770297587499024) (lf 8707809056576439468082) (lf 85837127663781805736280084)) (node (lf 98531217821735768159698950) (lf 1135012667535654956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 891787499385962504) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 666607519426314248) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 1062926485121630220) (lf 10000375941)) (node (lf 1035927981531652230) (lf 864786790262095896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132505178595473) (lf 7822284280641524072506) (lf 132505178595473) (lf 132505178595473)) (node (lf 1135039063399416036) (lf 1004418176765280294) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 81000834017446539126980612) (lf 3178869) (lf 8117513229723985657876) (lf 81000834017446539126980612)) (node (lf 1466517) (lf 10469343260) (lf 1466517) (lf 1466517)) (node (lf 1108007568553853078) (lf 123159127523406) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13724936101522781798484) (lf 1004423675128807474) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 83418980732527781374738436) (lf 927848737836482614) (lf 14093533244) (lf 83418980732527781374738436)) (node (lf 35738221912093) (lf 8264979106917989695528) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298167940976811344028) (lf 9298276019115222040654) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 140754468946140) (lf 1004423676739420234) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 990879889489035404) (lf 7822257235954015617040) (lf 7674737348549831868472) (lf 990879889489035404)) (node (lf 129207314800843) (lf 138546787221548) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577798375) (lf 12818939916) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 9127755784) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3227987) (lf 945832895347048460) (lf 11208302727)) (node (lf 1044936279962468488) (lf 1116994970222805016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605092925651) (lf 9150566947541339553850) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943823) (lf 936842187357421610) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 3359103) (lf 828753594928267302) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 9150422815860589019164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248956256280) (lf 131956025983066) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 9150697582724241866934) (lf 945860937456959544) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838921751) (lf 14631329882) (lf 129755928952906) (lf 5838921751)) (node (lf 96718788228421268288241696) (lf 1080956277062467624) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6510321697) (lf 9150666042126304673878) (lf 6510321697) (lf 6510321697)) (node (lf 2056439) (lf 1062964968028889170) (lf 2056439) (lf 2056439))) (node (node (lf 1826971) (lf 7896134284241535614992) (lf 990902974870536252) (lf 1826971)) (node (lf 51132458688525) (lf 8264961095818015064110) (lf 51132458688525) (lf 51132458688525)) (node (lf 108807751488355205487820840) (lf 1004413776973873164) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473695) (lf 7748515291257270468616) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740061028098951421958) (lf 3293533) (lf 9932603412) (lf 9740061028098951421958)) (node (lf 59927477723179) (lf 16643981336) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158293) (lf 954868679756578880) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192107217) (lf 13154115652) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10035389081661512728584) (lf 107215269134360) (lf 7231925411090868355114) (lf 10035389081661512728584)) (node (lf 12953526455) (lf 136349911810076) (lf 12953526455) (lf 12953526455)) (node (lf 53332555817045) (lf 1008922871206674508) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315186360) (lf 14966227004) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537361555) (lf 1117005970372755534) (lf 882803388063383602) (lf 10537361555)) (node (lf 1613893) (lf 12214255660) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 666607518017028104) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 630578718649188360) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830161) (lf 837755296490422296) (lf 945863681672626244) (lf 6509830161)) (node (lf 61028331806791) (lf 837769591349788726) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117024664621465768) (lf 12819005460) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3162419) (lf 8707529812508821061644) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 286725) (lf 3326259) (lf 9395732492) (lf 286725)) (node (lf 12953329809) (lf 1116978477548142616) (lf 1062957271984472132) (lf 12953329809)) (node (lf 100949364644900102929432590) (lf 9150449851752004452406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742763) (lf 1004403881905946644) (lf 7315742763) (lf 7315742763))) (node (node (lf 756683911430455428) (lf 3473761) (lf 115458653700116) (lf 756683911430455428)) (node (lf 1433647) (lf 123151745384472) (lf 1433647) (lf 1433647)) (node (lf 5704818709) (lf 1116998268757835840) (lf 5704818709) (lf 5704818709)) (node (lf 141303419314385) (lf 13557555274) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88520417976457) (lf 117660831105048) (lf 828755797709619242) (lf 88520417976457)) (node (lf 12953526441) (lf 1116978477548535836) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605901) (lf 1008923970718318668) (lf 68725718605901) (lf 68725718605901)) (node (lf 8255332443) (lf 936856481008582724) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111123) (lf 1008923977362178134) (lf 1044932977064640562) (lf 14698111123)) (node (lf 97926681115943859833552900) (lf 1135007169977434156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 12818907144) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 8117197971152999383048) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3440961) (lf 8707664920497642422284) (lf 1089541)) (node (lf 100617059377319) (lf 105557411594264) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192783) (lf 8855392018564662329398) (lf 62128917192783) (lf 62128917192783)) (node (lf 59930564993069) (lf 1062930883168428052) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 11476885643) (lf 3244397) (lf 1062930883168141332) (lf 11476885643)) (node (lf 12550856883) (lf 1117012562409111576) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 13825065036) (lf 1761367) (lf 1761367)) (node (lf 16846315731) (lf 15838576735) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 963877533915988008) (lf 111063023042616) (lf 10403094675)) (node (lf 855786745484361882) (lf 92364077367336) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103322218715) (lf 9150539936938691559502) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366077) (lf 990900776048754758) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572230805) (lf 85771570872336) (lf 909828284765143096) (lf 121506572230805)) (node (lf 1035941177349128326) (lf 14630469676) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941733) (lf 1004423672310235144) (lf 1941733) (lf 1941733)) (node (lf 3326211) (lf 765686707470549000) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1613957) (lf 3162443) (lf 8707745985290935238668) (lf 1613957)) (node (lf 57728185999369) (lf 864791188308672536) (lf 57728185999369) (lf 57728185999369)) (node (lf 1080987069898670224) (lf 116560715481146) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 138554573168868) (lf 122606687518758) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 702640716170477700) (lf 3342709) (lf 93469628776486) (lf 702640716170477700)) (node (lf 93696104730989123407855638) (lf 7822203199355556839452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967255) (lf 119860995244116) (lf 8120967255) (lf 8120967255)) (node (lf 7986798647) (lf 122607895019576) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312403) (lf 1135014320695902262) (lf 111063828348996) (lf 10537312403)) (node (lf 532543) (lf 8265006128515753967656) (lf 532543) (lf 532543)) (node (lf 794719) (lf 9150566961834990714964) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 122609103437898) (lf 1056879) (lf 1056879))) (node (node (lf 778267) (lf 113259361976336) (lf 8707854095871248138296) (lf 778267)) (node (lf 1053955576127045770) (lf 1135023662652096556) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781959) (lf 860288693293219852) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 8560090965708674318344) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3227993) (lf 6567806583544469602324) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 1008911876090232856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929188018558074372242) (lf 9298276008120105762874) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1974385) (lf 1062972119015325738) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 3539327) (lf 101166478721066) (lf 11745222795)) (node (lf 35737953558553) (lf 8265006121918684200988) (lf 35737953558553) (lf 35737953558553)) (node (lf 50033349713947) (lf 138553498501216) (lf 50033349713947) (lf 50033349713947)) (node (lf 8121131113) (lf 122607895478328) (lf 8121131113) (lf 8121131113))) (node (node (lf 14429905047) (lf 113262784528460) (lf 129756331606096) (lf 14429905047)) (node (lf 1153027620231119008) (lf 8855401018067335692328) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1013431976714698912) (lf 9298276025712291807322) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2023647) (lf 1062972122370768988) (lf 2023647) (lf 2023647))) (node (node (lf 1826959) (lf 9150539902853831098384) (lf 129750157590588) (lf 1826959)) (node (lf 59929625501773) (lf 9150449847353957941294) (lf 59929625501773) (lf 59929625501773)) (node (lf 136905372803303) (lf 990868890211549196) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309863) (lf 8707809033486695284744) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 114358605185036) (lf 77978150488493595035746308)) (node (lf 352291) (lf 837761893560287256) (lf 8707800062571324244042) (lf 352291)) (node (lf 131405666967751) (lf 117659958689846) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846266603) (lf 891817739512496148) (lf 16846266603) (lf 16846266603))) (node (node (lf 1138699) (lf 3195235) (lf 9933062164) (lf 1138699)) (node (lf 11142328850567594819598) (lf 954876376337989656) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 7896161332227578953792) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153054011731837136) (lf 13959422032) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 720655664502898824) (lf 136352529055768) (lf 101167015591986) (lf 720655664502898824)) (node (lf 1116998273120780456) (lf 7896161312436369653788) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725987057749) (lf 1080983764853276748) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 990899676537126980) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 1117012567442522202) (lf 8560172053591711318066) (lf 1286173)) (node (lf 1026937276495052932) (lf 1008908577555300396) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1089999768121016514) (lf 1004400582565707784) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249018097) (lf 6567707497755597504520) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 7674674273965792755724) (lf 1409392645)) (node (lf 127005875314855) (lf 117653515894808) (lf 127005875314855) (lf 127005875314855)) (node (lf 53331750395921) (lf 9150593966940080570422) (lf 53331750395921) (lf 53331750395921)) (node (lf 68726792233005) (lf 14966636582) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1155085) (lf 3285391) (lf 8117450179329202356244) (lf 1155085)) (node (lf 16308986035) (lf 1135030259721961496) (lf 16308986035) (lf 16308986035)) (node (lf 135804116164807) (lf 15033172044) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867123) (lf 1826932) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161207443) (lf 123158389325868) (lf 127555697705016) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 1134999473395957800) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 9298122896727891165262) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 1062972120894373958) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682637) (lf 92368640737296) (lf 7453367412465659838520) (lf 121506840682637)) (node (lf 50033081294923) (lf 16912449580) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986815079) (lf 105012488208392) (lf 7986815079) (lf 7986815079)) (node (lf 3293449) (lf 97865662087176) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3342667) (lf 7748542315054057996300) (lf 2617319431)) (node (lf 101716168335497) (lf 1080963973643681816) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033618231379) (lf 1116994970222952506) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584210991) (lf 860288695306485802) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771571798148) (lf 3219847) (lf 107763280150566) (lf 85771571798148)) (node (lf 101717107859607) (lf 9150404801462079504412) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510256153) (lf 138552693194836) (lf 6510256153) (lf 6510256153)) (node (lf 16712130775) (lf 891817741928415288) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670533) (lf 1116999922857476160) (lf 129755526299716) (lf 117108525670533)) (node (lf 1581247) (lf 113260972589096) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 9150666041026793046100) (lf 1843423) (lf 1843423)) (node (lf 909407) (lf 1044949469739343952) (lf 909407) (lf 909407))) (node (node (lf 1319063) (lf 123154966773776) (lf 891820483057057852) (lf 1319063)) (node (lf 51132727140427) (lf 1080987063388209196) (lf 51132727140427) (lf 51132727140427)) (node (lf 1908841) (lf 122604942229516) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 882780298319200264) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271623) (lf 3391835) (lf 7674611227969055965204) (lf 13745036271623)) (node (lf 129205167022219) (lf 622616) (lf 129205167022219) (lf 129205167022219)) (node (lf 6241820755) (lf 117660629778496) (lf 6241820755) (lf 6241820755)) (node (lf 111225898279995991999184976) (lf 12819300408) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13892968591) (lf 963877532305375248) (lf 114360618450986) (lf 13892968591)) (node (lf 66524279136281) (lf 10469605404) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139091) (lf 954876376337989708) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121032761) (lf 122608834625596) (lf 8121032761) (lf 8121032761))) (node (node (lf 3825410069) (lf 131954482479180) (lf 129757136912476) (lf 3825410069)) (node (lf 581699) (lf 9150666016837537234984) (lf 581699) (lf 581699)) (node (lf 843877) (lf 9298276037806919712880) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 129755190820972) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830097) (lf 9298122862643030704144) (lf 8117477227315245695044) (lf 2214830097)) (node (lf 51132458639373) (lf 117659421818926) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789388457) (lf 1062972117002059788) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375405) (lf 8707908112678497615880) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 129751768203276) (lf 1597573)) (node (lf 15302197380) (lf 954855485616750616) (lf 1062963869054238800) (lf 15302197380)) (node (lf 8191291231262545068174) (lf 138550679928886) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943787) (lf 1004413777510744084) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 3342691) (lf 8707664924895688933396) (lf 2885804043)) (node (lf 855780147877691534) (lf 1135020364117164056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 117112149942421) (lf 9298113881832055013440) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255348851) (lf 14966997074) (lf 8255348851) (lf 8255348851))) (node (node (lf 936836693155233928) (lf 107212853313564) (lf 115460666966066) (lf 936836693155233928)) (node (lf 32439015923739) (lf 9150548916650155622428) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057693) (lf 1117015860944044108) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 1062957271447494724) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237020685) (lf 1135043453861691459) (lf 8560226096787239862322) (lf 51129237020685)) (node (lf 12027664488512300269574) (lf 954868679756480556) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047258181) (lf 74773166522376) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 8117233999950018412552) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 828739305035202572) (lf 10000343173)) (node (lf 1035927981531660455) (lf 138546786959384) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12396644407632502292496) (lf 9298276005921082507318) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 110016824868412175078228012) (lf 1004411579695415334) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42334217674757) (lf 3482023) (lf 8117477200926966628372) (lf 42334217674757)) (node (lf 1089973376620322962) (lf 7084306414808068325404) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1108007568553951430) (lf 116562057658446) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13724936103172250681444) (lf 1004411580500721714) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1220629) (lf 963877534318641198) (lf 13288128572) (lf 1220629)) (node (lf 33539064438813) (lf 8855256902879259574312) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053717661) (lf 9150593980134220103758) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224653533) (lf 1004417079669555274) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990879889489084564) (lf 7084369458605781860368) (lf 8560172056890246201400) (lf 990879889489084564)) (node (lf 99740291179273090748661770) (lf 123151745384492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6912794663) (lf 747674510333100044) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 114358336749576) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3244369) (lf 8117504218126684389388) (lf 4765048839)) (node (lf 15637881001) (lf 12482723864) (lf 15637881001) (lf 15637881001)) (node (lf 102158438002440724053245970) (lf 8265105217603160948794) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194343) (lf 1004410480452206634) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723147) (lf 3473789) (lf 129753513033766) (lf 5301723147)) (node (lf 135801968320663) (lf 837755297698627612) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549291054145634328) (lf 136353804124246) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16577781975) (lf 1004413779926663224) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 14228676692) (lf 114362765934666) (lf 1237015)) (node (lf 1581121) (lf 131952670539816) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 8855446079352376918102) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 990907373118521426) (lf 2105583) (lf 2105583))) (node (node (lf 1269911) (lf 954842291477512208) (lf 1044942872669356092) (lf 1269911)) (node (lf 59928551710789) (lf 1135039055815114796) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642341) (lf 891789698409218060) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522845) (lf 1062924286098374664) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9739988966106397196292) (lf 3178845) (lf 8707628896098669903892) (lf 9739988966106397196292)) (node (lf 128655344099466) (lf 14630469656) (lf 128655344099466) (lf 128655344099466)) (node (lf 51132995625029) (lf 136352327729216) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132323209296) (lf 778300) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035172900632860393480) (lf 107213658325016) (lf 129753781469226) (lf 10035172900632860393480)) (node (lf 66524279021593) (lf 119857237147676) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029609626) (lf 1135020364117164108) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315186360) (lf 122609640030268) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3959660571) (lf 1008919579315667022) (lf 15838642284) (lf 3959660571)) (node (lf 1630403) (lf 1135002771930857516) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 122609640030271) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 76974940848136) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346521) (lf 756690501989793816) (lf 8707800059272789360708) (lf 4362346521)) (node (lf 100344827939109294114897932) (lf 138550143057966) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063144) (lf 860280997248581652) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408175) (lf 6789068428839538032652) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204363) (lf 3178813) (lf 7305712370893166362636) (lf 1204363)) (node (lf 56628540203047) (lf 1134999473395925016) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712209) (lf 1135007169977614390) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234301610) (lf 1004418175557320724) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3260777) (lf 8560117993903508357140) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 1080981565829988376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960574963860) (lf 9298167925027583557696) (lf 120960574963860) (lf 120960574963860)) (node (lf 8255332403) (lf 15570108511) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570207763) (lf 1080971123422527516) (lf 11946328114) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 9298275991627431346204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 105181121531399715726983244) (lf 1135043453861691468) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2072701) (lf 1004413780866187334) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280076) (lf 9663873040) (lf 8560280139982768406578) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 622636) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906709733) (lf 1004411577682149384) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 91268592222216) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155205) (lf 3211591) (lf 7453367388276404027404) (lf 1155205)) (node (lf 1384489) (lf 11677319192) (lf 1384489) (lf 1384489)) (node (lf 132506252353681) (lf 8265006138411358617658) (lf 132506252353681) (lf 132506252353681)) (node (lf 1135039063399416036) (lf 990883183862710310) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 81000834017453136196747268) (lf 3195253) (lf 8560235087493820203028) (lf 81000834017453136196747268)) (node (lf 1515669) (lf 85767007600668) (lf 1515669) (lf 1515669)) (node (lf 9076798001593970114710) (lf 131955220676686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936103172250566740) (lf 1044940128856637490) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182981046451145187346) (lf 963877534855512118) (lf 14764703804) (lf 10182981046451145187346)) (node (lf 68723839311917) (lf 8855274917277769089064) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135030266232520860) (lf 8265105231896812109908) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609606910172) (lf 1044946171204460618) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 270363) (lf 105562780467216) (lf 8707773031077955321912) (lf 270363)) (node (lf 120410416439435) (lf 954876376337989676) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638257863) (lf 9396019212) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 801715504489578504) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355786375) (lf 3277139) (lf 8707854071681992327180) (lf 13355786375)) (node (lf 1400875) (lf 1135009369000722456) (lf 1400875) (lf 1400875)) (node (lf 133605361361107) (lf 9298140900131284402234) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040943791) (lf 945860936517435434) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 3383707) (lf 882796790993616934) (lf 9731956875)) (node (lf 9076653869361651826838) (lf 9297996768450533867548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 136354072559706) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 1004418177973239864) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 15033983072) (lf 13556940874) (lf 12282159251)) (node (lf 11806492703664705601568) (lf 1116985074618302504) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 106390194929471084095471648) (lf 9298239994716249522262) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056431) (lf 1062972121699680338) (lf 2056431) (lf 2056431))) (node (node (lf 1237135) (lf 8043708236831480463376) (lf 1062960569982206012) (lf 1237135)) (node (lf 59928551710733) (lf 9150404811357684154414) (lf 59928551710733) (lf 59928551710733)) (node (lf 13282160193960349040680) (lf 936825694683004940) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490079) (lf 8117450172732132589576) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061028098951421956) (lf 3318163) (lf 107762072190996) (lf 9740061028098951421956)) (node (lf 59926403964941) (lf 16912449560) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241820741) (lf 963875879145537600) (lf 6241820741) (lf 6241820741)) (node (lf 132507192074449) (lf 14966882372) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10035389081661512712200) (lf 1597464) (lf 8560090984400371990570) (lf 10035389081661512712200)) (node (lf 12416639145) (lf 138548935098396) (lf 12416639145) (lf 12416639145)) (node (lf 53332555817037) (lf 1080980466318344268) (lf 53332555817037) (lf 53332555817037)) (node (lf 140754200363192) (lf 891820484734795844) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 10537361547) (lf 963886881576763476) (lf 891810587452342322) (lf 10537361547)) (node (lf 11953940565911115702338) (lf 100060658843692) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990885) (lf 1004384089891045384) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 7231754255613330292744) (lf 8658034753) (lf 8658034753))) (node (node (lf 6510092321) (lf 864776894657298456) (lf 8707854102468317904964) (lf 6510092321)) (node (lf 61028197556295) (lf 105565330604086) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117024664621449384) (lf 14966489108) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3195187) (lf 91268860657676) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p31746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e1e7cb81951f0d4d6e2e085f69fab3e447be81971fa941561eb83f120a94c4e2d49312a6b31d543ae873894a30db40198141262a0e12233c6ab08cd28765288a1c95bb2e445758add06622b128b6d151211e11ec8b64467826a119a4f3cb65153601cc4f3535194fa01cc4e9494b929e0ccc4a54c0786f218742c74b91a6a22e6c1998b909697161c00e823a86570d441954b398c0e024c2bc8267112e1fb641087ec94a3294417882e7167129465a582eb180d28765288a1d05ca29aa9abc12b08d14d5602e823aa6a717242e2876e854708441515351866e0cf4620534f86f604ac233534d8e220caa9a5cc87160e0ccc62752b38f124aca1b3c78d06cd4d261bd8466a68f29241728a60a68b22843d7c87f0f5d48e63b487672471499e2e082368feb499c3fa534381a60a3a196c35106594d061a8871106594cfe30e80ab04ed4cf629a844a853b0d5414e533b869e080c1b15339a002401c13e9016a66f165c2f0533585324cce331865f0b1d4cc625484da87030db41c0532f841e024c134532b938a2bbc0588b9e93974cac9978cab139602d45d2532f89964cb657e8bad017232ca995ca6f133e02d45145327899613246724ff782e605b47fb5325a64a4c9c82283d720bd4c9e992932707aa411a994c59707094c9e1ed9325a0a641441f6903ea3df0fa41f283d323dd4c8e7d880f520094c8683d816d1f614c7e3ae87530df94c760189318a637083c04c8268a633166c1c3483990fe20e23e4c87f0f914c5e1b683ef032e4a2c956931590761f2e41087caa627011c10b52478b96491a20cc54f0876039420c5311869e1e64957530f8f32082c1b4530d8c9e0d34069828ca617038c08a53098f1a0da21afc777068e07fc19f835ea60f193c3158674a60b1de41ae53038a8e1e04219855ea603081c1b452ff86da0f8c2cd8382a5fb16643938636a5f71a6c244811d02820a8c97cc7fd0f854bde96387870edd4bd61bb85550aa60eaa979c209019d15b63cc856ca5e31bc4379876e97a705b424481408ffb23343fe4119823218ac3168d1882332edc3148bd2822704640e881128adb153c105856ca5df039408852ed826a11aa163c34b058d4bae016838300ee4ba63d58832a5cf00b40149040a5cb168c10b52b9868e4ae2971c02d07054b862d192df807e085a96ec0a107894b6e0c1817f07894b662a98647004a05f40f452d790464b5646f87f4a5a7220c3e7c8d50f9d4b469338852a58f1c34385858ea41f081c067c0e3022d032e0658013019d47de05083c686d7459c1eb9156860b0d3c3c9830506d5416682c91f7258e47aa82cd20f07b20f5c82c520fa41e0fc482652cf8c320f0c389858ea59b0d3c1b552cb838a03ea964c17909d54b1e1ef83d7208149ae2aa80ef24d54b1605083c888bf1c4c22f84f4a5874b0c8fb83ef20b14b0e1f683f32081485682b921507e247d2960c59f257f184432052bd8a8e07fc95c855f257720ac444c88b11114ae60ff8360a56f00f49378024a56b0d4438c92b38caa1dba958c54f0a6615a21c6c04507194abe105836a837b038c103810e837706ec0e681bca53715e494d8636a55b124408e8142a5570bc41758c00a55316dc02b839a8f57233c3d552a78cb61a3a952c44d09351bfe388876e8df71bfc3aa86faa5471e2439c52a18e4a0fcc31b529f8f3e20c294ec5810af60e9a94dc8a5119a223294cc725091e1af23e3c60704fe18d23d2c8370f4a1f1c0a15297870618dc94ac835114f232445340c5820e0312949c7270d794a463d288c30d794a3e36d816705b9211e42388cd10614a36010801307194a2e2ce803309220e1a944c6810cf61dba943c47d023e050a942c6db02ce12ea941c8af0f8d4a06020838ca4ff1964347527d83a2073c14e876505bd49ee309858f004209da93cc65b053949de38784f4811b027c062408b811a004404552758a9e15b2938c37924e149ce2e08251059e1a4e032823a8d1b1a343ab8692a4e3187405583c6a4d31c641944007800e0014934526f824e04940f452658ffa233445e47e3a4ca1f8a936c3750b4a0e32935c66508310a6e1aa829a8e871554332841c8e831d043a98742a4d31a6c15152598aaa1062421c87f10851fa692c87e8a4cf237c458483d919a211a3cfc79f10794976003800524b94996466889aa4c723343f45261907e212292fc3db2295442e30386052215217e3d2885e913b17843d1c7a311394976189869b0549200e3d28802907f1e8c41f525b86ea16a41c647ff8dce17823f2c7e5119e1ffa92cc8cd1149495e1ba85a107190a5e1aa8296a4ab0dd41c65253919a1f8a3f5c80111921faa928c5b30bc1493e07f924d910e1ef645b87bc8c8f05840b280248c87191c2be8642a497058c0af802486d30d3c1b452498d1e167c348524780d208ea922c20306d1490e1a3835ea48302040418024a47f133c26684c1154148f65458d17099234228dfc17f03060f228d7d23d237e0fc48d7523d87be0f648dc523b87e2474291cc1a7035a07a291bc1d103b206e291ac75b0ea606041955233a28619b48a05231a23a19b488d522da45a48a4917ccaf08662712916ccb12457338c21789d0a45310b42118cbca44f1d6c3ac922580c201940f4522380820e3a85ec47108fe42f2910c36d090e0e0290fc28104fa400290ec1ff06b9) (ReplayFast.packedGroup 6 0x4b2c0cf53d78b8208e29eac5a507114f4e10285350ad54f461029274a79f060c27b53cd8b960ea29e5c1d902214f260bc850b0e0613aa969c1f325a54a8638292a10c9e09849d0c8b125aa204c9d0828ca78f062c38d84f6a78b04e40ce46798eca12f2339c6790e8e19ca9e1c1f127831e0c92153bf8f7e20aa9dec0e305354eee29a93a2a773490c14287f310514ede3c29242a5a74c0c969819ea733038c9cc53b58f0a490c95dd2bb0abd4ece45a8676a763028406653af87c640229d6c19f25a6157a9d5c70f09ed22ee41688baa75308242b453a7890a448a9d2c20924e94e8e1028568a743071418f4087a60e021a9cfc55f273b222445c539b90a61ee29ccc65b05354d9e332829aa68f194c14753438b7e17ea8b6d34722d91f0607e87c10ced1f4e3de87d2a66b217c41b532990b24e2298ec72f1186220a98cd303249a03f23efc8390fbd1fb63f687e0a62f080c966524f83fa10bc05a924f0abd4c1e02c805b03d14c160e58894a5f703ec33a87c18f8222ea975c65908354b8e2ce937ea59f196434448cf8e06233a964c0d501f94b0e019937ea57b204c18e4b39841e2ce294bc36d252d4ace1aa9334a55f084497d52ad86da4baa5e9c02b17a54a863ba9306a533166494c527d8b324a82910c347257948569619214a43b153c9b34a1d87e24c72506c02d2651239e38692b291cb0d349a148e3941a2872470c3472609237e1b6931891bb0db497148d580664c5a469c7970d1d233e2a492c8919b074c93e48c98f2a4aba45bc379259d222e01992ac90ff1e1c39e4361868e0d82146c34d051909a6107826884cf083c13343bb86e20eea2afc5470abd0e561b7839487370dbc1cd42c986960b22112c20d0449088e1068222851f0d3414743b786e20eda165c34b05950a2e1a6828a854b08441524873868e48721aec34706b90d6e1a3835a87070db41c1482f806648821bfc36d06fd0e1e1b6838688af0dcc22b439786de0e5a1ccc36f07310e761b7839c88a70dcc229445586e61152275c54909d510162a684048fb720bc3ed482d905e20b240ec82f10391fee41787fa8f8320bc3e041cb9116072a3eac88b0fa9208644588728f7f222c3df400f9042003a3dbc8210f6d1ec641087b0900f2084403487d90fe21f2435c87f10d516e645b85b8916b22dc45a47f9916e1fe23f9c8b70fe5230e46a88d290df2354437485191aa214240ac8d510291fc646a87f09127237c44947a791be1e9a429c8df10a5204e46f88129013237c40448af915e230a43dc8af10f521a6457886890f3232443c48579192215a425c8c910951ed646487b490cb233c4324855919e2152446c8cd11191e76466879c90b3233442c475191c61d4244cc8e70ea1225e4708750912b23943a8489391ba1d422dcc8990b7115e64498578912322442bc488f911e15e2446c88d0af11f8644b85788fbf22542bc41cb8fbe072a3eec7dd03951f6e3f081ca8fb31f6c0e547a78fb2072a007c7a7001d1e863d0800e8f3b1e740075397808a12641c7431b86920c6a18ec34906390c7e1a4831e89d3152427444038a9a100a203c54d080d0ed61b883b487730dc41dc43b386e20eca22cc37308b142f624390bca6e70dd49b9535f84964d7a7eac24d1fa92a761a88a9ca4ef154493b4367869e0d9a911c37524454d361a8934ca6af0dec9ab530383fa4c0a95cc78525714c6e305931aa5b70de496d52dd86f24b72976c6ab25d94b161bc92c4a5170db494552b1840a4ac294ec05f253947de1bc91f6a5530dbc954438d86ea0e32940c3752501117e2a8845ea4f30d5493c526986a249a214cc35505310a7e1aa829e883b155420e539586f2488a1c5c37507150e3e1ba838e87130dd41c443cb86f20f2a1e2c37907890f0e1bc83c2882f155420b44158aaa105220dc55508350b6e1a982da85bf0d4c16f42e186a60b82231c37b08c50cbe1a8832e86530d44194432786a20c9a235c37b08d511961bd846487530ddc1d444bf8aa612fa25ec553097912ee2a984ba85b30d4c16c42dd86a60b72922c35124890eae1bb83aa874f0ddc1d343a386ee0e8a1d2c37707490f1e1bc83c687930de41e4446986f611a225bc553096d12e62a984b886cb0d3c1b24363869e0d8a2b4c54f0ad113e62a884f889eb154427a44f38aa213ca27bc55109ed46fe1bc91be8acf153c2b345658a9e15922b5c54f0ad54dbe1bb936ea727169c96f539184064c22942c55325094a3e1a9928ea71f010492b538d8cb61a429c5c11d05464be40a15389917a1aea9c3c03307094e160a188cba62a0e12406c8cb10194e0e9bd86baa703196c345537f8d764df61c2937b907223129bcc11d14a14dde1018368a6eb1f2446253738b4a0e3a9b8c6390c76163a9b7c0690b960eaa9b6c7110e160ada9b5c0eb01ce00921c2c36d07094da600b8581042d4d9e2988568a6c7422489f819520254d1e2398489090a42b2599d363268e284c1738b32a68f0bc49a353658e1e14bc39e536394c22ffc1758b4088cf0dec233536186aa038c93c535f80724d549aec57b042d3f562e092e51f2f004411d4b318b3e17ea3ebc82f0fad2a763888328948f17042fd4a1189a213342618a9c8cab195c32a858e941b291c5988a1105d22832598c2f505de2cc2523c2f705da0bcc5234f879faa3e1c0cc819b1ee5)) (q (ReplayFast.packedGroup 6 0x81c07181bd013e53d4a74834f261e0da45028b4b818606045a54ab394ba283c10394ed01c606f404f94f529d2063c52d930f155a28c42ec83432281297650794e9261e2862507ca0f031e52fa52dc5c129dd287e04f827714ba15f42ec8a5a941f53ec17e820729da483ca2180e3037a53d4a749309141e287c1b44aa58afa184c52dd35b22e5287e04f80e3040e0d3c50f8a091566030c5468643169628dc0c181a90c5a2aa427f916e943f027c103834f143e539a519c3110672521c13b4a1f813e038c06186431696060c0c081a904ee29742be935b143e530451986291455287e8b985d91466296c55283390a024782507d4fb05fa081ca76920f2886038c0de809f29ea53a4984834f143e286c4fb80c3142a190c1b48a0b0a2618a45a581810352283c19c91e0a9f7081c1b154ed8612533e3c992cca41f483ca5fc1bd296b027ca73520fa96a510c26994ed040e038c0de809f29ea53a4984834f01864cec321836905fa1d4c3ac8b4b29f6060c0c081a9241e107ca6794bf29fb140468854cf8a2645baa5ad44309a653b4a5a8bd50c5e346aa2cc57d25bd2d2e5a587590ea6489c0f4823b28b2533aa7dcb4b00ba4d54012858302fa09dca2c81e8a9f30bf41b154f7a496009415482dca9eb0a74a79c75706d153b610383690f264c24a7654f18c8e12f2a77c23b00220332a76c4d319d94ade04f92b6a9d715f42fa54e39f9a05b48504119a9c604645e754e9840e0c1c1b154e7807e0332a6ec42715f506f60718207037a5374183946d259a1d5c9af829ca9cb0bbc0ac86c50591538e08c8d6b0c5e3452a70d4df23921bac90d54df8dce1bbc8e654dd837a4c04071875729ba0a72a2cc26b28b20caa69fc4cb09a234faa6ec05d29b700e404454d994f2535e9938cd2a97752ec53e4187a67e13e4053818704ee162c01254d582ce12faa69d4d119ae134c53a54d1898e132453e54cf8b0609da099c4d3247904be099812f03d15336316862917b1532e22d84b6a993107422054c782a206caa62c5d922e5530ea608ab30c5a2a32a60c62f0c562a2252ecab1156a28d452e862b0672450aa5fcbbb1a36313c5458d1f0c561c1419c81f9263952f62678ccca977133453954b98a2614542868b14a64b506c99254b7802600640444c5b8e0a1c0c62d54b58c5618a45dd543397a2081c38f8343284635a43159432a967004400c80cca96306040d954af840a14cc2b354ad8ef21c0c28393fea9570d440c081e8a953060419654a793a633a42158cc093eb529c6b489f5085234e2a53d4a7086610ac69b54a793e6109c4f054a58cca03bc20d54a3863e528c92153b784c20cc4384817b276e0c7ca51c8151049528604f949f8c2609d2a4ecce52933526467453d983fe4eda3f7c70927b11d1e130833105061fbc3f992d510520a343a39242a937108421789c6a93310b46595447a88e27cc4fa842d13b5511ea23842f0866346aa23cd690862345aa1cc1ef0eea02cca2345ff912650e22fec5fd0af617fa965c1ef0f7e1f549655495816607bc2179494a92f03540f78429292b503c926d24d01f5524e1d4841ca8931e040fe9448a87750ec07d549188b612eaa47c44529031994a4047998f3215a2a46c7030e5d51d6a3a819ca917057c16c548982ce12f2a43c61322854c763bb931ca90b4dac14e548386f60de4279548181de0a72a3fc181036d51f6935933f26cd51ee3ba81ef0c5602c497d54798ea61d5c27b81d924b151de382870318b91f4e07e87d3033951b618192cd0eaa1d5ca3648db91b6067aa3ac7d5103551ce2cb8382a8e30c7c2758821103551be3d1888ea8db089c14e81df05bd51ae22d9284a6cf03bc9b35469817a519e3db883aa8cb1d2c39754638f4620caa03c205280d51860209372a8530d44a14545f83b2045aa2ec5c70751516e0c1852903714ed60ff93b4a8b304b4012436b86d64522a2bc2090f1649d2a2ac57d04e9514e4378882a8a32084275544fa486067ca26c7d51055512e06a80faa893193406a92faa88f18a4a0a53d38f164f4aa00c79524e90ace32c9400846708cc1598024a88b1a9436e54438f2e4c029ddc78b277551060be817f248150fe06192d8a81305dca04543d82fa05fc012540986765022984c207261150ee3de87dca87322c433a543783024d02a1ac7b711594fe63bc833f27f150ce3219142a863404c80483d5201950be1ec914ea85b1b4c3b7542b875e10163298404a8531c5419594278d4a1dbaa12c20328471e5c1b454218ca60a32a0fc7570539507601880bea837506c1f783dd228d506e8a583d922b1506638c832ca82f1c3c293873ea82b034c32792faa8270d043bc9242a823034c07d540f8a2e1ddc2af540d8ebe0cb2a05c17728131c1418f54078f2a15aaa02c61304e5500e3bc93fea8031e5c34853ffa4864ff639793fb918620929fcc1fb016a4f929fbc261063d4fc605893f0a7eb01041c553df8f064f7a9f9c297053a197c13b53f181a6098407d930d25aa1ee29f7c5270ad14fb692582dea5a7145c96953eb8e3613e2969c1f3086602c498192d3110e07143de80faa7d3034c9f253e7807a031a9f2d243277e03ea15ac71505694f8e0708116856b061415a832ea7c3193c9efd3c327bb22ec33a48db8fae236a9edc17b0e120c7a9ecc17b09d54c7698e855ea597) (ReplayFast.packedGroup 6 0x39661eb86050c6d394600582a49c9f18443224c5f98be31942818ade900f0a9440387e09c071ff440f40978812028427683c480a7083404b8053001d371e151953710092e463ce87c2947316cc3ef426384c60af4abd952304ca083415c8eab14723b247018edd1b8e3b141b684910d32047ca8b95111c9e22f4462860710b2223441c84570b5616dc94584a71d9e0f8c1eb83a31db210247694a399d56098c15e957b2a4639ec6fe8e931cea047c24880332a22549c46242639d5639ec752957b1b7a543ca9183510eb61da41a79393057a0ae41318df71cbe393c72880330922047c51c9287028205ac6c282590dee39943748b909473047c34c84910f864a0c3e48859106e231422c928b0d761af426f86e90e3e551473286431cb21a0c1e68e5a84c739bc73a939306da0d443ad8769069e37f4749803309221a6408f826304b21bdc74e86e917221aec9ba814284c737f4132820d06a60d546c3804f02d60504a8c87c32a1a1e745118263147155ee755859d1cf5549623a9524aaf3007c00a80c8aaef00d4042957380320322a9fc0352a7d559600a801f018d552e1c392950c69228e2cf88a280eb013c0b58074aa2311f4949c699252553fe17482f51471530637486baa6bb121c1c2527d8c0e49f295fc4e107713dbe00f82b69e8b16c433685de9e6301e49a285de9e5716c42ef4e2da4c20eda132ce2d06a60d54132824d24cd2ffe5ff82ef18ed3c960b995649e2706c40634eed8c22383e2cf86830c8137c6016838525d201e2451c6830be9099668382651c591fb630587ed2635099674e8f131cf637541248e6f2a96228c6ea82491be208fc7b6826497c30bbc17a8b7a84cb00b41b683510eb61da41aa8e811c9216c4ab2820f02d637f437b8eab0dd20af499b95111cd639d43d1869b0626223c1328be09bab0d4c1aa8235002237526f8d4c11b0d37561a9835526ba08da451d4c1114600b46c348a3aa963cacab9823f04921ec441d8383070a0d443ad8769069e1bdc6ea8e6f11463cc4374848b09223c9470781b115ba3bb2451c7b11cde228ca7f86e91d5537564518e6f1baa0fc41ec8df11d0216c4a7f85df0dd2199c95f8f449e570d4c1aa95769be33dbcabc8f2a9bab37546f895798dd253faabbc57b042a08daabac5830c8955ce1a98355046a551e00882169edb0d441a9835504e6551c1384f13aae63c4c2ce8f6caae7165c73d54c1849653023ecc80d0fb155c62c1863caadf1e8c99b556d8af655ae2c1864091cb52fc3fa88e4aad318448fb5567915e1aea9bcc49126f15596028807a84f3187405582789a0f16a4aac4133aaba341c0998a82aac7557454184d31a0d558630583b6aabf2a2c643cc8718395576253923d098e132c543555b8b060f1a643c2e705de321aaacc04724a9555e08e954d2aab4dd45e94d5389a6354aaa6c5952a99554e1cd845710be2102aa8c4c91ac927a626584d313d127ce4f689a5099227ca4cdc99b05d22672aa7c16d00f5553634d8bdaa937526c65e8425139d552e1a983552a93172c034823caa8f160c00c823caa8b184496255438b420e32aa0c5a5071954fe042953d8032031aa9dd44d033954e60b9807aaa6f20e41c25535881249c2a99c0452a6312641c5552f8b620e52a96c045071554ae27692c4aa53017c1d455278f9254960b7814097b71b9c24486ba947b2f6c1778a3caa470d441a99521826a1aac15b551f8c2218f2a8ec5a129cd301665082ef18091fee3fd8898aa3710f408b551986a20d541a78a55147a0984513551786a20d54a825515808e0e2aa89c04724ad54461a9834f170b2e6c1738b84aa1f0d441aa9404aa1b0ba41739508aa174dd40a0550982824dd435d5507812602faa82c09f04e1540e2d8950180a20e6aa7fc5b1266d53ce350812308ad53be3ad87690df1539e01d9254a99f1a6c35d54c58eb61da437a54c186a60d5402e8234a97f193c33a548788725002975c43d25d5509e1a4870511254f960fd93e4905b20b444c46a98d52509aa19c0b303de067a922c75724e9483e104843f280131860e89258979f184c31e4b4b83ae13e2202c0dd08092cf63aa87650d152cd6027802d00f64ba41c04b298f0e1be2552c7910df1297606f80e10049296e2998a338f224e8a364d3bf06c10c760bb870506390576364815d0591287e103830d861a533a507c29d27e61d5c922480b86860984a054175840e038c0ba94f3053506f628b819e82eb05d4507944326124c3c08c4175a61e4c240de820729da510c507817501c6027ca7a821929d2097c057834f1ad235ac5558bcf29f60bf461694e510161fc450f836905060d0c5a58b18943f2f3c12f80af18c20ce41414175a61e2974a7d82fd141e081c07181bd013e53d4a7494ed069e05d45e88369286628cc58d8b4b18c505d610380e3037a027ca7a94e9143e2974a7d82fd141e08641b48a5b166a5394405881502ea2a9411d8ab38af64b7a552c75900220194a5580cc82eb2ca412f8277167a160c382833904760c7c0ba922694b706f410394ed013e53a407194f5288653ec17e83690eb21764552827714b64c2432194c494b7038c10392732956296a52eca0f26124c3c6734a1f941e4c2450f930f155d287e10394f914ba081ca76944301c606f404f94f529d24c24559920f04ee184c50f520f941e))) (q (q (ReplayFast.packedGroup 6 0x181474547d3abda20ca273ce8b0eb20e4c6ff849908da1dac310868b1d422c1c27d80af03ce153c0ea855507be39fca1884e70cda01b4af78e9089cf0f7c04a8593154e50c4418883b106a19b441e87b7114e3a5ca6a83b92a8a02fc97e84e701aa07bc3e94d73914e02fc31b853d831e1c7c29e45d38ba622326b2cf2f26de39126aac5970b2a3c6a68bcf610dd23b7a682c61304ed2c1e24a95ae954f0f641c1455b8422223434d8e2a872702bc0ea81dd0726388c70b81b50ab515762a985550b6616c46fa936f1c25156e1ee8e2b1d421d642a787670dea1b9c2ad84e3960e140c68b43b195fa140c67243938726138c1d883dd0eb21d9c37a854f0aa648f22adc5511a210ec61c983b109c60f74aec8ea10dce153c2a88f6109c234342a98551098e3412272c6e70dde3b9a271cea11e8e139437384e289cb1d643b386f489c7153c2a98ce529a2335a256c5530aaa16cc2d88e3926de3c7a228c5530aaa16cc2d88e3526de3c021d8c3931d421d643b386f508a23c1478d86e7095a38d41d8854f0aa615446aa8d6509922a9a1d8c5b3041a1b9c240859506e213847868f2907621a5420044ad9e361b9c6b985530aaa4dbc1ff8f00880322349c443ff8a9e154c2a285510aaa33046728cdf19ae10041ff855d0ab6139427184ad09564c12228c7670eb21bd41c98ea1257e1b9c69b8450a57f3a8495f85b30b622a4a95fcea10ece1d6437a84510dde4a9615f8ee69b4f01740444d378062165c2a785510aea16cc2d88a931a6e122c24d95cd1a8e352c41b85012ba534de01895af08da4e0cae64a938aa61554723936f1e6511461f780310b2e0db42a9855108a23d1c23f95cd106220f46d392a506f64bb47618211111a34441d8c54f0aa615541d88d371a5a132454952a58aa2126c7b084e11a8d3ca62a985512b69369e2a985510aee1a5495f95b51ec1114601885970a9e154424595cd106e22bc228849b1a8e352c28086be88a3122c2cb85530aa204ac23586950d750e4e75085530aa23cf47b480950b2a0e4c236955308a23c446d38f5906f64bb475e869b0dce4dfa6d3cf3d012a0e4c7508f692aa64a94228cea11ed216543ac87672bb23d6437a86e7076e0dc42a785530aa21554af884a91e524dbcaf28e411b4e083402782450bc2226c450879d0f5e1144aa8807aabe3154c2a885551aaa34b41d78d08aaa711b41db8001000a00c40148f111b4e5764af28f591e521a64254955287270e4c013803107163c421c9cf692b5e3d6434c8ea10b2a3cf404a95f12bd64dcc788847907b2154c2a8855519f233ec677838708a20ec41c98830a6e701149b955f1ab5e3d647b383df1ed23a843ac87670dea11cc3738d00abd7084415e8ebc876f154c2aa85b30b6239049b78f28872720f41b883b70f3a223402483932bd557be0878446abdb1e8c2ed55eb8b564bd479447a58f4a0e02a6ed50728ce237aa05c5510aaa4b7269fcd3f0a9e154c6a184c91a9534fe2a7855309a634fa43ac0570b6e0e6240ec6992b924a1a3edc1090885014e34d87cb0b3a0db4445811d0d7a1aec0f6817929ba0a94151850b09d20cec0ac887110ea203440e87db29ca014ca054d538a9e154c2a884cb1aa557a602f92f4abcf0f5c1bf55e58aa61554ad15291a52220daabac57b2ae9578e2d29280abc3167452855df82824a0c41b8380abbb16949cb55db87b20e1aaecc4972b5d49f613f927cabaf154c2a88555078a0f0c00f95d58b1211aa76ecedd10750f2e2a88555015618741e54aa38a9e154454983af15452a4e2a785551525036e2a88555078a0f0c009857d071d035e06b80db0f39574e45786b495272a4c2638a94aba3065450155cf8aa61544ad655cd87de0e1a551caa3098e2a9aae5c1412b934dd435e55c783aa07742a88aa70a0613f45038a9b02a206daae2c2dd05be0aacae1c22f0b1d508606e9420ab834c5409e55bf89ae56f64328832ab77154c65555b98aaa154c65c55b78aa615441d78cd0a767079c0ea85a529ce4a04087539da7660d82981c78108664c0c9ce8676a7674ecc41454d78dbe153c2a984d329ad56d6095846aab6722bc44f55af8aa61544ad755b1892237caad7c12b08c9399634d811d070a20c441d88370ffa1f2c73255ad86f64bb2ad5c2c3054556a66ec936f1b71569e2a885552b4b18441e155a380be0e92ad0c71b03160cb2acfc34106762952aa5c59d117a23143fe8839000e0e129ffc7790e064ffaa18c6050b36552aa0dd41b286156767f9908307b241faa6ec69f0e0a0a929e6c06927992bc6a6e8af0ab371e3c37e46ff8f121bfaaccc11d0d36050497cd2f90549565ea3185deab2b165c9e5c6ef048617824f9c1cd279527a64f489f2ab2716545ed559180ae088a95fc09507ba4afaac7c2a50fd64cbaac6c5bf074d562e3c786f50eca1a22ac4c6e709a9561e2708cfaab0b184c32255838c261902ac0c611078d55fe35a86290bb555f637385daaaf718741e45545812a0f7c05e54d5812a1814a6a553780a20e62a93d511032a23143e49286a65f181c13f932e859b0b3411d550f8e221ceaa86c5b10bc153561ef83b6a89f18a4665486190c23b763e581409db30fc41c14ed38eba1d5439d4ecf8db65352764c01f01993b1627693569ccb22bc152888b06761af272fc1f1289d396e09186a108b1) (ReplayFast.packedGroup 6 0x188e2a985551da24dbc71945dd8aa61554ad4455b849e4d52272c5890afe1912271c09f04e913863d8884488ef11dc1ea958681b70dcc270803f01b63a843b081dd09c6156c7149393060e0ae412a830b1c120cac6bf84e524b63832272c23f1c5600b437385dd0b2a153c2a8937f15ba11b427285388ab718841b9855509c2154471592dd1c2e3a843ac87670dea1b9c2ad45dd8aa6154434c869b0abb387cad68e0089c73a841b984e101b61d643b386f71c56381c374803f0aa2155496e8e1709c638a492d8e0d07ae32ca2adce291c561d843ac85510aaa382439d87271a7a359c1d78d1e89c738ac70386e90b2a157401f854f0aa24e4c11f84e30582573c70f869909ca14e4321846d0cce1aecad985dc89cb16542ae871f0a6e1adca3088bf2ade3832271c7610eb207540ee80cd013e3824966832d15b90dce270803f01b63a843ac854f03aa07743b38551160e06c427195a72bba0af415f853b0a7e03346aa86f7269a4b34236871f0032027c2728add1dfa3bdc7298ef30d321afc1b9820f0c1622f444685ab0b624bd477744e381b613840d887610eb2153c2a8873b0a7d138605e8dc0880311cc6a1419d8dce1ad206dc7610eb2036c39f80db033a10047b88f690e563bf2200c4010e4a1ca477d44019ece1c9c77c419d9bfe1d64750854f0ece154415f86f71d363abc73986e91ada359c27f8d1e81b702f46ff87610eb20674200873d01b63a843ac87672b4e3bcc7a38729057e1bdc76b86e91a3d036e0ce8ea10ec21d640ea81dd0ece0af415f832b259a1bdc06d8dcf037237cc6e586e92695036e3ac8767057e1bdc3b0873d080206742d38ea101b619142c48f291d5e154424584e30dd2345c76384e10e52344a271c54f0aa2344427181511a0110060ce8ea10ec21d640ee87671df20af415f873d1ed20cac37b8ee30dd2313c5dd83391a3d06762d38ea10ec21d640ce8371080237a41db95eb27260af415f823f0e7a3da475e8ee30c8619142ca869b0dd2199c300946f0bb910063b087590e7a06741ea8ea10ece154415f86f701b6374c6e78df31b96576439486e91bca13846b340db8b4e191430980db28c24ecc1c9c15101950676ad38ea10ec21d642a787670aa23cf477982bf0e7a3d1c37b8ed70e521ba46b684ff1acd036e0ee8761065a3a843ac87671cae3c4477582bd057e3c6c37b873d1d6a3b3439483130dd2319a05ec3932b4e02f462f83931d421d843ac87671c561bd437380db1c461ce41f987251a3d036e71586e7079637ec303820f0aba164c1bc80db08da06742498e1f06e61a64200419d88da154c2a88e0d09420db450e92ed1062156c70040db879637ec2c980db1c1a00c44cb8485070902f67508c5f0b260e4c1e585510aaa27d43da8b07112202f472b84511e1a083c13f860706e6223c59c883f050e0f141e180190b064bd478084a907364aa40288e351b36092c11c40bd9d420e4c62f89f50f6a224458383cb017a06742388e60833b0f2c0ce8e688693188c2ed419d8b2600c41f88383106e22bc1e586e70d6a1c9c72940bd9d42317c2c9803107e20e4c4fa87b5070620d4453883b0f6e20c4931836d112213ec3ac85450ece1544107809304fe181c6b2932f017a4a5ca838635111a1bd41a4831128ee05dc19d81ef0cd219ac2d7819d0fae2262448cb070aee2a9c448859300620fc41e58e61012609fc94b871f11592a9e5838d731e19265e303827f01260fc40188aa68f6b27d475083cb1cce1ed472b80311cc60fcc2c9847f070620dc45789971cd21c9435a49978d2a3ca473088918d323aba3dac9f51d421ed434a8f291c9a3aba3dace6713ea3a842c987610eb21d9c39c86f511221ed469b83b68f6b0db4303820f0f6a22347b48831090a2872448c60704fe083c2c984511e223c6c1f98725132e4a6a3dac3f100620db4303827f041e2244446929b0f6a20c4a83851b14393936303820f0b263a441b68e4d076e3d6423c86990fbe2872748c60704fe083c2c98f0d08a23c441b983f30e4a1a6494d4e679d421b9c7574e4d86da122c93e929514393596303820f0b260db41c18831106a223445385d10c6927d60578ea11aca1d9c3ac86f50b521dac34581e70a9e07542aa89f529ce57ba4fac1e70a9e07542aa811513ea3a426b2c2bf09c9317e1c980af1d4238a46b2859718be3c626b2cea1072638a4aeb8f5f0796399c6b280af0aa215541e1860118be3c640188e4d10620e1423c8f709c9b083c7264c5f8aa215541e1857d07964e5c7b38e670ec21d642a781d503ba15447b88739057a0cb477d81b91d820c4c3948c5e9acb154c2aa85b30b623592726c373111a1a647b84d738d323c6a273c4411e110e4e1c98dff09ce54cc0188e7e89cf0e4c6ff8b071d42139c7578d731ebe1a6402184731c9a54c478c4e4d8dce16549bf4d73872637fc5838d730ec207743b380430b4e085c15e832b0d5a3b7c73c827b1c993b7e3b581e70c2609cc93d822b053939162208f369c27048c152487587f621d26b9c3931bfe57747458e7f07b21d647508eaf0ece1b9c37a8bba915b153c2a885390a7e11b40c7838728ce02fa273ceaf0726139c7098e8b0c0a0f7c6b987b7115a4bf473c4d7387be02542a78551017e063c29d4aa78a9e154441d88350f6e35ca273caa709ce384e1408e78954f)) (q (ReplayFast.packedGroup 6 0x3ac14b53e99ad22ac42648d5c908729bc63482f51965088e2db80571086088a9f0cc7518260b9c53d5389830a49029c1c2f714d12cde50d8b4905ce2cda9bfc5250dd92dae05080c896c7286c5b184cf16d54d2e67f862b1a054cbe3158c889a9f18ac3168cb49a9335245588d4f099e35a297ac4c919a90cbe0c5832ea5db33ac3178cb0a5d701a411c52d3a5d201fa5b0c62b0c5a2d82961ca7b19d2134c671503b81ce40ea6a4cd491556133454c4d4989a613446a452bf9c3e52ea950c45b09354a5e1048440a4fb1d5c3b286fca4f71b140ac9304a4b7017402d82e0a47f0044a9e523d9462131c517522189a6132c5e44bcb946a2f442648bcaa43b10ec2b64eeb80263baa7a2c3d71e89484e5d682f5172547761748a22a07b1d5c3b285f10ded371e34d811d1b8d210e3f38843255140ee04f82969ed3077c0874f67a68a01e27acc20725993d160288f109e7b1d5c3b286f49e5f1c9c5d74f11805a3c423efc7df25153ca602f958c9e3f2eac5d78629173d3c4603c8f01a5d2237277dc181065519be44388b50cdd3be681d83d720713bde10081169de70f6481e4eef813e03225c8cb9102853bae00c80849dcf07340ec810e9dc7481c90983d920c13b7e19694a9031203325aec20103652cae5958b5d0c5e2dc276cc03309223b5e34d92e29d9b017c1d34ec796e20cfc5a44ebd8d3604741524e91ab2e0e0a734c2b90655399e0718e638402043a730c11d07f9396605382748cd31de4334481d88fa20723f6c3710fd9395e2ca94c080eb090403a4e5380623b62726c5992a4d239632788e49c8f10aca2441bd83e606f2721c431287139063c193e09c7b0ce49504e3b83f64fa271cc4851ae538de2cd95e697b716ec5ed44558a06115271ac0312bb538ce2cb93868dff0d4437f4e318b665652717c0312b9938a62c98f449c47166c72c4e1f89a652f270bc0dd285538261a192d284cf09fc1334aa782c62a9a6ffc33d27850c7619d831c9bf707c4a094de9840a516a6e7c1f3281d372e3c5921c943b0db450e4a0d86da2832464c34f119121ce3c2887292b300e44ac4373826e0dca6e0c0e525d5015602a8e429b7307340ec81149b3f165c46e4d8380824ec2133c0930c0e099a6b9c59d070935c627683c89acf4fcc1384d658db652226acc5bb0b7a1dba69bc52d1a6d0b1e36282c69aab168c12e4d43813e026c14d4d3788b6344268bc01f002a042c0d780c69a23060c27a4c5f840a159a627c06707492f6e306859f0b1d2ce62e183a695bb018c0f44aa7845a0b7a551c42f086632c2550cce7199e133c53f4a93840203840f449f584aa022a4cbc2bb036d256612c92e4920f155407281e8915b241c2c748998dbe558a448c89107da0f5c8ee4891a3aa0f6c8e847d7a47e2ab491f84c51ab11e9e30e80ab0a5e0f223ccc65d0b1d1c1e3c29220880f0354215864d080d1bb610587988d3b027c13b466b8f0e1bd2334c5070e065234a5688d9037e514222ac17903e6067a1ffc2e905ce2ab21e5cf47079639a21fec69b05450ec62808a8c827b131466940d780ba021202ac4510b9e015471a83b10aa615442aa80bd1bfe36e4aec940b1c7a38e42548cb919a20ebc65540558b9e036c2e787d70b2e11446b8836f059a153c2a985450aaa19a41c28831107620dc419879f10b21f2c45788690f460ffc44c866b1c7a12a422b845512b232e4669839b0d3a1c1c06b8055112204f499886ed02f207cc0e587a7112a22041fe855e8cd7154c2a8837b25da19aa44cc5530aa2047c08e8e3d2b5a38c2448c2cd0a9e154c2aa85cf29ae176c33388911972334c21384411c7522463ac854f0ece1bd499343ff8a9e154c2a883ff19a2334c27f8caa87ff13ec2e787d708a2165c3348385106e22bc09b837d095238f425283fe908b095404447d78066036a3dac00107090ffe2a9855106f64bb4ad78e3107fe37fa335ce3107ff553472343b18cd204dc3ac854f0aa607540ee87670aa2173c3358e4107fe38e4a058db9036a065c57a8af915ee131c37a83b08cd711443ac85530ece173c37a866b199a335c24984a91c790ffe2288d711c82391c3ac87670b9e1b9c37a83fe8cd71b9c72346698bba188e24384891e3517762d4846d0711156e0b68a50895b05b453944518aa61554742936f1c5d0ede08f9524859b16c42d985cf0c462a4c16684510f6a036a166c2cd0b6216cc54986e70ece173c3ac86f50c4612b46ff8a9b09320eda256c2cd0b6216cc54986e70ece173c3ac86f50c4612b41db849315350ede2a78aad2b8e0eda256c2cd0b6216cc54986e70c4615bc2ba86bb118a1f24256866b023e2f4c0a08669005e16a412a92df0bb90b3625685b10b6616ac3eb816d0ab619a4af28e37049e017416647d78b9e036a2adc5b10b662a4c37386230ade15d435d88bd0ffa12b42d5816d0cd2579471b8eb70ab60474ad547b58dce15bc2ba92c28e7f20d445386308c4716c42d98a930b6216cc2398481091219ac1db8b071bfd12b62e780db0b6616c431186ef0ece173c3ac86fd0aa615442aa816f121e12b408f811d0cd64bb475b936f1c6112b62d885b30c4605bc3b385cf0eb21bf4377854f155a154c55084c10aa215bc2ba85552aba2a8c25692dd0bba2a4c017950b17b519ae2a985551c7a4dbc79146698aa615546cf936f1b05) (q (ReplayFast.packedGroup 6 0x289ab4fcc7518d25a762168c72ad3730fc19b8b98ad335a6419e833317115a6655e833115a959ee1098024a3bb2e148ee8a3493f727ecb3d55afab5e2eeab25c8190ff25082b1cd64b2c715a5e199833d171559de19b8c3aac8f04bc23249fb85ea27eab22c2612841335eb229647199a131466b5229a452338a1ffc3ff2cee0bd45265213a42628a24a7c1f703e2280247ec8fd129d5a563c18360ad27109c653568f85d20bd45255661a02a1ba480c48fdacc20bd447e5553aaa629eab46c7830ce9589e4b184d312bd584eb09968b0cfa4f4c33d95ed0cb2195c3b296271d9a5a345e89648ad1b5a2c33d95ed0cfa584c9e986590182589c32b8ecd01061d94a6c5627840219f432c86570eca571c08981172c4e030c03194d8ac275a2c33d95ed0cfa196432b968d1d9a5a3cb098bd10cf1584eb47968b2d1a020cb095691a57e32bab09c63b0cb2195c766867b2bda5a44b0994d2ad231d7c3ab863b019a1cf404e860d0cb247dc32b853b2c3213e4a36825505815a3e907968aad1b5a2c33d95ed0cfa1964ae381130426033400c96271672082433cc67929a530b661682e715555a2e3068e1f842a19025c7c26105152b6e70f92bf14cd2b0e5c78adb06622b0ab44c7830ce142660b69098ad0f1e0c338968591764f025c7c33d06662e3aae2c2ff2b89570e17f816728de574cae155d9953a57649a64111839e077c0885683a57e387c53c5681867a0ccc512567fac9607dc0f88a04acfb04d4250567b959e0b9c5035679a92214fab3bc3ff185d253e4a7890e8817185420583c2a75b07f49d656758a524e8a9d6c0b30a2a4eb2b39c057044959c60a881baa78b146c9e2566f8a621cf29e7c529279d59b68d291ab07ae469ab35c4d311d146be8d78024acd304d4234561da9362712a5dc2a72c3a0caa4dcc057297526de01a8084933726e44cd82f505de26da4dcc9c3134a0b9c4dc54078a66501ab17c67b2c5d599e252845b0a7d387e95f8e1f09a23322b32c12b09351ab615586ac9c271a6c70956138eca12dc5f09612acc70d0446d49fb93fe0ba44fd566191fa0ba447c494f929e0b9c4a251af8eda1dac09691aea71306249c4565f8412039421d8114acbb095412582deacb70b7412782e0acb3059ca69565782624902b2ac4bb29a5594ea9394d2aca31dfc1ae53e9825605526abc33515a92a7e9f48d57153e2aaa6abc4d30996355a54fc4c7153d593e0728416aaa303840354a69949e0ba45344c05aaa23012b26cc7519d20bd453d564b83fe07cc0fc89fe954f2a9ca7b5649897a534ab23c4d109963312b22ca7314ea130c53e56439aca534ab20d3a9088158fe2e183a29ed3073c7b4563d80320044116924b00d558ee53c82f519c953c617a8cc0a9b353c4a69d4d329b153c65f094f0ab8f073cae3563994ce07b4573563789a631cab1ac77f0f0633a2b19cc6f18ee130c6365631898e2fba63dcc7518e6109c2168c7aac5f167cb014c5d82f205dc62e562d87ae3c462cd8f10ac5718541e3562981ca1102b13c76d0ed6589604e809b03d1018e03183a6abaf0274aeb56238c2e09d2b10c0a703d1587e0d280cca8bf0734a2f561d83ae0b72b0dd46d0941387e70f8ce4ac3300f40669617803e05525e8c1cf17a1585600c83a6ac27117432a56118c2e09cab07c01901d64fca77dc65b2bfd24ee1578efa91fb23f4177893aac1b133c5d14bc186124c425dfcbbf17660ebc5e0560b839e12ea701ce030689582696f82170072044a72cc3291cb20caaaecc18904e9571e0ef811697a3077c08a4bc5839a0da25e1cbc3146a2f145e84bc3ab8e57645e1527783ae49dab03c60d0c7d58160c082a70655580630b84e2a8eb1d7c3ab960090df21bc44b431d863a0cec0bb9474ac0716ec2fa56018e7657fe30686408f3319843cc55fd855e0caa779d1df1de64762afdc017004203325c3c2e7170d57e61858aa4abef2e945d684c3174557d65d68a2909a22e8aaf9c181269957be17f82272bdd57c601e8154abdf0aac16d55ed8eae1d9418586f6abd7117425d84b702ca0e9aaf3cb9305ce2df25f0c37b06ee12da5c2cbe1170951b61bd86ab0b1d23362648ba486070c0ca3682271199576e1838364abb3571c5e28a2c925f24bc2c755d783520332ae9c2ab05b9573601a808889d31c240bd84e8ab8f13442668a30aa4f12f4a9384b6ab6b028c13a55b397522e842108b9eab5f134c51555ab8272068281ec30b207956a629793ce91930c1c464559581662af2ac8c2a7251d561e0b382e0aadf40ec9f944e180a2540c2708078aac7017c20b555d839a13d2aa9c4d11995554617a82e7186555161008906aa7b14c42525531a776190aa93c16108d15496153934ca577056416347a180f21eac3d048738f0a4aec439550b98ee31cc2698a60aa0f149c27b53fb975228a42698bac91c323849fd948c9ecf01447b38f2aa9af31d41738c12a9a349bc0b454c1864207a2a5ec43b27492f1626784d3178946be09881e8a05b46bc81a902b07ae40b2a5dc5b7073952261eb88dea8ef062c0c28468a8df059c16f545ba622112aa28c01b010951262db9590a8730c247ac5221a4422f2aa18c1f10682238294bc10f252e044a922c86f1049236e0bc88db2919068e1049244834306840df81a2a8571d7c3ab873aa8274ddc065540f874e) (ReplayFast.packedGroup 6 0xf8c1e69786af331644bcbc54b0a8e1214373837f2f2b56f426a578d8b2215342a385a71bda0f8c336843510aa20ccbc6579389da32b21dac54d0a920ed2bc8c83710d2135abc7c49526ad5e36242837eaf17125476257818a92151cbc057898a9a152c024805f072e3cb299ac479070a4cd422957879eca37b47a0952b1eb9114e2a4854b0d32114abc2c5a31d3d031601a92c50826028427880c503d15e0e0508024aeff15242a584790d325dfc46f57818e4a147abbfd33508a5218e42c8862aefb026c0509258876715342a486050765135e0b684d6aa5f15342a5952e876b02541da577b907a21dabbcc7950ac95dde6588ca7195e5dd63ca92ceaee701441cb57718d420a8ab0ec78d06c918ce39385990c6521ce0ff887281af00e406b549bac3a526c6578429194d5dbe1a986d10edd55ee055957aaedb10f407192792ecb01a4bb24c6198c2159abb5c5ed0bce163abb4c6cf0ded5d9e3ab841aa44b489411e5595816a5652bb2c5cb074d5d8e36b84bcaeab196c93c975505315d862c1857d0bf5430e0398a56a177430c85983d521755d7e00c80e72ebb08ec93c575b8d4e1a8c3b7575981ce0a6ababc49327a95d560738276aea7170411d575194de27140398b4c84a30944523574fa58a1c6430e832cae9b0cfc921574b828e05349b557498f1e4a9a9a3c0dd268d5d1e2cf85f4ae8b1b34365858eae871e4c1849316ae831e3c9b886cb0ded5cfe326842b0ce95cde0fd9736ae7b14c42b2573b8d9e1bd2b9cc1df08355cde36480fcae6b10e432c87950d215cce3c98f58ae631e1c39c572fae5e10f432c878912b21a42b97c43d01ca3bdab96c4b100ce0ea203fc6cf097901f603f800100f95cae2ce888b0d365722a6ec3f129b95ca68b8847f22a10d6e326835aae4f171c3b75725a79a0a74332963eae471e442b4405d804a4dac02e829cae4307ec92147f58c9e19d43fa828e8ff715341a686530ff60a3ab8fc58500c55bd6b7a914b22e21244844571d8e0a06faab8c57b2ae15c6e30c83c2ae33183c31f57178a6e1d02b8ac75f0ea61a2aa51c75f0ea65c4c34553c18ebe1d4c347431f8bda179c96341bf866209843c1864f037e0a340e081c5294506fe3fb92d5102a208c18f81bf27815c4e2f485ef258d4f763c8927486b71e0c9ee835a828b17cc3c78690827f0514002813eae1f065c0cd907cada3339c639834115f15b3e8a6901507b2456a9aec02b26b901d601580749ca7166c72955118b325442726c02f1c994ede0ff93b6968719f45a156b583625b3aaf7c78b2d69541e3879506aba71e34aed55a98daa574aa6dc6d52bdd4aee17792ba9c7300b471c493b8e2a24eaa37c70f2b514bae36d946e9423172c97548078422201a3ebd6d114221f5a91ec05f29b5488601a81092441103e2078b388b7719ec2dd5221a7a6033254dc2f105e62a6a5e5cbcb244248f2b5fd13122460fc480251c3ae1e346a50ad6bf142946c68e191b107c60fac81551b1a05e0fc48d851c3a38646e41f29034ae2308242b5570f9a2a134c544570d8dd61bbc8ba46798cf250aab78c1090d195a6e00a801b0111584e01c96f88cf35a6c33d87650cd65a6c33e961317a2195cb7886591d9a483c33c505987c20f3c8a35053a0b25a8c8294a1194225b466648ccd098e3312b4bd6d1090a121c84751f18c2a0f0a55fcb952d2e2afa829d05307a60f948f85053a08e0f34829570b8dce4df2b84c05f16715c1e9dd968296370cdc58d57058b3e1902b81d3570a5e4fa2b80c5a529cd5b5602e96d4adff075c27a56fd8a3e21e643c8834a09b0f5482656fb98fa0cf4580537d8b3a00cc248937d0d7d5be62d38216adef0fa41f79148adeb5bd4847848b20fd5bd6247848d22a15bce8978fb121960914b5b56f1ac265a6ca15867d02255bbe1798aacaddb082421d92eeadd7038c08745c58b8a08dab44d6892d294e7e3c0939f0ce95ba62499514adcf2d045ac82f514255b76b6e9694adcb0a9c54e466f8f0219bc2af56e39f6244bc12290caad375a6ca154fef97261c1c5d44b2d9646282c17a8b2c9f4343947f782431f414396123824121c95a6e2d3947495872b0cb4d568991765a22b70d6dd27815a4eb498cb0adbf1b9c76b56dd91765a32ab0c0992ac15b6e5cb8ac106662e325afc20706cd2d0e2d295fe942b28545af82f516855b6608f847b14a15b5e0168ed6adab171411c52ada2ee12448464fe98b3a4ab27cec02d25c53e567f48f931f2a11e47ce4fe9adaa124423d8fe8adab3f8c23e8fdcada70f8c78856d1a2a2122483f56cf807a12549f44ec9802a3b22b66c6990d795b2e6658cb7084e3322b64c5a30bf1584eb09942aad8f2d3c2108b548b7716ecb62c59f0bf1584eb099392ad87571ca2f8117120e018ab60ccd3098a29e2b5fccb305e631a2914d229195d5af65ac8b55098e2d4ab5dcc6905e229bab5cc65d258a593a65fc421197d5ade5ac8b5509a6284ab5ac5310ad50a4e1499622ad671d5cb58c7650df14b4e46e802d25a55abe019849125c55ab6028804f21a159a63559668ad375a6c57356aba51e534aaf6c5f32bd95aa66548a6f09a232caaa9d55319d15a9e3368cb0ad4b0f5c42156a387a20f8c8a35699ad322b845c98337187159fe874827f2285487e13d921f21ed58e6b3f9638ac27584ca1556a1970a))))) (q (q (q (ReplayFast.packedGroup 6 0x116236838f008a12046bc84ed091211cc70e43a1890235e20b0c485090211cc78784ed1e15009e2a68547197a11740628ead0a8a151c20f802706f633dc22d846119921e640a984af073e1c4c2c783bd24b20794072876f139e05846718431195d05862a2854711ce1e3c67386b319c9054e3cc841508360ef40ef97630b1d009e2a5854719a6117420f8857004e1d943af8411169612ea013c41f10ae0e7c1bb845d018a1c4c22e841f0826077c92c83bf02c2215c1d08377086a031475681531eb61aec229885f106e2a4421a8ead1e2a16741c280270049054e20f8857082612d42a281e10ede11740ef9259077e05841d0839f06ee4a140628ead0a8e009453c8c11195e2a440a985f519c64bdc37987932d3a339ca8f82e715ed054e3c7878919ca339c3598cc902a61282548c547195e29e41c4838d2502539c69b811115f2273c0598db302da35ea209c41f10ae0e7c1bb845d018a12ec3ae86d30826496444fc3bd0b1d104e0ec841309f111762a4854708ba336a42bc4b9096e077c3b2841a88bb5ce4b9e845d086a0314756841f113e11b465d89df10ae0e7c35d85f5290e1e5410297a693bf4f74367960a913f5cf420f856d08ba3ab43a6854d0a92070c3a489df0976073c2b393dd24ea13ec3ca889f0a665bb46458b0b152234cc69a8d3119e60bd41a0862906bb4ff41ae56ed93be107c22e84bb039e49d43ca875727ba077c5f084b72e7a10d40628ead0a920e7c92c97990bea3d6c229885f106e547c7b597950782191c013979b2502539cb76579b886a4bfc78a5795a58a597a44fc549113d277eb9e841f0ada1d543b286cf0aca4e949e8927509f60744bca925913bd5e5622e841f0eaa49d40e784b906ee4e9436b86d30eca03142a4858f0c221a3cbcc49df8a9a15240e381c30e92322c58589df19e62a446998d3505ea0d04bc3d433289a0d72b9ec41f08ba3b943c59275039e5ce425d86cf2f495ce62a4854b19a13b963c5973c997715342a48cbb039e074425e807f0eca106c6918d3309a22a4265dd3dd24ea1d543ab878b097a5ce4bcd4af78c523b9222ed7a12f0e5e541bd8435018a15342a4854b083e2bdc3ab87910f2a1e2cbcc8cd1197633746708cad08ba106420d8629073e17d42c786111ed52bdebd09787083e15b42b293a527a25cf427d8549038e1d246388ce1195a2bdc4e683410166397abd0d7871d5a152420f97a127a25e8cbd3c5410ac95e8e2a4841f1d5a5e1cbca97a32f325e8493a81d306f615342a2854b19a232ecbd286cf2f3e196418f876eaf4b15246638cdf09a229dabccccdd2f3232b2bd1c545274a08243ab875b0f221e2c2b3812f2f36150423284690832106c2c484b1237e07a2bd0c7910f16227abcac41f03a249d43ca9794af3715342a488571a455e562a685492f2a32ec65680e52f3310c44e657958a923372bc3c5490a8e336abbbd4e70225585e2428f148d7711b435d53eb83164faa75cc54d0a963ae26a0cf3f079a3c524f2c9e50862350267ccd091a161acc67c48578a9a152442b43d187a23c5aac4c3e108f20f941e684911e76376c70a9397ad6a3ce299accc10d66330a389c7130e2e163a7abc65924b13d06072841a9d8b01141c74eb99a4234b43598d2e9d67167499a4cf78a96151c6694cf593de1acc4f648bf81520f2244fccc719c21acc66f48678026585a431ccf70d6633d242bcd330d6634d235dcf5b071211e478a44359d5a219c7a0866d0a9a152c2a38eb310c61aec75c83e70dce120421a885709a9218e2a585471e161b9c239886309a91aee75980c51d5a1aec432c48908e64e5c70e46bb9d5a1b9c433866d0b2a56244348865113e22fc2ed85750d753ae67ab84731d713ace433866d1d6618842e7841f2eed3ace433866d2f423ab43738f410b2a0f9c1f597871e063c3c6e884ed2a561624762978f10d22194705889f117e12242ed954d0aea3acc72b82b91d955e1e43383eb07ce0314bc38de72f13124c1c45787818a4a027a0c5952f113cb62408f0e9ab71e442b248679ab60314aac485790ae219a75cceb91ead218e43184529af312247104d5b9d5a165473e8d791cfa356c7568ded1e5a11e4229885b10ca5e62796c5951e5a5e6c7a04f2d8b2a5e541d68f5d0b2a3d94bc384ed0b125e3c71380331e593ae6229885b10ca56226adcead018a356c1f283cd1b7e5e5c24285951d723cb401982bd1c293ae62ca8eb90d361b9cac486bb10ca22fabcbc6110c82191401f93b1014247dcb9780c89ab73ab42ca979698af15342a480990c160eea5e4c54b0a8e315c5e483391ab50aee75982bb1d95211601c8844aef70eccbbd9780af4315342a383d1076610d442a8848af3f1e3cb9d40c58b520312bcec01b02a95e66ac4848108e612247b2978d9eba5ad471355898a96151cac457778a9a151cbbb57858a52317a762c54b0a8e1b9c26a846d091211cc7058ec51e15031673e8ead0b225e1406285a72f1a5e561f09796af1b16447b2978987c65e5a796c54b0a8e1214373979507090316bc28ead0b2203146bcc3e52f2d0316bc28ead0b0215f42c885452f1a5e6423c933508a6009c016803310b6217c41f88372a5e0dfc1f183cd0b4e389c7968d791b5a3d040d89789014247dc012812501895e662d39798af370f34bcb57999d5a5e1427d857d2f32) (ReplayFast.packedGroup 6 0x196421e9258a40f07cc281855ea3f318b42168515273d4776309869ca0c31e249c042258d360892465c8cb027d417690f9338a0b72c944d980731451411e36d95869edf13b4b344f5d8b664f2a447c04f048254e242dc3f11a0e444a420d59513651ad62f6974488af55ec9b383c48737029420683c4869316142bf85f4801b12a42d8836f0dce11cc34c8457001a00241cd88410f3e20fc457889b111e0d2435a44578d3216c42cc84a90dce115c42d88590f4622f4abf486188120e9a22cc86108b13d6e113829c81f34efc07c47d982b21f6495d4eb983de02cca0a4e2f85ce5b723f4c27d0c6e1fa498d48db82ee0cec0cf450b8a16236a05fc09503360f7405f43fd891638ba110c7fd041a1a6c08e888d0f3a08841fe4e5f8aa650b26bcc6a9056d35c62bf863c9adf02e472f4a8b8c5a2a2a18dc177063535863ca93d09abf12946b884a09abb1a6408f95089aa302840d184189a8308040db40ff980a2ac207cc0f9038203fa69ec1d7065534ee3bc81790a16397a275c4ff075e157ca2984ea9a730f5c92f47f78fe21fda69bc79306120d9269ac79706c934ce38a95fc9a6310bc9d64d2f817218bc1424d2d809e34ae2cb8df08b8b171493386909a4309c405196209a1707bc9f84cf799ee418482483e320b5240648080249a130fa41f3904699f3048cbb84cf799ee0f941f8921699ef481c1f591f899eb18441e44cbd8bd617c42c74cbba9a207a2628d4670175278e1f189e2971731445de83351715314619f833118a127964f296a09943166c2cb859d24353236238848520b9322e2cf85f70c7931fe179938298c32ac41788ca08cd30ebc3344c5f8c5a18bc6a84c23a99a2f543178d6e8bef160c2be85f69697162c2c0863c961b160ca754b0bad2e32a2581cd6514224baa57bc3550f2a196c3b74a9785520b6254ac75f06552a46a1e81b29507195434549ef88123ca24f6c02f032a02fa4f5c5891edd27961ab91dc93c70df490a83e507c2417a4f0d6f1136d277e303863693bb5c3c7f98199200d17865808d030a2e33f2151c37f26f6395a112c5b3058a090c2f0889b24a61ff41128009054526ae02192e491bb083c049879c91b31a0c321489f8aa6155420948658a9e1554084844690c751a446e48578952540a3edc54f0aaa1f6a3a6c11f08fa116634c84588de74c3c22146bb942203bcbb2445d8306081429481b6886b195434844138b7e0e8a200c78b0a4e15921e8c0352f050ef694796692509071e104856682c31c4c2c783bd09ed054e0c5871b065503166168c9a808b19841cf841a804f107c75680c508ba009c200841324ea073c0e8816102a6011492c84170eca198432e8377097611842c7415382c2009c20f841324ea074c0e881cf08ba159429293a5080203142a283d1038e25a40a943d191da054e0a983d10eca1e6423084ba87a31c4c3b792590da6227a0e3c161004e107c209845d0aca149429384fb27a215b42188af318da333c3a681c70e920d04a1987d511b21cbc310927f19950586013845d083e104c2b285250a9a32dc013841f082649d40e7845d0aca149c27d93d1274a10042b68ead0a9a05846b2807f086a218c1e88d3d09a22a5a1e8c54d038e070c3a486b3191a2c3454a8c2306820b9cbc3416187a23ab4062845d004e107c20985650a4e10042a683770d764cd4013841f082649d40e9845d0aca149420080c50a8a1b3c4ef979f09de0e2494481608d7749d40e985650a4e15342a288630d9e277c27784610caa1dba1e8c027083e104c93a81d308ba15942928527274a10040628ead0a9a151435d86cf13be13bc3b796070712329c0b0cead018a1174013841f082615940b083d08d7710d443184310d750586276886502c11aee69d86b31a7110d64f186b313c1104e20f845d004e10043aa843508261e2c3c88ead0a9a4cd465b44358a4a52440e7856688271004013845d018a104c1c683890a4a116c24f44138802009c22e84130a4a4a82209c41f018a1174200875517c2054c01387950f2217d420941538b0a0e7c0a94413818a009c3ca845d0f161aeca8f841f1d5a10d420087570f22104c7b58ccf289e32a235dc41f1d5a031421a845d08021d5c01387910f2a104c63084150a4a0e7c1c485f51a8232a2209c46d008a10541cf83890bea585a200c02708ba0314756854d0a96107c20986bb0eae1e443ca878b1a5a35846ae8d09086218a44f682090832159c276951f0a4a10047ae46bb8a9a152c65c802708ba107c2b285250a963314013841f24ea074422e85650a4a149c9e8856d018a3ab435d838902c2496432e86590c7a1bcc1e8d58907a23c0a379c1c70386152c63f8b0315060d046fd944d27891aee013841f08ba1594293854b19b1104e013845d018a3ab42a6854b083e1aec37986b30826159493a852703a234bc022925888273ab437986b30d76009c22e80c50a9a152c3ca878b1a5e342c2098419008b01140b046f3883e009c22e854d0a961bcc69085250aca159c3ca82091a5627742188cf08de7009c22e80c50a96107c37985251dca159462f856728f21e54104951f1956152c42b843119a9215e2a589ef13d626ac314851d1ec91bce2a58cc48d771b7c013845d1d5a152c20f87570aca4e94293852519f23ae432c89e508271b7c3598cf50862357a1dfc4891c49)) (q (ReplayFast.packedGroup 6 0x20844c5488792be225444396ed12b5221e4ab88ed110e262a476c4d111fd19de3c1867691131e04213864d111119be0f9866e91d718a44b2477186ea0ddc1bc837b0ee1225647688f112a61494236920f040625740ab895511d60ebc059889491db23b44b1879111e211b429885251696254c4ae896512c2055c31488ef075e2554b8494bd126a390c475489586ee0de41bd904b0952413a444c8951112481a337c4270c9a19ba47bc98313011336266890e919f221c0abc15712ad20861a081f10efe13ec26982f5130e50c4292882b104a25ac4c287d51042230c0bc819f119e0f7ca4648f38986255a478c8f111fd23be1bb837906f623ba478c4c512ad23be90884a9241123b626588fe91a75c24a5e8203126e23bc7218988910b3234821847320911f663ec89811013260c48247d9898213144854771a3da12a48f446c188623ae2201d53b2e410b2e4ad82c7899223fa00ec4fb031e00720abc533122901ce1718770803b00741bb837b0972077c1bc8be10eca10740eb875d09f23b3c2c685810b16161c269891d128226344bb81ed02f20d2c95d82ef0a921f6440480dd104624e40399651067a24ba00ec37706f612e40ef837917c21d9420e81d70eba13e40ab86c12dda3b3c2538023003a008400b890911f2243c48188f51216240421081f302f21df41d7855f09d62214440874b101a214c16382cb1c2e100c1768222910f23fcb7684d112c51fae36882da8247048c3e0c313054a1fac98d47bd83020c9a3b8d2cd11f91bce01080171e2512fe33c93bc8857093411d4429854e0b6c16c875d1a790c16780807a86071d743a986f8841716dcb39420386ee0de432c8439082901ce0398175129901ce4a6830508520c0c0399425122901ce161820311da13ecb84842b03ea12fc48c8923123e1dd4379891100e6082c3e0830912411bce1839311123a134c49086b38f260d9225fc8ed09f65d0c0fa82c32e1200742c3837706f64c3c99d937712ce0c1c3aa8757047653d414e84bf01a21acc469855f110e1ef43798927098e24a2379c1f500e603f2215c8ed09f65c2447a974312062434487864d261e4cec485830711e623da101c42b2722080c47a442b8f1a00742c383692ba60744bae420391da13ecb84878d06d2574c10143038852253418288ed09f61bcc215878d11e20c0cb8482fd124a080c966442b86ee0dec4898ecf06060bf4492842b123e2624ba184cb132910aeb84842b123225d4ba184cb12f910ae3b8820b26762442105c42b01aa07d403980fd04161ef4443855e8ee31dc43ba93171245082e3e089152e864c444c9420383ea080c10589191222247448f80d500e6234c98c492585fa34d2489c1f52e12244c49e894704065d0c4a2877326760c1c49280730f82508c4a147c181aa10ac32685d90f811bce37988f891e7176498146f3885223d4379894c85a30b4411d48f1a722244a214c94d060a23c4476842911e602cc49548f3ae1224b4499858d0b02162c2c39497261e24ba22ac3d7202d10a698788ed2e12257c4aa81ef12ca0d0c05884fb0852373c44187cf11b611541bc837b12924fac4ae48f1929a574c9b448ed91da4c3c47848edacd634dc47948e9839a4b32379c20329f10c164a683050dda23c447484cf122e23b2182c94d060a1bca4b3c96713261e044ca49678ef61df44c846b39326242c2658986860b0c1424ec37506f6054424e430d84060d9a182d391061a520c101801d0b0e259c11d83050d65259e10183630042283c0ec82030b164ddc4cb8757246a09dc14c430da906080c9c8830d0d671604010858b06ea005c1bc80c90c8a25a4992896d12e625c428286b322e11bce4a68021002e031c379491786ea0dec24d48d3885210cc4bd46f3a6d25c241ba8379122e1bcc2c0858b2ba61912379d32512de196c37988d2922f245c33385810b1619044b34bc58f1a2f149a6496786ea0de499295d312e5245e33397090b02162c1ba83790e3e18fc992892b12ce245c06a842b0c9a51eab87c52929055c26332837706f203bc20e56f183ae073c0db56ed8d9e2f82a41c183290525a61ba8379264a25a2b50c7110e79260e26984c92d42260c367897ead4313245f0897e8e8703bc3a1569da46a4ddab3cc57b0b0a179c541562b82fa051c0db56218602564259cd48116720a72b0bc7370e6a1dbab05d6790a8557f6bad8468a7471e549d155af8b8e1b6ca94559581ca10f408a55898a2e07cc98e55878b8e1b3ca94471d89de1c72abfc6592e114f7610493dcaa731834307876ea9eb073c0ef94f4a75b196c9d654c1a666163c309829a85a70b4ca605509a87a08040f481150182492aa81c7870df953ae30686132779534605c850aa90f5204b159486976f56bc5db5487a4e20a62a3cc79127a14a8607492a0a153082408a50a3a8f2428c24290a8a8f3121c24491daa8d3520493854678f1a543a8ddd1b308e646eaa29c27504e2513e30d832aa89b0dfc2d99596a867095437d542d87ca00c41c154158e4e4df29fec4ed09414cd63099334a6f316749bc53f185524a3a9e5c03307054f1607280df078d4efe34d82a4a75b1e2434853a59a8603329c1c7550eca1a42728c3131ca209a299acd0504e6028c14e52a187824962933c7912ed1497e8b484852291487e071829ca43700e4042521781ca) (ReplayFast.packedGroup 6 0x149cb884d3b9aae2b824fed59f13fa0cd44ff48ef844e536c109821502be25344c2480985fa2024a5d82dd0ea623ba1adc42306b5021e01a8086828b57b40a24d118d36166439386070d7a22f493187fd1ca132f60b58d5c97c34ca4a7948df8b3a122c1f687252522237a5edc5f30df52d2e146874b27ed2bde1f9914e95bb10bc28993b4954f1b3c37c480b84c2592c4054a979e7a1a42548c06715b92a0e05992ca94bb25dc0da40ab8156187413a4a3383023502507c64d0c5a5b824fdc0ed0049278e19e93b493bb19e447e499781862d72470c7790c5e0cfc470471788b652442959276808347dc2be939525ba1c5c05080411b06032496d852d1a82125c6884001800200240a049958b8216fc0358024932700f44c749918e1e1cea4c7c09d2c3d07ce0f991f8931b12549a745e58a4a15a40e794908bc717942b785e2931700acaa745c38b865c9a00bc0172981262600b9508930f005cb3c4985802e521235ac0170d69260e00b8cbc87a3005c1e84161802e0582389c0170e25260600b8a8292ff005c5484435802e10d202ec01700b925f600b94a292f7005ca1f4977802e50f24bac0172e250c7e00b831e92e7005cba04971802e5d124b7c0172e9525b600b93ec92d7005c8d74969802e57124b3c0172b85259600b967a92c7005c9c44961802e51024afc0172c79257600b8aa68f33005c3cc495b802e2f6a4abc01714b9255600b94f692a7005c95b494d802e4cca119c0170465252e00b93708cab005c32a4949802e4aca4a3c01725ed251600b92d89287005c9634941802e492a323c0170c8d24fe00b9240804b005c012458f802e163a22bd27108ae47c4bac493d8d4e13bc2354939823a1a6c403438180620e0249bc75f0d2124362bf890c8b1712042c546778c9e19da49ac3411a7524ce21d8d509207107c4f146d38da6240a1fec59d07f924be0fd9694925b153c57b415f82be2a5a495c65d254124a60138e18924f009c7474925804e3c1a491c0271e9d24860138f4c923f009c76d491d804e397248dc0271bbd24660138f50922f009c79a4915804e3d22489c01726d5014e2a4805292230974b79490f869649ea486c5852c35242e24a970292135ae47a0490586ae27ea481c5852bd51fb610787ec9203121c46548ff90b6407247ec0e524b123ee21880b50c5a4bea47cc78b282d0a3e9ec92d7051d23de3ca92b091eb009c77a48f3885e23c6926855e91df073c96648eda22a0c4c87748eb8a2e4ed23a2c0d50e8923a632684272d19234e387873c919f10b4456c515276922561048dca88eb225423884752135225684e848723651d163bf97368e67005c072835302ce1b6cb2d89072cae027408a47318e661d14398482184c2193c9d08670863b07b428b816f063920263ae875511d20caa3efc5c104a64d523ecc32b064e1dc630d84e289d7193427546f381ca546a358c1b101424f9a2b9c5730e7d1a8601995c1070918f631e905922b20f348a5463da2ae458c1ea91488b1b005c38a87192ed5162e242847323f511be240847f08de47f22c3c9dd26c51606a21830e8a1340348a383f122b913ae3c1939c899b167c31e449d8f1e17cc37b444f907a5582210c75f0e790dee36882de860b00b418243798d621abc3ef4377a2de34e48ac43758eba1cf2165c6790d1d05e60bc8509067a35ba163cee320aa47cc1ef9048840722448ef91d907aa47820abc679243d008e32c868a8043038c7ad401d8f2e4c5a00bc37506f6007401080170936202200bc021002e5bb4266402186ee0dec00b84b9039e00745f087550ad25bb41ba890b1326134424d88f6802f00742c685810b16161c1658021115a261c00b8a33093a262c268897e802f00741ba837b0936008448d858b0b0e16042c688ad003a008c1ba801706f625fc0aa8139217a42bc23790ac8043007448b88f0803b10844ad82c712be0074227920f040610844ad8021002e1bcc063818f2e1e25744a9815706f22552227c9530842256c22784eb0a622d2c2368021003a005c3ec80c70ee202bc27d896112ca055c31488ef0d420ebc4a6921d12a91f6600e837506f606c4299916d12ad1dc6227842112b6257429284eb91e6258a227c9530842256c00e8021002e1e4422785310a4a14cc06394bd12aa25745a584eb12c11a860f887832cc513ae1d788eb11dd113e21088f112b50de61bc837b089e0ebc3b8848721691086210818f119e5bb4b1388fe884357ec00e4123a376121423891c480e71a84091401d90420b1c4ad8be10eba0de41bd83770972075c27c96ed10420074269898f0eca077c20e89551d9e1d540e780730fb20dd4a63892112a60ebc25082bf057a4b348d3832b129500761bb8be10eca0de41bd84b903be1074b7681cf0eba075c27c87d91042155c487890912061df4a6388f512a607cc00e817908420a84275832b0e1223ea3ecc8210fb22024266c4cf09991f6641096ed0aae16342c0858b0b0e1f644bf84cf1159221e220844b01ca1072410c88712be225429285310a6616342c0858b06ea161c1bc837b09420afc988894d12ca2084b7687910df222b448d896b130a234c368834112ea24fc1d782e7234d2086298889506f60dd425082bf262225944a685330b02162c1bb837910423b3c4a988fd0c8a40b2410c58d0b02162c2c388ad1236))) (q (q (ReplayFast.packedGroup 6 0x2f420f86890ab600cc75081dd28e620d445388330f46165c1668053047e0db42aa8ea90cda181431885db042e15ecaf48eaf1d0a0de41fd897888a3014c11f961300a907762ad80bd079a3a2c2ad80bd07ca0f8cad3940b1bdd014e2ad8033017a014c0ee8ea10b2e51cca168385079a56c4248940b1e8d0776029855b105e12ac02a405380aa20cc3d1805303ba1b7c2288ea109570964255445188a2156a255c0bd0a9e1554b63405380a63aba228c2cd266d014e02a805304b22d320dac95900a9014e41987a3036a014c2ad80bd1d420b3499b8e290dd23aa402a80391ce60954b7c41b58ab6167402a95e900be377c2d587ff1d41014e6ba855b0922167441b88af10761f2c41887fd006606d479195cf1d6e1a6c9bc80531aa65aba226c25927250dce2ad84790b2e38cc41d88370f9622bc0da425b87b2210a0dac55b092200cc09b837d036a3a6c2a78551089a4a1cb6684a10a79079e01892e2817b156c1be80bd0abe12a41b98451198a079c019850303b9079e2ad837d036a3a6c74b8cc5160e1f6c02a876b03ce153c2a98db51c561574018869b25c61b7c26386eb1c0e366c12d87df18225af46fa821b053a2fc2228c0bd0abe12a47a5855f0ab606d474d8b072b9e3d5475d8e1b0d364de426596ae86e73a8405e855f095612a42ad837d01b6188c719883b106e20cc3e588af0f4611443b0855b06fa036c311803306e63a842cb87590ece1bd42a28f612b9e3b0c08e81410286132c27e45458ab60df431180330b2e153c2a285510aaa1b9cb578d570d2e1a5443284a11aee34fc6938d4b1a8e222446548658ab60df431180330aa61544ae7846b0236050c27ec19509f91d866f295cf1be655346e244518eb2153c2a9876708a21bf4a6944518ab60df406d86231d4238cc41987a30b2e157c02a87610eb2153c3b382550dea4e4c39d8451264e362a228c55b06fa188c0198597059a01540da8e9b0a9e1544432853f0cce063c2ed84cb119502f62ad8055113e3a842cb80bd08a23c846d88dd910ca036c3338033070a20cc3d18d571e651146af28054817b227c02a95e51d4211442ad8597006236c41c288330f4638c47688837115e02f4799954d05723ada3edc7db00a9157e2a7855319a6154c2a794d30eb21d9c37c83012b72374c02a87590aa61d9c37a87df13fa06d43b581e70aa61e140ff855f11020a74429840517dd38061a088729ba756dcadd4db18ab60df46624d9b8a9e154c18094d29b1f304410d8bf0981f131cb18821b181d362eb6c8f4b2b9e3d549bc8eba9aff05b49bc455d8aa615442ae4cc5836a3a6c3118cc51e3638ac2388b071ec1331631181b51d3612142398e0d160e3c32502d6c10982133c53a49fd8612268e63784c914c1140e36f85530aa23abc721869b0d32140a4c5ccc9198a1324539489f913e3a1202ac0550ece1d6437c81dc8f4b1a6c1628e6124ca395a0eac7b1131501560ea823f04ae036c12480550ab60df44d1455b9a0e39fa0f1cd330b1d07560ea87590ece1bd40eec54f0aa6534a0eac1d503ba0ae42d1875906d2078c3b3830f04a20b820eec76103ba0ae419582bf05c607541848d0725c206cc73c96971afe1b7c3d28571140a0e1441b88af13fa3b0c6c58db1023a156a4fec5710d361afc7008d8f02da27f2502cf1b0d363ad23d2cd7f0dbe366c3d28e0d1ba605b40ca8a008f4b06d42a792e31d86362c6f9811d032a05b44ff8a050f4a0f943834d9b9b364b8c6d84e439cfe4b8c7574d8ba54a38aa4d1cea11b1639fc027859726ba4ba44c549a19346268426389a484ff09fca6e4e19a51620c43fe811d0d3639842ce928b078620dc17795669aff3864019802d1afd3866706802b1b35377e2a985551bbd10ae2e0842a9bc300ccaef4ddf8b7e0eaa6eec5c10bf1355e166957c9a7700cc46547a580661e92542c5530aa23b04ad68f5e93031af42bb92fc8a07140c73648999a762bfa27ecefd299e3ac21e1d28b00663b720dac1b5078613f2281d5ad1d2d13f62a78cae836b140c44c8981078613ec0ea81dd0aa213f45428151036a1d643b384a519034e3c37a48998786154c2a78898950b53f468f45059902140464445038a060f0c5774503878615442818cac89fb0f0c2a7855109fa343468c850519f9260627d87610eb21cf227ec9810a1e13f468949819a06140467d43b187622a12273c5890afe19021e1c3c31302153c2aa8ddd079e0f542738d57078637744c0854f0aaa11041ee83cf1c85355e1e189810a9e15542208dde878715442aa95a71aae0f0a6eec9810a9e15546ee8f0507c239126eec9810a9e15542208ddf1e6e578c1f48ddc9adf169432049819ade15542a8898107863a2a6b7c5550aa226041e183cf07ba0f6c1ea8de11c321a0c6b7938f1e3138663b587591d1e1a3a6f0c3d507ba0f3c3b587590d1639fc2a785552bc638646f04e8f9e12390eaf18de0930326042c185891296390c2a8851309fe338272ec0112ae5390e4c085830b12252c2a7855119b6141c6734e19a766110a4c0c7591aae35bc4c08e191e860f5478c4e1987da0f6c7824ddf9bbe0f9c1ed8f369bbf3d0c1e78f52930315f42c4938f130135be6b78def07ba3d0a6b7c3f307b637726abc57d0aa2155496e83c5251a355c78c83f31ba5355e1f683ef1bdd354628987069a7b) (ReplayFast.packedGroup 6 0x13e48f6c4af06e547960538276a3c304041bc893ea3bf12848b68a72a38b3e6ca7151bf8d9e2ca28ddc6db10c946ce38a8719130532662df976287970d441b983cb193132ee4ac8f2128be571c65d803f2d860804ac6977d0199187e3ae861ea35f25c437a51a98c221072828c3cd20a1469e060897a8c3f187c4f45159a5d6534a197c71b065d42f60c4818512c942d635480cc9e9b00647a650ad8d2e4d2284ec1d303ca043a84dc7552c9124de3a98936a1331e4c2ed418da0b21aa40c6504f9eda074482750598216040c0f450559eda3b9c7318201209f56d42c18622853327a41b9406186aa0a6414d80610475017600c805c920300cc480504b8da20c04a8145038f0e176a11dc503047541263078c998e2a163a02ec01100b9323e72f86d70b1d07760ee8a73191e13246484c09981232920eec1dd099e131464c4f4398063d0c64e504394c231b42688c769fef1294250853f08b6534a7cdc17302de3e6a7b8cff702de3dca7b3c03f1ddd3d8634b8c93825e4d2260ecff71ef5300660e8c00984f1becb414c0185de300254ccc9315320b9c6134f5f8b860e9a7adc5a72b0527a636c86d50b1d26864f489a09eab18641b9456b8f2215aa7a9c57d0d392f8634d8be09ea34cd414c4f4f8c26163a7a6c01f02d13d2e81986e7206d3d2634b858e9347268c6394f47a8b2138a7a1c2ef14cd3cde1a18a6c9e6b1a1c081810b06e6033436e86470aa53cce32f894d127609da748c1731d213c8e33c9606896b019c25a4f2183a6079408b4e978fbe18fc33c8e969e3f1cf40d882c092c7075c4b187609d9f1f7c3224bdf9d9e1bbc37591e494872f7c1738a429e37398c7688b5c9e331d6c3b6868a9e27102496d4f0dab92050a784c647189d3c1e4b1832c9e0b092410a9549279a5d94034928f0db6259c32e977d05522592780c02d0b2e3d9a77ec6450e16163a77acb8b18d1304e6748a7b05de304a4d3c0b9016a269a771c0b115c13b7610a95829db70d8c1b281d1283d3b460a389569d9f46b437391a8844b1ba41124ec38e7a1d742e689429d831f7c3b786449d771b743b74eb99dce2d7275bc32d0e32078a75ace6d0eba540a758c09f0fb209c2757ca9d24d22fc2604cc0905de29b2620cc4106723292754c1d903a225bc0d94ea18b4e2f3a168c5c905a13a6e3c4942b0d153a5e255863e9d2305bc7c84e8fa1323f2a745c6850432099411e95750a063a169b682c09cff0864132855505aa1f7c2c74e7381420f1c066858325b639ca73cc02d128d39ce10c826503d225043114e6d8f0e1cea136c26d03c708540f14e57899631da722c23b12ee25040f4405d803601726face451bea2b82722c33f067a2bfa721c1af035207a258ace43067e0cf458a47ff82161ffa119c0e306aa030c0c095f30aa608cc4bc864714d1390e64b834315c938ce3d69283027d0756243816d26ba1a8441d800903a938c62ab84d4931f4eb432247ff807a1ffc4c789789c5716c46f945e39c721b9c2f18832895725c42554e298586129c36e4e1b88da5a0a706c5450109381e11e8623030252ca6fac34318f137ce2cb8e909bdf165cacb942c9b1719eca4f8613266a029c6c54de5a612190a6efc2070229376602785b31e61374e33d8d8a9b8b2f8c51f82f517e9113e01680790f520f342274db58f1e49f43484db18b3e55ac2fa4d9b8d5203226c7c7110a06252a6c5c5e90b3e1a042a7858e9af3154c0664d77825200926bac7250e5645126acc0592ac5355e1a882ad0d5200926a9c1d303ca0452602c7550eca1a3a534c12d02d103fe6028a6901fd353e1bd82df0b7a17d26a5c86909a92d4e5a98b550992284a3f4c6070fd1351e38984f69a7f0d442c683729a4f0624690c1850049178e3d185e2998b4c249a09698896b12d4a2e4c1d85ce0bd460e4cbb8abe52ca1e9d00922920f4c8a34bf1842a19125f7cbef0d1a4e3ca8e811297df578c2d2977686d70dac5c7d6a322ba0f348a74b07887a49fa549c64f171d2a46ad0966890130a9c4044a8584d60624a06829a94cb1e2c9f749fd88124dba4c4c4851f3925e6032806103d125ce0ec92db237e197420d495d8b2a4942112c59504490c8619081e892a716749c349478922222c98a8d7291cf0d541a98d8f04c9232e05381e8913f0c2c37d48899e3e22066a792ec90cb0bfc4ae482f878e0f1430c84f48fff042c2a8405380a62a42043c053010d170e02985c28fbf014ca9c47db80a657f23b7c0532c2d0b4e02982d28ed7014c4c4476780a632ea3b0c0531a411d660298d788dff014cb2346a980a6589234bc0532eb5188e02992248bb7014cbb7455f80a62a4a2aec0531ab1156e02986fe8aab014c354455380a652aa2a8c05312a504be029812e8a9f014ca14454580a64c1a29ec05311cd140e029935289fb014c97844ab80a6251a228c05325110f2e02992b486f3014c937437380a61dba0f4c05303d10b363c485f32a061d7436689730e75077653384c114c906d64b886f881b7014c54883a6817b02ac9e3405380a606d406d4053836a014a02ac5770d79014e029940b2b4e0eb405e855b00663a840ee9473106a229c2cb80551ee237cc1e5866d0f8d015675083730dce014cad380bd0ab600cc75081dd28e620cc3d18597059a176cb57866d0d362a12029ce8b08a2015401c876b0eb2)) (q (ReplayFast.packedGroup 6 0x183c106cf070bbd01ae2f9878f20ba1a2c4c393810c2e588cb08818903c50196683843f087a510c0a28065089e1a0c035976d2eca097410694a105720afc75796990bbe5a0c29b84a480d701942d3867d0d06113c21f9443028a083401f810b020608cc9cc806b0432092413283cb1d5e3b7c15682a7057a0c944bc8e8a87970514a21843f00ca113c34185a7041a00fc081867d021608cc03582490d0a5a642ef83cb02fa25dc0d481a5045a3a1439e43cb818208641328103021625e482c897b128229a43b382c080d7097415c82bf1d5e5a642ef96830a6e3504b78806b12ed08ce8ee86132942027c32293a504664d82106c44f00ca1a0c33e868504163b9c84e9443028a084c106825d1e36363a106c2b9057e3abc5ae96988417169c30986451dce082c12e933505724d32105d09d1dce0514a218d8f1cce02de117905480cb113c03280b7007e082cb8a843d2eda040c085820d1dbe0514a21825b9d36177a106c09f2a0a3c246bc420b889e019405b810b020600fc21e97651a0e10fc0a294430bd2095c343958d0746082c03394b325d6115482c85531e26575c0c1820d04b60f2c8ae916f07aa453a1e5c27d1a7243b212dcb8b1802320c282912c816f10f4bb2976d028a3da4773909d20ba02dcb8a825d1cd209cc13885832c2902de21e814520ba49c4bb2976d1a0e10fca2185ef0bd219fc343958d00c60e8c00c855f09f2359c13a83cb0c3612bc195873b057a14fcb4b84a1264a5bea032c44f028a510c05b803f0206042c12d8b3d2e2a3a6c6fa80c10bbe21940c085530656191c15c8a6900ca09722efc5df18f20ce461c47a98f121cea2efc33f0662313212dc145089e02dc2f48257049a082c22a843f04b655440b294d288ab392413e8ea484b71a1c0858103087e0514a21820d248237d2106c9750e75082e9b0867f007e545c04f84e32a0a162430d84291e6902de2278d07087e10f40a294430cce08fc7b4905d24e2083422a820b04b60924aa890d1016d096e683820d20ba49c412d44559a0e083412b825b84b6401480b96a52019096e140915d04b644c2227cd07087a0514a21808104aa092c08484552afe3b3494e95a30b8e4bac22786852aea156c99a87a904f6177c87547a99b7a40147148f5e8bbf09ec8738e4918023b041f790f288ab092c9b08105021a04244ac82551a0e10fc21e81452886199c227867d08aa177c8048e7b04f643ac309940517e2156c21489628bbf020412590d1021208fc2cb85df11361e7c3f18fff0f52402a3f1c5970bbe228441c80311c360e1222ad015225e09ec42190f501565b3a227c24b26c204244ac80811a0e10fc21e81450cce08fc82e80ab0416434405b820da0120a048a740b7a43a177c45088392d0611b41bf83850a1202dc22a420ba02a0a048b941458416051410585f3228203cc333823f087a341c89a8597041a44dcbb290cd089e3ecc0168dd8889f0954ac3849c841b4504079823f1e0250cc7d9420b841a113c089820b226a189e2d4928084170834227945f02263ecc10580f30cce08fc01686272282165c6ec90cd1e0a5d942e5939904da51f2313c44f1f66083489d8113041603cc11f85e9049a433402796d3228619ec65d444f84160834a218667047e020c12a824b12b255fc348875517de450486685b3227644d49378def25d625b4803977d2b45082e10680f30cce08fc6e0913704163ecc089844f22821a3478095e32269113e89d805101e608fc2f7824d26c2189cab495e31b1644e489a844f21d1189e89d805101e6450cb6992812269082e10694430cce08fc12a824b12b243345f79141226a49bc2cb82c31e561f8c105420da88603cc333823f087a10fc6839135041a45042cb8627228619f434288b7226e5d9486685b311225d942d38d071cea020412a81091d9a568c7af91210b8e55d49758e298e1e3b0460095a5283522de2cb80f3047e3c047958fb31136092c3cf90cd0f534aa425394d28c4f341c89a859701e608fc3d491372eca43342d9862711233ecc016804f1e61189ebb28d07226a095408495a322424bac31347a99a0e44d4079823f1e023ecc12a81092242401c1f88842841b341c89a843d1cea510c079823f0bde17a412b824d04b21a0c33f86872242450c10683a7074600440b292eb0c4e52cc82c8f132bae22446004627a00e0fc4600420da26a450c2cd8fb3005a4334027820d06da39d489b92770b6e22dc03c8f1106e61ea4313879f24a62234954820b0d2a38a2227c3fb089d4a1e6fa82ad0402030c4ab8552a4f71b6ca695277a19a450c7d991352272013cb164d8fad3237d46998d8ea4df4484932cbff14fa29241748a6092c718e40408963280a07a469995d914d21b5c4a550558c7218ec4a182989ccf399c82a5251967a566a926ccad17d232bc63493b71889492e31e8ca8a48303044bd94d285971e2416552258f1219e43484bffa44a2ffa91ac3d307ca0f34806522585ce0bd460a521d8b2e48462c9914ea413255c73150d18b5616cc2d883a721a1481e5378caf09a632ca8fed4f114e13d168928f45224d47ee67e870718f947e653f8a61140224d453b4c87aeca5922600d55f18025a3c5314c019802321a8f0c10723c13dc60b781731f1930767b88c1ca3e7167c32251f184ee5d542e0975e878712441e144f98e26) (q (ReplayFast.packedGroup 6 0x194592467f8616282a2e2d73b119902a605483c483ff07fc505453d8182030c012428f93f2289a0ffc5c50cf207fc36883530b8a14f414785e70bda12aa2e2c28f03fe1e3c03285c5160e19fc21f86f32eca0b2a379c67f03fe10fc032830125d6233233fc28f0bda08fcb0445c58bda1b443c783531d9d0a3e14781fe85973594466428f8da21e3c37a41ff94161e3c0ff806528722e4a0ffca0b03fe0d5c032920f051e107c10688cd0d9e1c5c5d3428fa41e07fc11f80650b8a4d8414788cd2f3e17b42f38679059618e437995b30cfd1bce3c486f30b1e074c3858e5e851f07fcb97920f00ca21cc46a41ffa41e3544147843f00ca07fc20f867f86ae38a2147d20f047e0a3c2e2c78f0b8a4e6432d974929d64e349248cbd23e10a3e9b081ff06ae01945908065119a5e7c2f6878f00ca0a3c90b8e4f24fd07fe505920f03fe2784032878f119a5cec3c7867f1645278611f806504021bcc3c7887313c217b4b0449e180ca4e3446a46f3ab2a37044f086f283ff01940ff887385e20b9451141ffa41e35449078d3f02a2080403281ff030251fca5884fb0a5a5d3c90b95b310e62ea26a8c06527f507fe3c7806517520d5c0ff8baf1aa22e2420f85592b661c14a01862124fd34fe032820c97b32b141a08bd891ab2ea45b98b7d17424ae410d88d4964723343678baf1a7e2c8a714ca3517522af45cf85151fdd2e9e51a8ba9173e2e9c27f8fee9aa328d45d48baf1aa22e7a6c7ca370a2628aa512ca37066a28926bcc147029a0092591c335171127e651b834113f12c865d78341157928d65c982f11451282e032920f27f50a3e5c98b7316fa2ea41478ba0919b28a44668ba891ab4b5c9a3443d887a2e6c1788a34887b0bcc17b8a2684b72c8c50582e716410836514960d1751019610680652726584cb7c85a72c12096ca21843d00863ae43428ee7213a004c6628d8f1af110f67738f690ff5096e10680652df2004c2d39609087a560434180432c264e4c98980f304b63ecc803913520fa450489c91210b2e091c1ec816b25a5096e10680652df2004c2d39609087a560421f841f00864e4c98982b92886401c89a907d227244448a283d911aa096a43ac87514c20bcc53e4c3b8b2a30ea61ecc3d066e2b9270dd1f523de4112628c4ab16612b5e87491352276433489b83fb22711fee6fa85df04022d742a9814d1da100de0dc81bb006e25da056c1d7015a25021c0c03118a20e023b3c9770ecd0fa6198833d15ad0b861a98941004a07a409882e087c303743fd43cf87d20f3c1f0903e9bb30de40aa497b969a25ec5f44dd38dae1732147c21b051d362e32d96d49af34d84a4f4cbd92e234fa27cc59f2ec21912106c20d09f21a3265dc0110032515410b4c8786f204bc2504c439bea06042ef4c3b848a37625f7d4b729b113e603292e109f12b7e0158cbc95a71214b6b4a6785ee0bc4575487585ee0bc463b428f81ba194c14743fb879a182c04c83fb1c5a21d24f0c05f2b9925ee10d8c0a92c71324655461bad762d32105c61b04e50516105814515a60ce4576458d80a2013c870455fadde299a27cc20d04ef2564089420d841a13e413b830124a109de032827725c20f2a13bc4f9041a1e3c33f85db0bda019430d858d0abe09da27cc4f9041a1e3c03292e112c513e627c897a932322dc77c49878a6e5a624bdc20d0f1e258e79e868a89f30f2c21e806525ca3f549b0804312b219fc989820d0f1e49c42c08d3f28861bc459984f8927b09c47a687609137226c8f348b787be48ea44dd1d9214e4de48c447e3a1c63f5c12291e28a8726442a14687a35640a41f891a48b0309cc138857d0abf004c10b444faeca3592167ccaf196a2bbc28b825b995e4ed4634420d887e10f4032820d2626113cb8a8f190d0e4e642af803f0216510c2c08edf0fc60ae415f889b059e42d412d818f1f6644d483e91451cf2444244dd04729a51f8e01f971525be15ec76f857d23ee3c6498986a5142a456411c897904b6575c10145818d0e01942c087e2912345047d9824521991f8e47186a5a1ce44c413e91208d0f113c78c80650abe4b7c01f810b0206027c7a3857b0afa09dc066938126c206049138e448abf510c2af820d1ed2113c59e843f087a1a1c15c82e12eca590a343cf69190e0b7a2afc06511c61604282d00522620a0489044f9a05a3ec483d816d14dd113e03285a32ec24b949708a4700264d8413a83cba0ba59fc99c432589661282119c93d0941083621f843d00ca04344ac8039167a083401c8217253a075cb24420d9e321514044414586620cfc56f406b971630ec19c8c8880cb019410695c728be01ac19285a7288605141e586450c1e08ca1e5c06b064a01941068f2128be05143c48639244a19e46e9869d04ae17a44ba837312961a9478f8cc4864b0514a21806b00ca0834ae3945f27820b2c119c5df250e0caa106c06b04b2019404089e128860514912893704964d84a50820c84170cf41a18337188501ae032811304b21a3491285a71b72510c0a286452aea177c3098eb680cb510c0a2806500d600fc085820b0cfa169c119830b059a19143078edf0bbd082e01f85f30f1e5c5434593812c023b7c12d406b828a0194035867d0be61e3ca2183251dce082c18582cd2aea3adc2ef4325828a019403585a72886095416686450c26) (ReplayFast.packedGroup 6 0x341c31e8f1fa49a2e7a78dcdfd1d56251c7354f1986a604b4a454a9f826618b454f461f8eca187a098c033270904b609681309db301943214e298cda44c270dcb25175a17645d54d5f894212946af84ed2ba92bde70d86e72d9d2b9671483c88c2b18548048af72295185630a83ed07de405a30ad16f07e2404a13fc27f21cd142657285088bef185430c84fd0bed3a169fe84a49c5318547aa4e198f323d02232c4ed08c9354e742803300623fca1eed04107ba47aa63fd5a32a52198447e496392c632ba094c1292cf93186ac18948944f17dcb82484586a61b443ef43c7974a28a42658bac8113341c044437b8a6659c2180c51515fd09d67168cd68113022c13a8a27021a0c041e394ed108a00e40448da700b60decb5f4c298e96500a422cb6d060221141e34bb198521332422ced10df50f1e18094b7011609d401c808900be0f1cb5f8e6726223d643aa94d8878f2db42fe83010116289c20f94b704ea190cb0e83c72b0210ec74d8e6719ca31dc891900507de1c1a1e3ce6715bd0c06630830906021b7cb09827515ca14240458a27020a52dc01c82bf0572211410b935f1db22ec42be83c708762b942848d5f04193186b09827515ca14240458a27021a52dc01c82171c5215f4b2f83c696432c845c94bb98812556c7664a27a96e022c13a8b4707a656045dc8a27247a3d042dd927c944f09d45dc8d6501162f446a994b707a62d1cac08db9120e081c5b685a7144d2ee604594b704ea0f4c5a39581177231847a085bb1e792ee60458bd11aa652dc13a83d3168e56046dc8907040e597c5dc830e98c3017c422429986a60a62513c3d30c224f148548d532a3e238c513855f13d210b4630900f2dee458a614c78703692f160a9957a95cb2b94a1790168a7f054c5e2969d0a7d2b961eb8c28958f2b345728a03162232445634c618cf21dba614c3df20112fbe29781ba95730bdc1758c28863b284c5aa8ab916b60c7459d4b6f89223862439d367267e1d0a12dc87304b5289e5138a1b16de2d22513cc7f18c109d66838275144e2fbcb99808a97df09d4513931101163d643aa803917dd377e2c1857d0bf10dee1bd8b32944f256413a96130df628548989005224600c42cd8383007220c40448da70f3e017c8659125255232cc2658a6e90e721cc5bd82eb144d32ee80a908b22ea446c8a681950e4e2a1213ad3132d3652dc045827506120c0436f961300720afc15c884526be255c76c8b9f17630f2c65d8d6700ba1d7c33c8c4306551cae5de872b0e0d0b86abd815304f109d6a5b808b05c6584c5b68ddf021a041401c82b9042e369c2be8e29261e0c3c5d882e107961d9490f82749c5300e45dc830f06d21d545f74bb9908a017cb214bb1883e10ec7148a2b17722e545d884eb83ee13aa6efc08b2d363c6401c8dde9e33022cb4d830f00720ae46d38957208e42a4a694ddf92ae377a789d693195d3c26899907b0922448a578caf115f13c1e1a08c3899ff33f44eb843319fd3b7e76f97289e0b4e9c8994ed9a26a451483e8ed922213be63c391ae9dbf1214240914a97f32fe467f8c7d183232445404ed18b3e3b3e2fc85832e0939e673c913a9d375c3489786e722653a2e2c2846a9d0b4024017907e9cf3403c84281951c5d2dbe17a8b6e9ccf21d4b734e458bb244ba717d149222a45a44a3908487f744a489190cb224a439c1fd91269ae316246b84e2d894a1284292846a9c532ee459385d91775386e8a8915f07b240623e9c5970fa60e1256fd127200a0f648914a0f839e06ca166c30b059911f623e8ade91df108c50748e185fe23ba283c50711c132460fb8c90879f107c1e742918522413a6aec0651e45251e01989469a5f0bf43594c53868634ba542c4912e5509fe018827e92cf1b6c4b3490d8b12243238ac71518a5039e0738a849a7b1e2c69e440383de100a151c59d0545218e0168862993b11f46ae4c918c9e38ba006c59500193046032929685a70d4c1694b6d80ca022a49cc31312710f4e91a83d322ae0f6480749c385ee270a596cbd9173510f621e8b2c96cb1284252852d08d50b9695582e485c3496c1704519993e320c28c8c909433322428b8ae28abf157c50c4a0b879e483482b83d923e90f3e1e78a0a968f2d1c80b93af201d2d1e5a3914907e2459a5a3c3eb07ca453a5a2cc1122512ade17a8ab6942f2d945a282f5142d157e2af82f105ee327250ccb4716da0bd450c4db599da29fc17a8c78982344c41f1912287ff0ffc7a14a63982229e41738c72826304c40f44a4b8f1e36d2172ca6305ca292a6e0cea507e236f26dac6b50df12fbe044805f17dd35968948d51a2460f948024d3fa8be0cb2647c2ad064d314e157832886bb1de41ae4ba79a9a314c19a8c909647239c5aa4b078c8e12ea576c3331899143e2878c88863f0c7c3d44a25944a3e041eb8f88944b0fc41ec8fe484372fd410d8c148a23155ca5c8510846708cc25245e1825e1f6a288c5e10a1e14445844a238a2614545764a0b9c3647bc82849f98a26143464b496392c629ba4f0c63b0f12252c4a18e5e80cb0194505467faeca16fc97583a28b8b563479493e2889f113c975443f855619520ffc10d020a07a2032c0650be607fa032c67f00ca36d421f878f0b8902de3c4821904ca02da46acc8f06e519fe33f81fe8de7289451341ff83fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c41728dd50b824f5c11b806107950b96975969707961a0c1728f7111c60074b0e8a732cce477a172d0cb1f62448c990913305ca35940278fe885d704f403881f929a50b9628293230d0644a20fcc5a3148e4b9400989ab25c2168c98981f91cde4c8428284b90cf61a043098d05064623520fcd2eb1a6a238a030c65b0d023d2432d86810c1e184c3ef86db00c104f6038878f0df61be436586cf26264b9497089ab0026005409e8d5f12c60f4c3418508827b4d248b6898a82670cfc1988a5e80e30bac99d82ed05d607e409982e50df601c409e8367160605d47b88e9b156a2ac45038e0913490d9e37d94d285db5874175c2e500e21bec73341f982660b9437d82bd2d5504ce17286fb00e204f40fc88e30d66282c989813305820d9c1758a1b23be29cc17695212cd256847508a4c85d70b0498986fb11c61284a90878126760baa3c0c5a71d425c6419681cd06c50d9e37d968305821284a9094671eb62a22099c2e503f2282c09e80710df61acc3c088e30086085cb7c813305d6054450d82ed1f410bae359836709a60bac5678c370c560d0c3f1436785da53843f18a0706862ad2099c57f0df61d045af83671da613ec48581cf09762a7c0998a871341282e0fc813d00e20b9437d86b311c6293cb0e8a0b05da294a544c367039a4d02543d0e5249d294ea708a7c949f134c1758c14949b43949568fe09437133c55c4a0baae23e5cb7c42ed8c56282c1768ab48d671acc26982eb18651ace55882ed149d0c0e4f482da85cb17f49708a1100e207e498992e51356004c7b883030d660d7c16083cb14360a9c1728509290e02aa50dca1b07950c0e1e5931306be3f543688d2f060652ec50dd33f0a122a340358a890c56450a509c02d00ed157e34c8f9c8527165c2cd91c880e30a4c0fc80711426157c37d8e9b22622a2c5584809832a34ea2afd3130df64e4cb418a7d0abe11b45ef909f239646dc404903294274b842828a118b461afa404c1950b3a34ea35fc5fd1bbe2ec22afca7b0bb229f225cd07b224644cc9bc910e852707e44d584b926260af402196f90abe1afc40496e30086085c2be84e3013e5a0c14981512749202602196f90d491afe81990371ef640ac80d86e715a5157e2af8a13050246b424291a48abf294c14086be897326ac37d435f9cda1d74594407180e24c821aed32f190908d60ec829e80e34c4c09e84cf09a607e415e804325ca5be437d8a530d7e09f41408a8700e2027c1ae8c2304690d763a08ed314362a7a038cf7b206e40ac038901a861b04b415b407180e23b5a11ad1c30c56347a0eed5a1295214ea09ec1f9027a0d7c25c81dd0abe0d741868aad2c3a08d4a70430d85ee05cc0b782eb238a35a4617862b101235b4631830d16363e421aec2bd06ba2ab417694e1149a4a3c54f435d85ee0bacb558c2e83bb12e41af813d03f207745558aad0bb20d748e441dda6420d7c98984b9027a0af45088aa103ba284c35f4aa1857a11b408c86be950f3e948829103220e43ec03896de94a746948d68fcb17be5b5c8bc4a118086085c2bf82bd06be4c4c25c813d03f21d0448581230d7e2a7c11b96e28d7f53847e691b9142247320eecd490c56077225cc35f027a07e425c86bf1d362ab235fc2f719c912e61af81f909722aac09e8e45155912e625c96f88d7320dc3738d4a86bf04f42fe435d8c5a2a1a11acaab0c562aba0eecd4d09a235b20b8c3792be104f637d8a790d7207e411a8ddf099a04f4178817305d60d7c0ee413d846a1ae45508ddf099a173c09e86cf19c618ac37c87931f9a47340b88ce3199231cc240833f06b904f609e8cc886bf1b3c18196b30df20d7c3c98c9b180618ac94782a7187e0ce47eb41dd85d60bc418196b303ba1e4c2ed86be94375ad45834a13a39a12148dc4a119f3a1a6c8bd46bf984a131461542358d72377c2668119046a3f340b68ce72142054457c834323551ae659486cd2d91101e35f85710d710d7e64f909918610c76b9f92d1080d07e6b5b86fb142607e45aa835f1bbe133c5a98b510d9e2ca437c8b5b099a1e4c3158f9b16660544b10928f05420c721afcb631436132418196b329de2d9c3678b2906e62dc43c98b3716923b1cb10946b251e0d7c59f8c5b16d20a84411817b257908d60b98fba83f31bec2e78b55142607e45a98b570d9e1e0459486f916b61e4c5a0833f04691a4e0218216846b4ae441488b5104a230c31582352d121564a3245c9a48e1a4c03f44b980864c821aed6890e960d7211bd285248e12dc25c85c90d2508d6315867282cb2c0c11a8a11046e0594bb14a0b949e18ac529490396c22caa135c329065609ac69043eb996a31a41a08aee87bb48544818d0923fe0fac82243cf879e282c6d383dc941f18b45074ac1962a2f1c5cb8341158138a6abd926a9b4f0fbc8264a0f81720a0a285c7730a15071e0eb8a0e8113071c1a9834f1b4e071c04493931d4a545c724860704ca573402f8e810b6e0dbc15f8dfd1d5639d415c8599127239aa6d3cb331cdd071e68381c692e738a489741c7838e0224045810927ba0224ae6805f00b6071c03f808b0212041c2a294b3035225cc31e8962838f02240458109038e15b404495cd00b6017ca59909b26ed071e04580892b9a041c2a2805b00be040408480351b4e52dcaeb80cd038e154c0c189732ade) (ReplayFast.packedGroup 6 0x162ead09669133111c62c5920108e248624ccc329064e1a9ca3b450f8a1a143a11ac715064e253411a497580225e72465c75d0eca2352200c401162522fe108860b147121063ae87650ed2235235dc611117d0fae5489520879f33d429d83ce859f0fac16742f385e6281a30cc61923ed18d635d863490130cdc1a18c4c8f030194011c0230d191b4e5d18c6d1952272466784b9196d19fe12e93928047008c22143e987d259dc57145f392861cea2f7c11d078517a614f9699200d028e05188ca853f0a7c99545a18b4226644ff45a1867a3cda2a7c6e90b2a11f221fcbfb04c23152178d123200a0fbc89642e59bea2c82030c0610f010a7e4d3884080c3018414f82e50be617a4178843f2622167c33d86830f2a4994421835320aa393c1e9443f853e1a0c030879500ca0bc49e88d65087d0bc6341879500ca4f44065401988260ea400c80ed19ea496214fc809053d01c61788070853f0a7c4f3854f24ca4bac66b454f853e1684b5f80651ece153a2d0c29f2d51153e35295f4864725d4951429f853e018421c89e700ca04a42f483230a9e168421c850924e20f2c4f292eb078d16862d0902d0a4a14cc93880a91d6e5a6433f454f864601844f3879500ca210c958843fa6564012191c0610f2a01942a7429f940a279c09485ef053e01843ca8c050d1e49fc32a8b470da610fcb1f91231f6244c419196ad1e210a7e0309407053d281611f812893cf4c4403049d79dc626fa4e1ca37170e2e724d8cc89183e0b9c54649ad972a0b9c5bf49a198f229fc1738c169317262c518499d866231924ccc33f1411262e5cc82e717052446af38a28921b29fc19f8a6092172af419d8b88920b45148a18725227d21d623c912a901317cc09447e380224b923c9d00521ce09ec890478184ba04a239fd63b18e51be64e982f5133d1b0605882ef920a2b2c4ff82ef15d51afe5008af909a62bf235dd295070502b616d82d913d2077c30880ac8d670d0c19e8c08814b02940f445a18b421acc1f783f1238d1ace81a83ed20611a1ea5495a12e351726160812d12c910fe6008215087e0b6a190ca69064115ce1c185731be502362cd873f25fd018604685c904ba01822e4c5f300c10236a6992eb011a34d42e4950a811b24449fd94d3011a19ec03085e900ca39bc4f0823f2d0611b469a91212a160cfc0ea899f14f229fc19f8add1f96469459a90dc811b04a412e85f3011a4fea0eacced09a6339a046c12904ba17cc69a94d325d6084ca859683025208fc03285c922463ec489891210d4a14142cd833d011a07540a8907a826704cc536833914a919fe33f803f0d0d19feb368b6b0d0d17265ff8a4905d229f22d0d1b9236a0fcc81542f7942e2a6c53982f7192913ae34b846285e313ac17889c289d7267417989a4887b28144c540f181e20de2094c2e50b4204a21b3c7830d810596a99856882531bec0948b2502520184988843d06ce0f1cb71816525e6386c20f843b09d5153e95880ca85cb0184988812905ca01842d0854f0b9210ec20f93110b9e04a4275ca2917262eac2758ba08a9f153c03045c980c217f4988812927ba416c2e48fb08b430184032854fa62204a482d8fb105cb28d459241f9980e153c99f4129a62604a437d81f914221a0c030812903f216842cf89ab0d7e292c11b861105c916862cf85a10d063b3a2d0d3dd0b4107e609486fb0252018498881f90b932ccc3688aa48b83170405c80b51351170658080b113ad1686a3c80ca89f30f548ae44b38966324a200c4cb161d0f260d880ca825301849888e6702520bac9898e9b0b9229f415e932085d701942fe4205aeca0baa094c061262204a41e4820509f2018409483c91bd24c4420042059bd208149dd9311262616846458683280116860fc85a107950f269c980612622399c7b386a48253018498883c90252032c27cce6726265be402184f8825304a4030931111f2032c200c3cb262617021e4c9ab02520184988867f01964c4c97280132a7a5a5c3598a27142a1a0c31c83d308020f22359d12120f64c84ae890048cff4c4447c81f90196285498983cb2af614220fcd12122624b84140900482530184988812903f24c4c9c985a70d26399c27cd121225e41ec990900522463c242cb880883f313e4094c061262204a40fc9313057a3a6c73385c99e0a44cc88791232dae3ec20fcc06126224c4c2e4969703f1172698980612622129429280cb0796170628285a1aaf6142450a44b981aa4fe2094c9ab00c24c4409481f926265a5a0fccb151f6644848a286eb13cd04a62fe806105824c4c970890d02520f2c0fc8e2c896b0cf461e43a3896a1072176c5bf08390b2e032949a84b70194221406184b61bec03093fa84b7096c2cf806127f61afc3c782ec84b7018446693fb0d9e1be43c782cb04b64b842d185f90b7e5d8c7b48367a0b63ec2165c06127f6233436786f90f1e377c59485c102ca17242fc82cb0cfe56440b385a10d764d9ca3e869d267e112c7318b9f2c164c92191d3232251096e36792eb0df21e4c12d42ed954e2332175d2eb0746313c2e382de827b199409e42e587a629ba14fc065019504f6077829e80e326644d882f5135901860388065027a0184b5b82e51a6a21d2172d6b71f623a6c9a842379ee24c82030c13d29a60bac972801113564b842d19313027a)) (q (ReplayFast.packedGroup 6 0x3cc5b88c8a8a23052408182b9042a00fc12485110a87027c6b380cd0302192c90f87d88a2308fc1248307057254545cb82e300ca144421d8c3f0f7a3132288c2e3029200fc18583070572545411f8249172e2b6c28887bd15863504b7a8183174e26645c3451186160194183879b2da2150c28896f5170d2b6e3a08a9d2bae2b0c29a8ad49587575c82c841f1586030432387d6958713ec561870715b52e5e8518c7c96e32e8461b8b971a5a2dc2645d255181d32269d8836b07d130ee89d90cd1f6645148a0907d246630ea63fc0c114a71294721864714a530ee0158c3a98fb03cc6074bb191122ec2632c04724d9318e3948d7522ed1b768b7872722e10526683830701e608fc36e846d0492303c0a48ee705722b523d0c36f00a21e8262dc5990b2645d242dcf7910b63f2236ed51505c60194185830705721b743218ee7022601949a6968308763136b4b8c5a8dbb3da477396830412043cb758c4d079657d2351c4af0b8e1a8c36e45438a8614ea62dcba318da311c198835a98a3255c4de4c4f89ce55b475d4c4dab6a513c3b04c3fad320b9461ec711183f1e2c39d4b63ad322a822e1c5c307510d6e6658c6d183e0d6c6544a2598da1c1c66443dd944a2d8a1e7c53b079e0f7261bd0f522ea446c8a69173211612445aa4c338c0e18da23bd13d227e44d423b91389863161c5794b838796386c5c14c2f983234041748c7c985731b460682e919990d6e1ad8cb680d301a40124c258b4e1902326c64d27bd307e6548ba30c5a332a43fc94310fd08ee008823a949303ac5244c179e3639ea5b8cb711f7530566509211240a16649014c0f9f66433402791351f6634ac8a04be7a4d22f9a31bc5990c6e4a549454b259112450a56ad699269a0b92481c9031649242e08483d118fd202658a8bce89e313c44048aff06722b52278c90b175d086e607821a815313c4054499193223bca602c065180930262ce9290980b107c9778a2297f701945fd8112980716a4a734bd997b20cfc19e8b1e833b16540ce45a58b4a1904aff956d24da1844008949297ff2be4639817919b5279e321956d13cd2feeb14810e97cf1c542c741f38c9e07ca0cbc1970a452f7e3c281789763453c8bb911d128e42325d0d15121d6444c5aa914e972f432486b90d916aa431a5c3d13f22e245bc88c8b5521e52e0e8b98cbb22812dfe2848ef496e33e8c7d98fbd16aa3eba5b4cff107da3fb25b3cfc907da3f125b2c3ed07ae42da5b1cfe11fb60f7c7bf4b61819606bc6cd49f98b2e0dfa28cc6112835143e28c89f90a1e31f2518cd8f1461143e287851896b70cfca0144f3905e13ca51bca3708392d261b6836f23d11b260ef95a882ab086413286850cfa05543ac40f783f61b2407b4155845e39fa078c86701e205522f6c5ed16912b8e1218ae28d0f49c43434b5780ca19025aac27d1a211c76307871c8c2f1de4ba6429183b20a4214ac61705292d4e0328e968b7716ec628418d821606323ffcf6d0ffd2d461a88e068ed70d4c3b54b498f1e32f2325cf332c4509b61368eb684d70abc13546498c92192c4464b3f89761f5a59bc8af080d2cce4f286b38d660bba521ca4317cd066e89d900f0336458a595d13b201e09ec8774ad986622b62590c29d1ea207649a64b1b87d6184ca3648bfa0fe41e483190652106422c1b6859d117e367a55fc97703710fa61f48abe936b02cc4da4b158c265764a024b0f9492054c4394b07aaf2032ca1b82b6827b38a409e4b038efe05e2052c0a51e9a33d2469c78b0a4e234a580c76f09491aeea3480aa852b0a54ada40a58d76029467a4aed844e4baa571c6e912b923b6476913a955313fc55448418eaa210256ed375080d27a6824832c92d327a44b44471892a11c21c6c38d071214cc0dd4acf83de10c405992fa95172a2c3ef4acb83ca1db492c4661a4b2105c33083a895731aac09a8ab0956b2be457a84c914012ac6074879924b12abe0a7841c94db05b45364aa58f16250cb374aa1ad2e286a00ac01528a12a7e074841a881f017c2074a9b8b8e5112543c4851cf528d63c5971092931e2c9d440ef81de552224dc49b150e11aa077d367146903aeb9280eb01de0e9215ac949056a29a251aca352eca15eca074a918f9604fa545c1d30ad101fe64c807f2e8d2a2608194c8950f59942524a6d9c6601ea534c913052d28468699165048a3eda4e7ca11245610c421689ce94bf5d8ca694767829a1d9a52ac46322d9294e6438b6488e31a5c2384a4fa00e44d41ec9138949b1e448d74a4ba902487c2224a49a6ce55ec3a141499dce05245ae4a398dce1ada4ccc999199d28de076823c944748a4789842d197d28665118a18946b4d9cbb289492e3e0a5a513d14520fa450489a91110b2a371a50dcd53228a450489a96df2221285e7c68fb51f5e251c7de414f83b207440d941498292053c90449a792260a6a44cc899134e3c1c188833b113127ee63a8ceb06822bea213cceb19ce109c66140e981d227ea1cfc799073d28469178cb09417106c0748cf488431d5c21043758eaa0dd2503d64108890e7e1cf8dd29383210425d49bd835a069c0f4471d8e6a1a9c38e44ef8b7a1dba238d78f09de47b423849a9938226a419989bc940b4eec22549e792861cf2238c697269d11be2378470934f2bb463c49998a02331a465c7551195) (ReplayFast.packedGroup 6 0x21e643c838684ff44c4802827f2245049609290588747077c1d1496d936a2eca15ac0e9056a25b247bc96301722ad232dcb99190602e457345438ed20784a628b3e856b1d94ad7841c846b169c11a8efb1ea108d615a8047007208d403080430b4e0b041578c60846b169c15c829d04690ad62d382b50c26150c32d86408a87169c15a86132df226140c28543269a2fc2135c5a7272600fc4d388f723ba184c04f871104d6055c064426b845208ac135858e934f00fc2d389a71a86190c03280c8934f196cb0348f7807e169c25f95791df6269a0b8c1b102e1110612d88f70889096e12d8440943718e431d89688ab70d543c483730ab6250c1159754931f1a6c08e8f0c8a07140c385870d1306412a4c3c439259d241e04481289177022408948618112045a401c957022d19deb428676900319dc45d93d8818b019406247db8d9e233238ec065111118c617a8b9c8347068c90f45798b32200440187fd114e15e445e86310d47174435b45ed811604a2255c59f09565d1a2f2c5bf10c10ebe57f852919860ebc67045a58a4a116c2f285690eba55722c0c24d04b2018229fc9d301622bf2278c0eb0e850a7630984f12df2004c6828f5b0b4e0ae41aa8065053a263c32d85ed04a22c848f944f18b4e560c12482570c26019493c975503b2127c49b8e68895f0c2c22e84af09e2273c9fd8edd165513c6257830b08ba0afc15c8e7929361964348878917e218441e99206895f0c1c22e84af0c864f4c14f85a70572092480395ff16421692257c30708ba24dc9c18795125a1f7c15c8bf12bb24f4c2f4445d893e1a0c22e8ed0893f127c065818f053a578c0578263057e305a24fcd07053a0d3c0e981db057e0ae40d9849e88ef39d40ca8c16853b0a743418ed1053a1176341830b1b61110e33e89e085c33bd423b429d853a0b8417f939285c30a7415f80cb0b02509422e84430cfa1a14af195791ece4e4c15c803f1d5e0c2c5b580e9083a0b84b41445d8b0219f434295e32af2032c20f843908ba4ac49dd87db22da1b4a24fcad515410b8625082e10d460dca170c4a50e3a1282168ca611cae31ba14ecd0705a2127c15f829d284a0ae425796970a7e0a7c50d84f11fe6406480a90090e3e5c2a14ec2d1093e19f434282bf05720b84b7c80130022169c20f82e3095e5a5c27d8ec11fde286c512875d053a527c19489870bbd0b8615f849f05a20ae433e868505c60bfc18582490b4e107c257969709f63b047f78a1b144a110c25094810d4616940a7853705c23abc2ef45a585ca5a6458a8eae85a34c3c683849f08720afc2d2429d8eba0b4414e8f5103b20caa2d2c2b9083e5a5c50d85a518da2e8c369833d27762bca2d2c37b2a7a0b9224fc49f089512be0dd84a52dea30c224fc2bf088a127c9878906893f190c3c58b431ade4f5430887df0a62372c24f81d10b4a12bc20e49078c864eecab682bf0b4e0ae4ac18be716c51606065857faa62112a170c443083a2c3c170435d86ba18bc483430f9ed2043c07187608217042c75c810b031e0524061810301820c3c4a08e430e820ae4989806517610c3e0858149061e4c3c060810301864c4c96f857f0b02390c32394d28b034ddc3aa930f0182040c06182011a825bc4b15818314a611a459f410b82922e6c6118bd902163b9ca9282b900ca4c4c2c08b828217042c6118a27007e596485a4bd985722e6c33c8c23186e0bf4161814926263b9c61d934d07d22f6261dc679277a3b9c284934d267d30de01f93a498472e6c0a49309061d2e6e0a48a2726262e6a513d30f02920c3c98982c305725a5c61f8a2697b3428c513ca27226a00cc83e407980f24d14a864bd5841257ba0dcc2010372051c0a68c50958f2b1c5cf4149857e05225d3c78b0be5052612b814897430824072843b022d2e6e7fb9682972f019453d842d14f12e1e75881812a092dd627382b696e30cf463d4b0198e60cf457c4aeb98da2b6e19e8af2958f2eac2168ba893d355c45e789e893e708044f94ac597b232941a18aea93e727cc0d94ac395fa31dc66f893519d905a663a8afb19ba24d4675406780ce05a24cccc5f2695241e3168ca28927124c1c74543803e0ab468240bd817a0cba29acc231a3e18ac68d451196ea2e6c5dd8bd5158a308c72044b595fa2bd42658a00864b5d8c1e34149847e09240a485110b4e0bfc185830705723574192945f096a150caf185348a8701946a085370c8514d690f945f0fb211b40799699181d12d60a48511057209242d38d5d05fe0c2c183832528be08fc03284b51a82190c29a9682896b518490f945f0fb25a645cb43258b4e357490f94a1007e08fc75784b524da019427386430216040c63f90b5019a3d341928b00896b169c03286410c22183c27386431aba487c310803f2a2a12d4a37854303ae06a40be83750e7a11a43c58b3e8a870304032864320b235043238c4e896b107c0328b972d2e2b1c25a96da8a23052401f8249047e085415c851128be241c2a1925508da517c75880f316e230ea2a1c14905721444a2f89071d6254542a149078492038c90f956f0ebe39a22a1c5112b8e517c15c8307029200fc124823f064e150c0c78201120e2e5c717879b27a6117477a92dd06d51e6e0328a228a87517c1938c89172d144615c8215029200fc124823f0a224954081854308da))) (q (q (ReplayFast.packedGroup 6 0x16069dd829e88bf117c0b0457f8c8e4bd22a1c03f0b464e3c2c08216806b00d45b54301860214742898af886030c0467344ef8196401a25bd57509ca19147a7861101de4d9c51b449f8b3e58bc2fa84ef2ae10fde0328451093e0fdc2574435936e54fc02c805b1c850fde3ad83f6879f341c166839380ca114424f84e50b4e2fc415f82b9042610d4308875b0f2a12bcabc80cb1562063ca4d8e2e859b341c032845107260f3c29885370a560b34ae987890c7218ec25b845d0e6a19f414c829f200a401cb3089e518022c0457e8cdf17be31da25bc0650d221964a4d849d853e403a1e7c3cf07261e242288065095e127c1fbc76d0d210f3e25b863b00ca250c3ae83cf0cfa11441fb824b0b9a017c90d43f7872612dcb38863b0c720f3c33e87112ba6127403080b724ca0fda25bc7890e7912764b8849c879f18ec31c878908a21a4432b83ce8727019406585372bc612940328392887f37f423d8e9285db4a3c73f92ea85b356449e682da8137580c17685f4810f032c0d282bd010e1f6475882bf0362026c3a081512a2a4cec76f866918aa325c5e38331087d021e0b282bf034a06ac043815103620af42a1824d0df6545476f8e9b1999021e0438128813709ac0d581a502ca00f4338809b1c1a0b6204dc1b10cfe0dd401e8b6b034a4eac210939316ca051c0a881ab02ca25e4012809b096e15fc76f924a896f05443c480b70bc2552425b87668cff0afc33886fb007a2dac9c985a702a206ac0d281b102ca19fc12e89790c8655d49d1823d1a8e0ef233fc1a5007a06ac0b28e0c8ce30afc0a881b108a2190c9dd837516525a0a2a1c147035606940b2803d12de150c2a88a688cd3241463186dc887f43a489a9145227e122c21f42d9857e19fa0b1c16305b113e61f684f88bcf15ec10a82388adb04cc379454392f2583c54a898487630ec42898aa889ef2adc55d41e1a3121c948c241659d5607840b28a8683c302bc0b282631cf613dc13295171d5616747358e751c921a6c5aa8ea50c860afc38f8e6f0d7a0b14aa541658eb6074c0b28543007a0e2c0f08769092e59522a1c75b0ed2320227bc0650eda1d6c2b6868b0bce1d8c3ad81db0ed200f45b580cb07921cf45f884f702a2139454593570a85179e3b6875b0ada4e4c345456d97b226aa0bdc17b28e112360cc848d0ab700cc0a19315070d13c603289a1122218aca6b44b980ca530c51441b99d723b9c7b481b888874dd4a6744178d3a47940d94295882a0a5420b43f7a00a4484896912307de0fa21fac59d0d790ebe0b68c9c86433c840a441f9927a07e4693832128a50ce6693934085d338f4013862b0ef6193c19c870505d21b8c41042e98e0a1deca1388b111a219c4374872c843745b42508ccc83f33d34051418b8f060d1c17486c5105a24ba075ca551d6903461aa86390c7619f42ad88cb01d61a149b39481149213c4439822b031607e200bc36903d6169c322861108a201949ea801701a22e7c5d18bad15ee0f24b4b40d189ca4f542d386450c2255d47a78439083e114403284430da65a5c1e48693057e0af47578e9b0bbe293c6594017978215b40f583690d02169c0328439083e1b4c00b8c6f098a12e200bc6450c221394aba821b083e0ebc4e38ca7198602d419f93f90ef238ec068801717d50ebe9ea841f0c420ebc4e289d5067e19a44e693cf0196293a1d7c6d309f607ec06a85e7196a02d407d87bb0f9e21441fa83f7090e0ebc19e81a08bcf07ec19f93f90ef24f942f393cf053d12e64cf8a7f14e229bc25c8a608adb07ac340856d17451a06228806508ba499a2b6cba5098a28a2221c45d26210da63ca81eb0ac60da403284510c7618e452693bb019614c41c48527053e110c2c2856d110a5e3cb4b456d995233345798c6d17462c0c663444380ca0a7c33e894b200e5a641a884430d2e57dcb19888515b507ae2b681ea8cf727246548cb7084a1b4a2b6c79508a22a5a0f5c1eb0f2a49d40e781cd27a215b403280cb053e19ec31d86391dca149c4e0966915aa401a33dc7950cf5142e63c8c710a162b8233dc4e508a2169c21a41eb8f2a49d40f593d10ada01943108cd71dca14944e582e5158647e42658cab19a23364a568c6e8bcf32d465693ff18d116ee00c8a0b2b4911465ec81e4879f086c39e86448437183c77e41e59a0e0794341859f08a2191410d85bb0e1e1d7438587350b7e5de49c989ab25ca12940dd8013144e0f3c654445183ca1a0403287df2ec21bc42f6421b8d02167c228855d0d6a17ea0f2c68317b23a3434081d324ea07843b4867b00ca086c2f381e50fc612ec4738acb0c2209941a983551646156474c97571cf654ac4bd83e51b79239e2cf9547074d1f8e3f183a883cb3a340f2841b2935086e3418bd90d02074c93a826503c20d4c1aa8b3119325af410d88e697b3341c2c04bb1966e20da4a9c49112a52e6e1268ddc849f093c04444838906066409f425384a602225c1c04f2da52d961c9946096c7004c5a1c29d293d2cfe276957a920305b44804b2184ae4b8258ac2552c252c3e12a814895ff23542e1433b8e0a0cecac440f981f224ba550c0951c4650d4a0e43bd877a1f5a344c7890d1129563c385eb0be217ca046c3e30119289ea938a548b03095c2c0499583b205f44ca49b5a1762d9485783db2155269e84983d72121) (ReplayFast.packedGroup 6 0x5749c982bf211e0ae403c8ff50d36341c36f908f13123fe203cc34500f20254001830b02ba062c9c982bf211e341c2ca830b04921174079907d20fe5674832827b10c50d16001830b02ba062c9c985a7057e1844185824916ae1172124c8bb20b641f413d906480f30afc15c80031a0e423c36f90ab15a6424a002c05100f1000e15f8003000a4232006c3130019027e54e957517cd00364dd90c3167500162d38005001a084c92a8213049203f415f908f0572027c22e82351bfa12bca508b6b20fe41e47c6908521061a6c1e688be813f0afc6fe8b0e801b4e4c07e82bf001a18fc0328344801b001463283b908ba4e4c15f907f1f1a3fcc842809f01ea00321dcd39301fa0afc0c58345a0fa422c8328ff304f6386a002cd0704aa03f400182bf211e0ae458a9097214e43148598c150d361b9c95694cf25c622f400280310ffa0a947fe925d062241dc7a992de81fb057412b80fc862b12140f3415d857e000c846409f9fe60f94842400d80ca2712001c2bf211e1eec393800d013e000c24280c98b321af49bd8a1c80070afc0018ff2813f0afc683907e801b0afc84782b90d3641e2001c2bf211e1eec15c80030b52488c2db846d0b21000e59080c9007e0afc84787bb0e4e00342cc82b900061d6c4d382110d36057404f8f672a2e16dc0668065161e15f40c7869d062257cc1a28b2f12622f5c40f86250ba5057634d87270b320574855906922160c4c33887ed114a22f4351863282bb0f5c841400382ba13ec06482bf211e1eec393800d0b320ae418a87c10006277c3e788ab212220e46cf87bf1f1d000e6fc906720da000c8344315807e0ae42db95d7177a15f49a6869c80070db434d82110e4e16643028e230af24a6c45288a90b5a16bc41e88af0d7a1adc23c86e50baa17442b98003000a001c1dc93bf06960c5443784e88f9f1c9c2cc860713be2294338d2630ffa19c23e0d095217241d418987e88ce31a6c728415d81920afc3dd800d0c4e05722dbcf672a2e2c3c96f415d8c421d048478727136a2ef2064c2bf211e1eec31082b90f82545430e87cf0fb605742db80a1007e19c412a8321019119c6a2c952a8b6f0ae430e815d0f9e1f04a8a82bf211e1eec00685b722da2d522dbd515211e41a4837907107c611e45d9415d857e423c3e7869b04220ae430e87c12a2a0eb43dd87270b320b8c3f184fb0ce22d5435e90691bee22f41b687fd10b211a48388e1319f2396ca7984df0fde4b74962887108121804406906b111a16dc0ae4671857e423c24282bf0f761f0415c861d0f9e1f8ca8a8e7b0ce11f8ea8a908f0c421f6e3a096f50e4e2d54681907307da41a23e7c2bf057241e23e0c2b90c3a11b43dd82bf211e16462c890788c3b18745e2869c8f7f095404447bb857e41f2006c2bf20fa1eec15f908f05023fcc97092df001a422a3ddc2bf05021eec12a8dfd1fe605247b347bb857e41f413e90648f333f3c13e8fa88f1b28a451f8a7114fe28044058a568efb50843fb82828ecf09ec55e45cd8fb64fea2c8cb5520c900362d4907f0afa16442bd84850b4e42343b388c5107238e46b9837f1c6e3e346a983ed07c6420c84490852a561734843800d21011d9e2d3908d0dce16a483f84850ecd1da612580888ecf101c393907c873b0e742ba9298824b0494af84763823a1a6cae5475ba2b60f5c683914c8ea314dc29796688de71bcc8ad472d831e032a384c11d0d361f02379c3d7229910d608f95552a21049e0848434824b049c09295648de32a4443646e382ca478236ec4510df505ee384817a8dab165c79546ad8daa1ab224ec1cf093915460b2855087471d941d14185830a323a34fc63f1ddd1a3e1b88b488c7f01947ad459386fa0daa00cc5bf003115ce2c985728c6b310c3fd46098b3618d22ebc201234d168608187fe80ff114403f438da5020e32259c595147112760ef84b2851f1684147447f80ca3d6c18ed269153a18fa17fc2ff089d0bf636888648567071469842878d221144347423b8cb2096a111c34b0ee61b143a8403b821a00ec55f953312fd087eb8a92a283cb0b8c181926483172d8cb7c4121a902096a07ec1e51da1015e090823b18d232c44e281fb0f0608fc3108caf139e112c894805717d2034c32794bf11ca4e7c45c87bf1a0e03f48a4817308fe2cd202bc23b18d244a465781fb0f0608fc3108287031652048698ca71c8e23a418e80af1172015c11194490f7e341c26487e725921ebc973807a831708ec634822718160b9c5374121847631a465887830c4227140fd82e306c220a445a973f194e208c96a8827101a20ac1a3895114de117417f830b181632cc0ac92bb29ca0864493948117d2034c327930d043e072cb44818b062e04842eb86090d3e201a11dc2b30c861e34aed86e301164c3c37182b30dba190c17e823b1da22d344e7844b14210bf63c69311262e273c225829f2ea23e0a11dc2b30c861e34ab6834f0b4e5be44a182fd04750ace98786f10dc60acca1280cb09391bc63cb86e308ba0d92159c6e3083e0aca371c0651bc90acea4d845105651b76321878d28251b4e3cc88fc86730ce4b4c46b594f2267c2198a7a8d271a4c3be877f18e51a4e672878518ed1a0690d825c8cff52042e594a48ce311b48b68469aa5613b42c4839b08d2345c09746698b462e6a2e6c4091d99)) (q (ReplayFast.packedGroup 6 0x280438896808003000c01582b9223e011c2cc800b0b46095c2488385106e21a4000808d017616fc0b6805509b502ee248802b0b320e14418879f22fe4aa4a8090db0aea5abc36f8a46811b000c15c911f092200ac0238599070a20c40008835114e20dc457879f0016095c39380bf0aea0234a80809f25c2407a04fc3f1013d023600182b9223e011c393937d0dbe002c037c5a304ae4d0a000c2b9223e000c023800b0b46095c00085bf011a1c9c9be80558dbe17ea000c2b9000600ac88f80470b3224040b696d909220e1441d87cb00022f4c08d9111094e0ae488f80030922011c2cc838510621e7c1be800d057e1c9c0cc819526fa02fc26385750d2a01548109023203e11ac9a483990a4a3a1429583f91a32096c82940559642002a023c00d0572002c2d180472ab24642023c2b9223e167400187bf001a0ae47e4800b04ae2404970818a80170ae488f87bf001a000c02a841f00de023405d91a31f9216540158047232212445068831107620dc93187cb0f6222bc43486e702da24045e9959326fa000403b84dd03160cec1a1800b0aee03cc7b38269220102ee68382b9223e0234393806f00aa1efc0068003057e02ec7e38ebf231e00ac24883150dbe042c14e902507e20a0403c429da31e3afc88f87270b3200fc7b390ff04fa30cc37980a1018e063c14e881d23350c569be918e853b06bc05084ed2a5611a41cd858914a5050e248872702863de442d807883c309f414090fd1ece407205dc2b922260ae488f80030642023615c911080df0ae488f87bf001a000c3a0806f23123efc0f091851a0e45f41f6829c80df0ae488f800d00de1ca439391a080df0ae4001800d0f7e447c03780bb1a0e0c54b85808d23190c565b38fc0817700343a082b9223e1efc00180bb23423f14393829d82da2a3205dc2b9223e00343a087bf00061ca4546816d1f5d01be8cf91a31f8e16640cc89011a0e463a02ac2b9223e1efc006800300de1d0405d8055053a545418e8727062a467c8cb819907ce156458494af1a310c5615c806f22320ae488f8003001a1efc03780bb063a1c9c18a808d1f850c763a0911f230e46040f091850cda0f9c3738d1d2b16347a18ac00d0e8219b41f3868d1a390a7688f918d22fa462c39483e7196901562cc8055233e0a748c34055892200cc2cc8385106e22bc18a918103c2015218ac491006616641c28837115e1c9c14e805523290a761f6829c8177468c8c48fc923420236394848f0dce05b42039375090501be15c911f0f7e00340018315011a46448d18fc9008f011c2d484930b2a00ac037919c811b0ae488f8599062a1efc001808d22fa461c7df80470b52124c373802b075e02ea046c2b90f7e0c540468d071f81023615c911f0e4e000c3df8315063a003421a808d008e0d12046d11f231e19b4373808d28563b4c344866b19d10d1615c85a90926445a18ed18b23023f0c02385a9092610d48c943158572447c3df800d00060c5418e9181232e0c86393970a863b447c4a98837115e124418e86df06421c9c3579593230d0c861f18ca9196a14c4903431d87c6447c9be8cb30e4e562cb539186862b254c41b8869115e20ec3d887cb092200cc8d18fc923321b9c0b6959309ba00042ba8a1308661f4a183c03f25ba02845d080c680ab19b402a429d8e4e4df424893cb106e21ec0cc8d3b09a6148a124c48902da00ac3b142399c063af209dc2810c0a025497e943513d902360b68a7e80ab015404640bba306555c7e9406f8dce0eba007c7cb0f6e04ec007806f0175062e8c48195204d027e140809e82bb2a144c7802b1f69047e08f845882873de41408fc881fb16642ce91d8813f1c9c2cc898080f303242bb863680530654017811d0d360c4c97c81428027451488885ef2269003658a8d07002600342d3800305720afc03c830700520c8404f80fd031e285a07ec0cb07ed027e18e8fb51f7a3ecc7d78947031e5a6203cd393001a000c03c8f77032a3eca03cc00d05720afc50b40739fb23f3c4a38fbe8027117431f800d00060afc00993932c263ae47bb8fa31f6606543b3401388ba319431f8065001a169c00182b904ae0954587864104ca36bc73d8da91b2a36146c686010b660db42ce8938801b003403c845d00264eec6b0864280270afc04f807908ba341c15c8013139e39e2009c00d057e027c2d380732df2004c07e814f00f2117468382b91eae526c73c40fd8c2233d45f78644813f341c00682bf27260c2c04f97070726190a04fc4a50a6e0f3c3214079801a063c68382b9057e01e49c98c17161d01e6006806d057e3ae2006c07900e601e4683806d0b4e0afc0c5809f2bfe190cab68ed12df2004400680f31dce4ef4662823921462244607409f80ca00360c580790b4e0ae404f829f200e40040069002817f30246b940739a0e01b400182b9057e095c03984af08ee36f2053c1951ce902762cb944c80f34e4c014803f019603340328b0f013a190c6628e7480e74274587402984ae169c15c863f16860a7422e80a71012501449b832a80070ae415f908f01fa000c185808902ba169c9c9818b00f242947fd90951f3241d4014834504f642e4039860b217e19c43d98831017e430471c9789216101e6001830b02ba4e4c04486df057e423c15c80791f1e3dcc34d8d07062a3e4a03cc0030616) (q (ReplayFast.packedGroup 6 0x43ac87b9065066e166c098406b8946000485a852d0a6e4b741b5806b15ad01ce0008b0f04b9015611d844a803f09cc4f582708003341c1328e7b003e0004737807304c636f473581651bfa015475540739d5639ec01880011cde007c2cb8265044a2b8c73588a12a460af441c843f070900060008e7a803f39d400f826504320d443b68073266a3a7403b826304ca0d441a98e491b7a39ac0b283131bfa000c4ac8e6f1b0e0b140b58a4480ef39ec1ec83e51d0e3bb4746407386a20d5403980af2a0a098c22a826506a20d4c0018e49012239aa039c01f1b8239ea00fc0731cf609941a881d303b60d4c1aa8e751c9209e474394052a2e09cc1388ea51b7a162400f8281056e39ac04982c51cde0afc03b409385020d441a9834f16f22dec1998335154101ce03980931d3a39d46fe80031cde25646c3816b2a320d640538a2b04ca0a2473a835104f61d1c52c40a786a20d5451083311475024e15e816504ca0d441a98e751b7a39ac001827b01230c4c73782c516f101ce12f862100e605941e582bd1cea3aac3e78e6a80ef06cc55e80a71bf901ce0018dfd1cea39bc0398e6b2a46098c7498e4d1d5501ce73a826506a20d4c18982c517f9015624887a4808f00ac5364013880213142688b16801f157437e400d82d65782005d01701ea459a001c001008e0034683914e8003003c00980030002002c01584910b3a3992023c0030002002c0098599001e1c9c12440299062254a009c0131a0e4542009c00f0006002c0158001023a003415f837d00264ab40b68a511bc205042b8856f182a1f0c3cf87fd054a0c4c8868b21058e33dc938953507f254dc90540138b36002c0018001023a05b42438a50801f000c005816d001a003c8f38d0723b6166c0018001023a0afc8518a50801f000c000800b1a0e003407e8d7f00560afc03991d704ae168c00785bf02da03242fd400f801e0eb400980030002002c0148d07001a03f402a8d7f0056047410882bf239e0dbc02890a3131e2e440b68725012656648ea817b22122cfc05d400f8006000400580291a0e35fc009802b023a084415f91d106e2025400791cf00a2428c5c8400f9a0e000c000800b0052003407e80551afe474408e80130056084445b8371012a003c42794d50d3618143f08651118e01cc77482bf0722428c35e94cf27162e4439086e10446013c2dc4013800600040058d071afe011c01480130166341c0018001001635fc015811d04ae05b403b8bd28027341c00182b90122004a03bd2af0f8a0b0c3d5807d00ee0874024975321bd02ee08f91d280df09144ae40559a0e002c006800305720afc0b6889a8053002c000800d000600a402a95572a26478a02ac00d0052476400580011afe000a014c00b000605b402a8d0704ae00a40c785990002000c005802b023a0afc06380c900de1ff473082c31a0e00ac08e8211017e0bac05d40c9823a1b7c85184430281031e3e190a3028102fe9bc9038817700fc063923f011e0284ba9868f0b1a1e72048c00b02da000a039c00b0002555c00140559a0e0004001800b1afe000c000800b008f555c8eb40298052341c89a40298b32000c480800b8006000408e87bf001a0ae41718d070052002c7ec8d971b2603f47e78491008e097c02a8f7d0c3a52d47e8818f07ae156a02ac49100660db434d811d07e2032450e83c30ab61c8c3908831106e07b40c887fd115e398475e94cf02b2502436288171036205440681cb112e0b2404886030441011e3df8d0700163f3c0148fd9000600cc000869b11be12441b6800d01fa364c6cb811d04220b8c7d38607008e4a2c1e1855b106220dc41a81ed24c61ff444688af114e398475e86bd299e056418c83170e4601540cf88dd0f8e099c06c8649121d015636387d10f9a203444985b50591011e014800b0f7e341c7e7800305720fc41eb8f7d1fa200fc9d8818f00e5002e014800300021efc15f800b1f7a341c34d85990e4e01540198491150a2d5402383f5031e3dd4462803f107252249d88faa80ab1c9c34d811d1f521e645aa83130e1211b42478f952b1e08e47ed8fdf09da3dfc0c783070a75002e0148d070006000408e87bf001a0afc00580bb0e4e02fc5428054817f063ca5a8f8681773f8c7f68b690b361232005c0291a0e000c000811d0f7e02ec7f1859b00163e2c0ca83f1090e156a005c0290572002c7b394b500ca57cc44440bb80520004001869b0b321c9c05d88bd09121af205dc0291a0e00043df800d00061ff442c8ebd0622002c05f8f7f1c9a02ec7ee40bf8e4e1a6c24883f501922a144608337114e388c7c0957b167e137c3a68f848053341c00087bf001a000c7f88fd71fc200a47d680bf150a222c39487c325063fac3fe8859106e3af4945831100160f74abd8b3f09be1d347f34029801a1efc7f880031a0e3f8424880010d363f5c18980291d7a3e2440287fd007e1f2445e888b07ea063c1a1870927623f9205fc18f032a52d47c440bb967e0f7409d8fda811b00cc24880be80ab1c9c2cc80010f7e000c7ef848f02b9011e0178195131d002e7a985b680031efc15c8001001a3efc023800b04ae447c0018d071f824b840a140018002011c00582570572447c00680031a0e45f439380550bfa01940f08b2111fe2e7a02ad17d223e0c24244816d14e6298453f97171cda) (ReplayFast.packedGroup 6 0x20c471c4291887632da13bc5490a8e4eeca378d4484db578c48b89251d5a09b424584790922248448a96b5125109b6113891d18ae213443d88af1d5a090c321871f02f609b449084070dbe0b2c9c982c912461ba448f426d8a92151c1ea851e82f7090c32180cb277605eca37803f16d5090e1138065124e392c0658e5d04864eec21c89b72aea55a46c483a71d123a0c62b9261029d090e2a4854719b6249c113806501963ab473b86831d3e1a142a393652b422f2422e8e712ed21ba467242278c7e3d9a0e1c71b279d068ea97926118ad05ee3a78549038607243a485471a1a2f344f888fb1ac5053e2a6854b2ee503a61eb83b280231a0c008875d0dea5a0a008c6390c76019432c8299048605ec39e93650022073c05283a2802305ec0d18243051213ec4b8829926ee4f5420f8011081a0a448b69265144900460bd89710532090c074801100860b1c55740e9829e48e40a380e8829f053c0638a9b0839068e962803f07460a720aac1550d0105d611f8156811f023c089415781120b8c0944121847e4e4c8b341078f2a1a2a073cca718d232d44e28b9f01aa1de419f93e4811f190c020c041022d00ee5f6817506ae039c090803b04ee041c17188e1011d041e08394810f360b2489441078496044a01dc17517da041c01d80e70242055c113822b28be05240d1826d28f9068e03281a32d9644a20d1c31914e5055e07194b5052d041e0ba8bed0242039c071823f0102020c083824b2902487c59c956f20761e6c4b58311127e434c8b4911522a6046c9df87e52891048607392f30496068a073c03b02ae0d5c032841f024210ec18e832111c22a64073862d066607dc17388ef18410cce501864d151d0c8654082e711c2306218ec12102ae10ec1ab806506b5048618e8149049e048218ed6830df65acc90f8227045210aa073cb8105ce28b2047c6fb185500ee073815701c600ec1148320807708040c780e301e60a5cab7960f27e618fc99f90071cc64c2c01d808f13220e0489a40e781c6060418e822901ce009218ed21f0cbe198c19a415786ae0c7490f81570cc6197c5608333066b06040f1433386ae2b0410080e3052e18fc90f865f2ade583c99f84171cc600dca998b7e863b038c10c822704520c74190c27b0182092c731427b840235e4012827b12c20522012c2011af2265c063812d00490c761ab8ac1063a1c44190833d097e18fc7368c1f17850c861ab8ac1063a1c440328b1114062b343c181f705ce0d8425f88270c7e203473694e516250c761ab96db067a2b6218cc2e718190c5e315833f2dc10c560328959029217f20bacc6d02ea2fb2187c9e50d82266a186c30b2a05049e30a87a70a1100060008126801f0004007430980020c320fcc00103f10c1e000954485d700046ec41b9800206e2165c001093d05c600081708147000405142c980022c3a163c00115fd052600081488587000425542b98002170a152c001061d0a760008b6081e3000407840a58002029214ac00108e10a4600089bc85130004275427d8002390a13dc0010b9109e6000849c84e30004856426980022b92133c001190d04b6000812c84cb00042eb4263800217da12bc0011925092600085e0848b00044f041ff800207fa121c00111a90636000818c8477000485a423980024162111c00112f108860008ec0843b00045a940db8002036a029c00100a5085e00087de842300043b741e980021d820f2c0010eb107860008e5e83b7000437f41d980021aa20e9c0010d2d072e0008622836700042ae41ab80021552097c001025d067e00085448333000427e4191800225120c5c00106f105ee000837282cb00040f4415f80023d820aed49108b65bfa0a5c001034a35e40d58052828b2eb457e8c4b19d2274c6858bf4828714fc5d640b1975602c457d41418596288a09dc6e3011104960008124823b04745de41358b4e191208fd38d08a24a9a08ec5171c01042e367949081fb301c33f80aa81b308fc04480d880f30fc4393807881b303f406c82470482435207ecf9f1f72090c06cc0032dc5032614092fc818f000c16040bfa94a02ac14a40bb849a4d6a002c4e1000a130c6f840a78f0e412c52a88451305024e5008a6f017228a203bc95b24f901ae2e0896d157901060318091000600fc4ab80e102020394071810301be074403280f300ee0d8c035913b1f664484919804127c1024612692e08083450491980032242091c01f85e705522554947861f0db20eac02091371e0244d2035c06b007e000c4ab82c1028e052cb0c406b80c600fc07180e103a2000c1b1895700ee01cc2f38217049a040406f8d77026a0aa4048806b04fa316c36f8fa321f243c423e906481233eec8b9917722d6153c846407380e644c203bc1d91d620aa4148407384fa439a035c06501fe18b460040638006040403182150251018e001803f12ae057c035810101ca038c032821700e6018c2fa8a1f00ee0b0452a8147028a1e348a184f1224101de07181d90fb1018e68380e30b06138c080803f042e01cc2f58063000601ac072810323ee160c0ef83fb03ca4c4452f40638202039408181d100c501ae08080e50206074403580638b8a018c0398ab280d7341c07180df03be0744070803f1aae09c4001836312ae04d46bb811b01ca040c8b6806b17da09c4623826121d2))))) (q (q (q (ReplayFast.packedGroup 6 0x21dc3cf883d01d2376c06b8db70622375c04a89ef1bd501e60008ead012e01e40cb814f091607220a7c14f124d0726013807f1d5a37b46bd83ed12b202546f54197924e009c6f381091b49025e04b8001032e382c0e4807f1e2e3ab40008f0f0e4a16640e988c510d607840018eca83c3152c2a386eb02e613620e9c6bd080e1a6c37582ba839300040cb81a39e5a3ab20cbc197052902a62ce80a8832f3ab4242802d1d5a152c2a38e39032e09b441b817310d221ec26a86df033a3b8418a8f62833b0fb4bc0414f82123622095cead0b3a009c03f8ded1bce02a61f688792f01025e09b8001124e15342a396f5094a0a446644079924e009c6e881091b31000673e800100f23ab404b819d015200f40d896b52762368479c802d1d6502a60ce8ead025602a46d080c91c2904ae01680331af902a60328ead090a152c2a3826d1d6635cc41b886909aa1bac05480c904863874702952b0292098a04bc00100f2067404b8da10d6202a60958d7c80a710242f280a904b6158c029412b9d5a1214019826d1b56249c2a5854712a63acc41888371b461e7c43484ed2a56135496e857d0dbe1bac2048d911b3a0c441288d80812f249c756802d1c7203244188eb30f3e053c09581a31c2a025c70e41a38d624e5a0cecead090a01fc6c4802d0192027c759978c832f12142a585472b7e38e2095cf1d0d623842000c927000201e60138ead1ba201e46d98033092209b46f581a3019312442a585472f2238e204fc0e9108e522203cc02700f2378c0138dcd1d5a11e42298859117a009c03f8ded0b324a4a03cc027092a027c03c8dda813f009c6e68495124e15242a384ed167e3dbcbc5840b1b76162c6e181d30626158462c40799d5a009c03f8ded1b9a1c9c2a4854707ae066467d8d0311f233f2013c0271d5a01fc48c809f122a01e449087250666249406482c712510326247872507e6151c0cb887b115221f446292990aee032447a4079804e3ab403f89190b32152c2a3812b124a00c41f88485070e20dc43484d511ea1bac1408079123e0afc494412b813e5ba448a409f813e341c492409f80620cd2013cead052a078401883f12efe3a5409581e11d5a0a542cc83f10642009c04f819d1c2a1254654419d8a925e4a04fc0310b320fc41c3883710f609dc4348e210a96151c15f83191dc1009e756829502560784018859907e20e1c41b887b04ee21a41648ead052a04ac0f0809f0b320fc41908e89004e1d3c2a481c90a8e13b40ce8cfb1a1a14cc21c843b160a343c4ec947b1769027e018859907e20e1c41b887b04ee21a42a48547013e0b242768cfb1a2614c468642c98a96151c04a8f6312b2135c6d2409f806216641f88387064220d44538837115e027c77842c7892e54b20f0cd071cf904ae756846d059204ac24283a12a5a3c3a095c46d052a01fc75682c7090a0cdca99812b06763c0c276978b08ca102c35381e10ac25a0c73685388677153430283df29aa20f445280c91dd10cde23684850912545470542c78bba1214163433587e25dfa188c54d0a9626e2164c4811d590a5603f8ea684f3125c762427787e65e02121c54b0a8e38941df84d6833b15342a4854b19e233cc22d8cee83331214756417b890a09b203fc1991a0e05ec75683450b4e01fc73e859d090a0c846f383d5012a37ac341819d1c72068e4ac8d7a833b15242a38831106e20f443d8c570486147a04ac54b0a8e1b9c26a95bd13f101fe756817b1a0e06641a285a7012a0b2419d819d066e088414a83111ba2382c13b846d08e63c2c0e9898d04f21b5c03f8f4f1e2a068c72a42778a9a152c2a382771caa315c426884910d220fc26a952f072a1b7c78a85ab114509de31f8613053e191429b827686230a542d3859d066a12141a78c571b76184cac1864506d20c421a7c54d0a96212441e883f10621ed41cb434592360cd449242959dfe0cd46eb419d9a0e39f419d85a7066e3ab40bd8d07012a06641a282950442171c19a8de3191a114c0ce885d0e3e212c2728c571e9e36ea1a2ce0b066a36ca19dc6850e6e190a19bc67d2bfd0676756848502f61a64229885f10b220dc45e8e39033a35ec4ac8dea866b1674242832083330b2448b8ead02f6376c6838f03012a385419a8f3b0062169c242826d1e7e3acc34188d905963ce427395ff0e6a1cdc0cc8aa713190cd619987291de1025668382c902f63ab404a8dbf005e0cd4781849104db152c2a3826c866b3ab40bd82c91a0e36fc04a8595066a39f204ac3370a96151c24480951bb637ac2cf86831c1e560caff860f161a36ec0cc86df18ae3724426816f10d21362121cdbb0e3e2f3a04ac489012a3cfc341859f1c1e57fc3078b0d03321b7c76a82431de1025604a859d0641025604a8f150d0615342a488d91c1e1c7c3008b0d07761b7c59b884c866f246c48b89250b3a0cd6248832085930b2449343338a92151c1fe83ef09165bf2164c6111c1e3ab42d386411d3e1a1437391af05910c861ec83b5108e38d218ec59d1ae64b8c419857511390c6637584d4862315242a5854719b63324669884129950b262a68547198210e467242c788e63c2a14ecd73253e54ba136c6b91ae5090e2a58547032a05bc37884d8844f1e44553417b82f6090c3088c2482f7578c73e8e8902f609b40848ead044e36247258c57107a) (ReplayFast.packedGroup 6 0x2d2a0cecbd9059a087a0cccbd90d19065e8d9931e832318ac5ad417b8bfa45ca0bad14f1a72451a0a7c9590251052e31f93bc825745941238fb6824f019409385a32c05049e3ab80032d61047e3ae86cf057103ae03285ec81bf2f6403280df0d0103a620d81df0979035e00280ca81a309f49d840c98e2613d423081608153142442140a7a58a23f2046c31317190006000930480af00042ff403d800250ea01ac0010fb900960008896802300044494005807a00440d8853701524eec012808d000a0f2c15e81272be6082c7369690800b0094008803d035a06c429b852f000600d49dd80c909ce5a0c03b80a704221b3c052800527764cf41e98056819300f429b8003006a4eec5ed9682811b00f49dd8537041900960089533007900460088035042a51d40029391002200f429b9515018e1d448b68035042613ec9dd80250f0e1cdc046803d0f0e000c064408d811a112c1b58b6b168d023667f8c2f23f500960018035011a03ac0028035007a004404680c70356029c50280a9272214dca8a875122da084c9dd86211c3e009430883d319fe2fe2046c08d000600f4064c5370a5e4eec1de408d800a4e44008803d0a6e000ca8a80c70ea245b401a82132776023470f80250c224cf44e783d3185e44a2046c00501524e4401e853700065454063875122da063ca87873b03ca082cabc8c2b04fd004601e8537006a4eec3c48099011a0044143408d806a000c10a803d0a6e5454063875117b64e4438f865522da1a541558c2b224644cc046907a807b1d0401e80c90152035c0028421037600fc06380250f1255e40f240c9807a1d0406880c881af50dca5081ba81a3578c0dd40c98e8200f401a80052776084c0dd96f116d6286c225863d00ad00f63a0842101a203240018035000a035c01e80e90b3e16fc43f803681d300f4074892b184900f620d8415007a48da074c043028e35e403480df80be097206bc00501922812068c15101924dcc00293912776111c916916922c645242458003225200d4068878718560bfca6940d18b4e279a064c03527761e240648421050e1a2c16680118022096a064c451064502a605480350e82108410a826b046a48dc115829b12861cf43c495828153001406480a90069032601a80df01925a2ca1540c9819249ac00293bb006a037c91685370e3e063ca8a80d1042a035c75495830535037e3c4811e81af414c8ab913b2292459c80782811541034601f957904d63d9c489942b0535032629787a726ce115a054d3bb267a096c068809992fa1ea2031c66d005a15ca01bc4511b6100d60018906804b1a7c2738b06800b01941008005006e030c0608103004a00d45198741018e0dd4273830910ca4e4a01ac003006e03040618005034a0804012962b0a7a088c0a58151021201949dd81291aaa1d041ba84e7006a2ca4a379652804b00dc06080c3000a040c13e89410a6e06c40d4806527760094063806300364db431f81dd16e9018e0028037036214dc06080c3020609f44a0864703524eec01280c700364db473687d6806f06e403180370a6e069c002806527762564044808103fe096c6bc80990f4e0f0461283cb0419027e1858eb481330e8c1869682806f00dc91b8e62806f08040448081006d018e10093bb17f60224041808112fd00160028db916ba0804002811501be038c45d8113010636e40cf8bd1013e4eec6bb95f300c614dc0f48b2b0419018e1008005246e0452002c0c901c6030c4ab80052a0a0ab4af940058192030c04f80a912ae046c08080e101c64e449dd9437000a495cac6806328de019407990ef22a645247db820f005a455c78f809906d61e8411f8ed080c7030403293c5078a18649608b0d0a5e5cc2002c0c901c202a40328005074e172c2bd85832ada03640319281278a035c1b58b2681af0404001825c800b0324080809f000a4fd4af19716800b45948a991491f6e00140ba800322510016016859700a203cc00240c98402218408b80810182030c0c889610dc64eec6a08537087902a610080a8813f08049dd8097013e02a60728861022e020407280c101860804371896103223504330852f258a24242c19528813f4eec3cd4097822a03943cd409587622ab203fc611026901e674d8bba806b18445ab8b6a805316943aa875302b9009e2cb83848003009c6df86271d5a00040148f2d033200a60148079000200d4016812b010e01fa01ec03d16d501fe0008035005200b475680c900fe3ab471080a91c4d00d603c8001004e01fc75685490a8e374478b8f0f0e4a00d443b8094806b009c6e88ead00fe3c5c0008f0f0e4a01e42a48547006a02563968520806b009c6e8807910fa23140438ead0f3e249c03f8f1700023c3c04b8f030e4a00a42a685490a8e382c01a8eff081212946928d2311f234a201ac54d0a9601441ce402980f20004013807f1d5a00a46e88f171e1e366404a8097006a3c0a04bc3db2ef502560148001034500a67568485012a01e400080971b4a00a40438e20805301fc0008f65124e3ab4019809f1e7602845dc8f27053a3d8c1298e3f06221e7c014409780fe3ab404b8033015236b406b89591ed5035e756803302f5025e03c809500fe025c0438e26812f3ab42ce83ed033a21ec41b837e812b3ab403c8001124e009c03f8ded1bce35ec1f6848b2f02)) (q (ReplayFast.packedGroup 6 0x62603281c88297015451a412b81662212090c449245a001a087cbd90115027e7a0879a80fb4b54409819e809f169cbcb40478316154449f810e805f030413d402b94aa027a006c1d12ecd001e8b48d072292001c842802f1f6e00ac001912902de1bac244859d1c7234ec9be800d107600243d8807b22761c9c0ca8121201d00be017876921a500be0039085008e00cc01791490c4e403a023c0471f6e0864027895901b1013e0039085000644a40b786eb2276078c8b180471f6e1224027813f076e06548b0900f2dd245240a59165089a50548b3404f800e421400191290dd6011c7db87c525061e8c41b895312ba4524a8e9164808f001c8428003225205bc3758489009e090489d807d1022231417d84070682011a03ec007210a00ac001912902de1ebc03d400783663edc0f39165031216a415f9129025605cc8b4800722ce010c15e913b222a1c9c34d84b3118a1ebc03e80f3010e066a0f3c1890b520afc021938f03370e3c8b4800722ce44ec39381b31f6e44a40b9818909321d04b38819b14110626003916722d216640d98fb72292497c71c8837115e0afc89486eb299e06220d9d16912b206cc8b2400783ce25640f382bf22523edc228866921a645a40c4824102e61bac16282f9101e20443fe87af000e223a0f3c0030df60af48b491650dce169c0f380870c7e11fc4768c4a83cf45a415e91150d364594373900f041a452492f81e6841b000c37d82bd222a45a48b286e70b2a169ca8a95dd04f211b4b38819b22c22f8425384b4836702243b4825521a644a41128189857a44520a5d149000644a48b486e90639048e2d185bf0359047e01a87f9051903fe23696f526ae11ba013cf5d28c6009a052c0a512b21cdc052803717b22a9c27380ff131a1b7c6838055000a032c14f901920123ddc442855f202103fe0528bd92c3a0064002806b00aa188412c8fd5046a08dc9f08a6f133e29845008367147d029600c961d00d6024e37d926480d7024cb0e8019000a015439b80a50c26085c308884501960b2c683806b1dd60054109824b056a11141e98842814b387c049c0050e6e1cd431d8639059a0a6432a89670d5a084c0d540778b3e06b2035c25d05aa49a42f440558e6a019439b805500322d7c55396b30bb600140358531119a268c55a8963067a4f844678a6280d71cd4032873700aa1bec00c8b5f154e5acc2ed89590b9e0014310891127c210f4a2b841f0ce622cc3f8806b2d320a147d98173012501ae39b80552d661cd431f8065000a1bec0d996c5058650640c2818900d652cc4b2406b92b23b9a02ac01916be1cdc03585830afa183402a853119ae0bb4932405580d61cdc10b860d003200145af927b00a901ae2d38b5680ab052c01dc06501fe300200cc03b00321bec0028055053e032c7a5902913a633a46598bad15fa10c419e902f28b631da02ac00500321bec01d8b5f00aa14c4295869327f6481ca8586bf17fe0cf40bc88cf19b901565af80190df600ecab684e70e6e4f546138cd711a652f42d395ff05da01540918b1b26ae031a02ac35b0a624eec9888aeb174500ee032800501960a7c80240198e6e1cd40d9859f09f606b42288019083e00ec225805516be084436792c1014a10f44d188870a6e1c1c08f88f7160252cc814401980321cdc39a81b30b3e06b4553803b0879006639b87350366167c0d685cf09f61884298852b0a6e01ac24a96b3154e114400c85bb082a05048e091bd0952334c57a8cd50cde32e2035c52b1a0e1cdc39a81b30b3e06b455384a12b5a031a02ac12700a900ee37d853127aa4eec46982270076114406584e708c6048c035900480771cd403284e700ee14c49ea878704221b3c46985db05122d7c3108ed10246515c01d8c0d14e6332c636841f1921029603284e700ee1e1c39a85db16be24442738077014a173410840a5a266084436787870e6a176c104853111a602949ea8289224e10648918875177d082e5cb8a6e819b03347a6823a820324fc080812c8037006c215414fa4e609340a741ff929a0a6a0f9d139226a0f5c8a140298a4a00a20f4c5830afa06b20f2d3b5148219dc55541e38912120c3948adc83c331ac21289be83bb080452e41a38f2a261a07fc1a313ca0bbc07f81f307fd074e33b81a28393001432141c7958a2cb20d7c30f110906b62fd8bd90be906ae9f48467018d06a6102895e81af035c32141a5aa0a0a920abc15500ca0a7c27741558c862c9207ac5a7096d02862c481d703be191c184826f06590256975822f05d9007604a82e3003a06a49094095834a5c340e481a905c6007400280950ada06ac620409583a6055c0d282e30352072410a81ad00ca0b0483e82a90556195407a80950f2a041c3488e5d02a90256a6982150426001417186db25d6059c8dd965d045e07640bf80a11f6606bc0b58d47012a44fa07ad07d034a0b8c00e81a902ae08540d68065200e06ec0e384fb12d2160c0ee94d30db659747d9816b155a269453580f52769077616082ab0caa0aa43ca810706f60e3417682710435074e17181a9035a054415e928f19ad07260d681a503925c54b0241c9830206b40ab82e32c0a10a4307822f03c506b60d482e3003a49920d5c33f06620bd463341a9834a0b8c37d41a597b20b8c0754163845a058a0d1ca4329fe28f20cfc17704c2) (ReplayFast.packedGroup 6 0x84c09380e32dd608a489891230b4214f42cd907b023604bc23a8130824f080401d81a5030206e41118103170e099416981f880fb18fc092800500fa44c2092c03b047e08b2084c201005e00ec5fd40bb805e096a03ec065120500be20f930f005e000c05d810917d210ec653865301ba04940328cb118d22e7c44493bb0f162bbc6ff833d10464b5403e9421188a097c3c98843053a186a092c065196231a43c18a6f03ee32443fa96dd2dc2302c10c88430c3610a41488b8a8213000c084812180ca190c02a8948821b01543214109a61e00bc104843b0076341c0848c110a120e6c2948a6502ad0426683802f0c29033601d822c817700bc104803b2dd500be001802f006f00ec094402f80ca00bc0938037017602445254037805e000c10480650c8600dc0529722817700bc01d8003261e04246aa80bb03d203344b3810d112a4994082410d800600ec084803f041200bc6aa80bb035a0334086823b03ae3b240f489670b7e16f421d91f709c601941a48d07261e049409080c7056e0facad0916d0a8232a456082028243541ca93410d807603040bf8647047103360178003007604246aa80bb03d200fc104810d057a0c0c066815119ad04360178003007604246aa80bb00ca0d2401f8d07021a3b2413a410d835a08240bf8cd70a6606da05dc02f0876040c001803b0212355411384130bd61e4401f81271a0e082498780bb021a03340608a5b02be09ecaa881d7024205c415e84f3105e2e1c193817505c1048601d8003261e048411b890d145104860328154821b1b44afc4109812200be01d80031a0e08fc0818209261e10ec079825d2eca00fc0848e73042a0484017822f04620594066926724ca448c149810c82cb082403293bb018214f44448d79025e44c48b9914f1f3642348b5921d2db100be12e8d07007e08247398065005e072c11e8b512bae52cc0ba80051dea0552017c1a9005d048610480650c860624ab686410f1652cc11d821705ae08f2086cfb122463d1489841098076000c12e826b045608a4081930f005f085401741058e3a44c2017c065174e055401782e4817706b43c885f2815b244c4bb816481471094a25404780ca2eac58e833d194500362b2800d0acd00ee0448959113e0224086806500764fecafa83c7261e10ec6e582ff0c861c744f2913100764fec08695f51b961c74032864322ee4c3c056818f008e041420f8959049e0a5c05d81c680770424023800300ca0f2c321803b014502b60238089021202a40568abd0d7e12d4987843b05fe000c1778792815b02a4023810900ca001405681212be902b605480ad27f60014023810900ca048632183ca815b02240408083021214cc0a881dc815302244ac889e8077043400280890106041417580652ada042402380030f2612fc98487690b4e0af455280ad0075028e04480a51a0e042403281950a32387a023c08904aa011c086871d06c6341c04482550146256444f863f021202a489840bb8dce45ca051c7690d75011e6018959011204340828109010618fc33c8121017602ac0e7825b0102092402380a307460c3428492068493019405d80ab0cf2043408281090112020c31f8121039e221c12482670a56128449f80a32e5a12c474542498a122c2a0e7c0050f1623e4298838b05d60924284916d195102ee03286790175048631f874081771da4525409b85ce2b4200fc99b01660bba000c0031a6e02ec1b2961d06c64ceca7d8edb0eaa1d4c0e681cf05be007c15e80870656026c0f484cd07962eac5d780011579026e0f48272803f000c1b181d1039a0d943a98d3701763b6ca7d93110b46007c19680ab0136048200fc0c71a6e02ec00183650eaa0d8c0e782df1db6007c69b80bb00060d943aa8363039e0b7c063952129f64cecb0e931105520adc6b880cb079612ec5e542a99a6e07a4001933b29f6559406382b11a6e0d8c0e7961d0b4613342c783cb0b7e0c9214ec30b0e220a7473641fd83fa23c2152c7770a2623ca148c78700560a4414ec0a50e790a6e19e86be83cf161411781e682af0b940ab4299842e04d214acc7b15e20d0421342918e1a1c2c4c1931e851b402480a8f770bc64062144c7cb090e04fa143c9ff05e627da0bac37709f205d2121c78f0f0105661218dfa80031dd44d98a29175a2df45b98b8903de0d2c0ac86c50c9e034c0bb8705000109fe4ac917722ea256400186fb26223a6c13f800708962d7c12993fb0c5633b213fc66d19d109e67488e8e84ef56cc5b88af084e3167c22f426f99d20bd463a426d8c9e5b82131c37500aa3b4a129c0652585029e053811284a3147454142478e76006439e4243a48a4f2211ac77705665252116c003025108964e78006843f0194065821f000600fc0328b6b0c4e021c3338eef003a448c89390e7226241ec019860b07ae1a94304421f80ca4e4c11f80030c4e150c043801d224644bc83d80331e1244cc74d831c8437453483f9151219e1e94889409f883e027a04bc41f012d003e366800e82ff075c0bf40bb8b4602ea0e3c1c70a2108462108ec281e325d4078420f80ca2a22106c2a705b105fe0bf899483d7017c48541e78af60e7a0f1d6612009072628b8aee837730a4b7040418082044a0d9c0cb202d067e36787168337112c00341958b0e06ec577418b83d65de2013c597004d))) (q (q (ReplayFast.packedGroup 6 0x5c32c8067083a03b43a180070d0a1a0c03280032b364c7c00786d1047a1a042f64017800e000c03c8017003e584c12585a70d0a1144033801d0422024a00ec45100061bec00b85a7003e087cb8093a3003a0bc4030409388a2000c032821f05ca401c035c6fb1d36050a00bc01f2c2600e403285a7043e5c04342867d08a2000c11080170c723be4002961d00320b340358841185606ac0d74017803e000c00b8079a622096a00bc1350c22169cac2821f2e02114400180790df6005c4214079843e114400187930df62b7c03c407d80060292030c003003a00145db95850f25007e6838007045a000c10f85a700ca024c12d931100fa000c12d93110d06087c2d3823f0cfa01840328667002e18e477c93bb016e006400f828c802f000c12d93110d060194322861115be5b3c00b86ef0882149414f86fb1585024e003821f0b4e096c049941b0c22569446986448127000c12d931100ca01f65cf807d01ce561414f801d0f2501f634180650006160436e81e3196501d606980d517d5019e032800300ce17b2039c33905c9019e0018073040a196403a92eb0db601f405b806680eb4f3403a407d800601cc102845103ce4a1494786ab0b4e163c3088213157101ce03985cb279a5d940778659048a184c09a40758006114412e805f07521b741d297352aea0b343eb40738006037a033c6850531011e892912f1c56448a01dc1d514fd00de00d8006805f03fc65440218cca008200dc003006e019c00d802f0076097c02393fb2a16094c35f833d278620943f88a0f240d011e01d863f0056011a01dc0470e3e341c01d807300ea1b7c18591331f62448c71c8485176101d60398067003600bc01d93fb2a161afc19e8149224101ce0338047003600bc171807d00ea5b9403980930536542a049c787053901d6017804705c601f4033801b2d320b8c02386790036341c01780730a06590ca699683040a10249f8816728d60634527920680e70b8c0238679277a019c03985cf012501ce171801b005e019cb1c8047083e01cc8df950b03a6094a039c2e3003600bc0339639008e107c03294d313462ad4594807309f64d64310896300ea22b4616407da7f617345944075ad0a19ca039c02f083e01944f181e5018a0b9c33b8bdc80cf574c0234049800644c2023c0cd29d2006c0179639008e01240328bab1ad62c6464d8617104a1fc4017806518a63452024c02f0036011cb6880492c72107c05d806715ce2e6464f865b19061dd428e80730cea22cc3f8828480e71dd43a5864f0e5e2f9446b93670fe6097c1414067805e107cb70874b195e2ea467383010321011e00d8049008e019c0179639083e01cc03a807d177a14549cf87070c9e270c4708b7680fb00bc20f833d119e0b3a03ac41f003600bcb1c8049008e019c03980650c8628242698b1f061601d456482e504d901d650488e1013644c2039c073157a2bbc19f8513037501ce28b83410375019e0179639083e28649cf874b18f20b9498e404780ca2eac00d841f008e2ba46518dcf110632143f88c52808f107c0328bab008e0cfc9da85170a262bba023c065008d012600d841f00ca019c0248bab00e601d4023cb1d008e22b468e407580ca2eac20f862f067e07249da407380ca0d72024c0670036107c0398abd05ca01244758b9280e718ac024c0670092006c20f82e509722fdc63c84d3100233b42e7889e80cf00bc03281188093238400d8d07005e00ec20f8065097204640a4806717562af403e804880cf019401781190972341c20f835d00e60b9c033862f0c56306a039c70722460fb4167406780ca0d7417380728093448c033811d1729006e001801b000a00bc99d8ed90092042406180c100ea02840568a3122dd02b600d933b000a3b6402481090186030405089110182030c0028ed90076250411c89931f3502860328bab000a049401784b9120601f417e8bb7299a18a4318407d80fa270a03ac0c10186040c0328bab000a06c413e86471282270c03a84b900fb18a44d64075805e262c0028ed9031e341c01d807d145e3eec8a7908d098201d203ec03b1f35012601d81b92676006c0028125005e019406180c1014201f4024933b003600ec7dd81731a0e453c01d8fbb014203040618103000a08040c78a6f026624ec2a98647015a42340d885a10d7605d2056c07508da11ec12b916a80eb0a2441d806501e604fc50687c522e61eac03a866921ad012699d801b009202868a18005005e00ec03281190972133c7b881511331012606080c3000a04940178065009201f6481811909720d7426982e7067e14d417e8073936218b461a40498182030c0818005024a0804683802f007603cc039962b22de14f402480a100fa02b40a882bd0a1e1ef4631899c815b51fc7cd8132814329bc77a8f9b057a1ef203ed16f229e3eec2868df10b3a45da039c1b104fa3e6c32381332b4252a40c282330a71006e00d807d22420624039407da67606240328bab000a341c017841f2262448c08c912100ce1cac5ca40678c520fb43838b9c80370804017803b00360694055818103722e1c11c810301861dc4b0084e3025a0a9c0508067041d006e002807d0c7e049401d806501c6398c89880c11206238400d921f1aaa192a00dc0c30402053c114801b015901f631f8201031e341c01d807d04ba) (ReplayFast.packedGroup 6 0x3352057cafb012e07dc3bc871f06ae27ec921882b006e27441288cb0812f07dc3bc871f06ae27ec921882b0faa2bec20f809702d202c466580af19c6134c28b81bd19d213240d088db038a335409b816f02da3124085845b094203dc9f589d1008a360c08840b18a3656aa057c09706ae1c7c0b4841f0052149466a8d5b015b132c6744097815e107c57d8cb10166025c4e8409f80363862031d123225e44c47d88b4500c5027601b80f31705025e02281128107019431f85a7268227a2040c0650219015619e80b92771013e1319502808b000c4ac86fb0036001c022801b00ca013c0a58642809f011498880551806006c0408bd51a7a013c96e8b8f2d51020602293110022041202ac08901ca0114104801b00aa0452027c011008a300c00d8bd5009e5aa202ac0452622004407283f90412155c6018959003601940798933224644bc09d893f2442165c83d812f006611d41c2883310aa10dc3218b44809f006c17880552361011602780890106006c003879b008a001400d93b113b9011600d8089000e1e6c072808129a601143b4948112b244bc6019123219616cc0278b5f047e36e46a890051bde19b4898863f00aa169c9a080c91e3d02060278b5f0021013e0448037009e027c3ab801b0f36593c60189590102020c07283f92602004489194d3224a44bc2cb84a70b620e543cf8831285a401413293b0809f020404180370f36039400d804f0ed6027410380970e664f3478c81ea813b0044056404f806e02c43cd80e5040e256404b808100363d643ab88fd07a204bcbbe813b020208fc60180650ed2013c13f916d013a086c60992310d3602dc8b9908b07c62dba05bc2a30dd210b4672409da24644bc8659131168a19b404e40b1810200dc3cd801b0022534c9fd80b117a218d489040b181ca0994056c2e52241025e1039311012d028e00b801b01ad026e032808b17b2028c00b806501162f6459e8eeb0072026c3b480df29b1029644c828f29761acc5c240a38136005c121409b80ca043c02b8d072622005c04d8b6d17b22cf4acd80468137256421c841f26221e5400b80650cce2cf4345959b081e44948919131225e026c11f86d5114220e472995772009026e032806d1b1603645ac8b4f16821d144d74093850e299c27b4057802e1a3201ac0170c85009638f835717560d0c01a89d10036000c53d93dd111232c40f6802529a100d60c7871f01e602c43218889036500960128773262231da012d31118f10046049926505c6399c6e292130142193c02b80251b6a0014051809b006a00444a786ef0ced00d65308ae103da30e41308177006a0a8418d88190ff20a2c10c92eb014900d6130928f02c631bc0ad803518d602b406989bf003619e47a093cd0752171c16d40ad869a047a01ac34d01ba59143fc8034814700946da8e6724ca0b8c153934d02c642f2012c0a10126484c02b8dc5004a499417182e90146298461c9591014b132c63740a3814218ac04980571b8a0ba4932801105ea0cfc7208a572c0a280202bcdc50142193c63b8a7d002207dc02b83171b69015e63b8011014237140028afd067a39043168842804b024c93282e30eba1c043af8dc524260094ac882a70e22083416e82db1b6a077c10c80a10c56015c63b8a7d002207dc19f826c8143011cb2640578ee618ac02b8011067e1fd40e0826c80af193c1a68c6f0d860f8402b8c6b083e106a012cdc5069a484c380804724ca0b8c050809b014609bc17a864f0ef630e413082e91b6a1c3c63893db103220543fc802515261b0c10c92eb18dd028e63b8ce917ea06fc62540a194c229ec0df8a5681375a6400285de8127399c470926480cf2f649c04047808e0b4402394d300ca1be40fd80111086499473388e11b8a2f6400b81a323fa484c00b80b528221ee44298405075a087c030cd070a11011e42180171cce2f6403081a30e7e1a4c93282e315da371403280470df2034c0fd801102ce1b6c03382a503fa5a0c27d84ff29221d04670406780ca011c37c80b52425018693282e3089d011e93282e3089e399c5ec80170346542a008c0110e7e399c20f806105ea019c023944680cf0194a4c40618022082c0088e67083e011c35a401180ce0bd420f8e670022011c53d4011883e0184033801105ea267c218884280230bd453f8e6724ca0b8c03288e114f63714327809314ae56441538a75242612e4361833f0022253cb02875327a100463bf82f5068e490cb438823104a1ba400888c30e621c0c27d80bd14ed024e17a806514f6499473388e11b8a5c7490940679cce018420f926519da019c4e9806511c233a46e28843084633040498c4b2e3a2eb2049c0e500ca33a431492651cce238453e81f705c6564415381632426198419f80ab295a0cbc66f406794fa399c421841f086210941378cc1002e2f64bba40619cce107c03094570df10186030806680ff337403cc1791755019e42184312c99018620f8047802e0662018c01717b2418200fcc6b03c2385c9cd80a2802f000c2288017083e4e0cacd801f00ce1964b9a80e929a5007e00f8141002d007e00b841f0315007680291230062011a00bc017000e007403280030dba10e42f682cd2d050076001890700fe001c00180170cb2019c20e80ed0d060194340807f003a001c00b865900ce10e4b2180f4803b)) (q (ReplayFast.packedGroup 6 0x21a403d84dd047e1b7c2ec817a8013453c243816d1d460024025804d0d42063c05981ef202e00f401f93b1032607ca005c01d243a45cc0019131229e42340b68487005a002c00786690022008486b94812622223c51f8a610f5a034c327878325062b3c09f400b803a001c0058593086210bc01f93b1199652bc5554051a29e00b48bb859d070620ec3d88051060a05b4792908d057e44c200ec003003a03aa034c7830805019600182910f0e01ac0328ddf00d2000c1af406b80061bea034c0030b3e06d2033c6e700dd005e00b8f5a80cb005c18f4063802e309202fc0172bfd0066001801880bb005c273405ba61e015a02cc0172ad9015e00b801080ab000c02a95490006015404a93cc80ab003412e4011802201a2027c0110289011e0088086808b00441e44041802226a201dc01100e100e60088b6a806f004406540318022267a015c0111365008e00889da80430044222401b888e00460018031006e006c022814101ca3bdc4838023002253ec018963900ca00dcb4f8ac7085a18b43c1805515f1004601c8045003653ec0088201000a00845378035008226b2010c011000a241ca7d8045003629bc01089f301860304432875d2c0a3bd413c40218402011400d814d028e200a008c02129f600e4015804f002100ae01c890729f6004401587870be217ac131821c804300840228fb3007205cc5374021a9f600c401b806504ee241ca7d88990072006c01d8047014a1d9447e8b3300420a9c0558328808f53ec44c804500361d7c38c871b014d00ee48394fb1132065c483821529f6226402b801b007200ec02388fd008a34fc00d80fc80af011400d85891a660abc0e680cf1cb1011e483801b0ebe104432e8665207a396415786d28077241ca7d8899003600ec7a080bf0eca1d7c38a80a5207a027a01dd4fb006200dc03282948073341c01c94fb008a006ca2f81892242020cb4c4039920e00e41269123120e08fc02290cb226202747d84039807201945d5890729f600dc11f80450036018c020912106860cfc1008ae8807325cc01b40319a0e011400d8113006200e4032800f007e4c441048037008a006cae3811725e644bc89081d901c219b4898949f031201ca01cc031041200dc022801b01e64b840488121174217148918fb1226208fcb5696d280634c441048045003600442b580810062010448840318f22011400d80650da21bdc2d180912b8e353a012c62d1951005600b8640801b02a400a8011004a003200ac045011609644fa8e9b008a27d400a9311224200e4042803100ba02a40458023001a107c0368a7d13a62eb45fa8c7703ee03e432782812db900c6022808b042a27d404d8eeb0062588c3af875722664484123960722621a947974031808a00344fa809b0ed2523a00ac04513ea026c034400d808a00e4042805f13ea016402d8015015200c454f8d590eca1d5c25e94d3262200349e8801101a2272c8024031815201140458259000e27d404d8e9b294d009602289f50136516a011c01d001d007e355978a803b2f640118795004a007c1ab804700ca0074958821f000601ac802401d802e2f6401181070cae015c6838b3d2e2a24b40d18795004a007c1ab8047047e019433380312d2e3b7c04380430ac603c4b3a81a70006102c06d902d003900c6018801717b2008c0d1801f06ae019433d4031802e0262011cbd900ae107c012801f06ae011c011870709f600c40ce92be8063009400f8bd9002e5c5459e8057083e008c1ab80470e0e13ec01d968329a614040ae8a7709a6337a011c02519ca2f640018e9a803f00c4011801f15c201944df8c69016631e428e807f004a31dc00b8b9305ca032c31782350a16417c63985252085007e011801f004a542a00fc031004601944df807f18f22f6400b87950346019c635807518d22f8c0f08b93016a18bc07d801f0f7231c496a808f0efa591412f95a11871023e2ef8687038501fe0fa8a60804723240328bd90f2e005c0114031aba6009463b8a612c6e01944df8a6103ea00c45ec8017034631a45c980652776275c4df8be3002e007c47c8c70804b1e3c5ec830b0dfa2f6400b8b3c801f29ec012807f0006003c6658227098a335203fc00f2aa5009653d8ce3001e133c665400f804a023c012800f00d3273c0cd400f9962003c0128c7500d22bec671878500fd01a601b804500360094671800f19ba08040a08c051212030c0608bab012e05f40c08069189204f49db8bf2812f009405b408f811e000cb998252811f00941128025089501e600d844a804b32c4012930f18ea58d40078cdd011e01e457d408f99624c3c63a8a7b03ee003c66e93bb19d600940508507175500960078cdd14b62bec04784fb0a6232c46758097004a31d204bc1f1126a05641a083df27fd023e52d86ed14f631d404780af19d5023e3c8800f000600a65948aa71a0e1b2c24d400f811e149404b8ceb0e1e1e2c01497312e463b9400181cd0df6281c00782708053023c53d8029015a335204bc08f0052335404b8a5b015a29ea04bca7b012e02bc63a4097a6fe023e0478ce3154603cc0cd408f93a2006c0478c75012e33ac5ea80b0811f4c2410380450036023c5d5409793a229ec01b801b012e060cbc280b7840229ec01b804519c605046028307018603042bf40b194f6338c12984c9033e) (q (ReplayFast.packedGroup 5 0x114030400f80060034000852700161e2c9dd8ed310ce09a2003cc3d0007003400380010a4e158c00593bb0006006402d954100ca011403e8a1511c60bdc01d8093002204aa006c003000e002c00085632622545429393bb001e00448b692851952019406382a7006e0034009827914e5004e006804114e630740598012802359a494781db0d92118a007c00b00025454293800f22da59a4063400f80164c440328c2b001a41ec2568fb08003003c00585a70712000476f8ba2801f23e43c587390e16003c00593bb006e0074017400faa2a002e29893bb001600dc000801d173d002e0328059000614c4003878b0ad2005c48385a703a2006c03b9367002a017c02a91a8800b32a4537930f0009001e0038001001e2e7c218802a800b2bbc09c8c6907d21344005802318ba01a2000c001000a00d2000c001004200160148741000a14c4008801e800b00942938029000a00dc01c80650796000ca8a957b0a0a14246348a6f15de0bd419e8032804b00a4000802d004a00c2016c005005a00dc29d870f000a25d401483cb057a010c0a993e9030d00e6001961c805b5454b4b401f807200a40028037005a29bc0028037005a001c001961d18d2001401b80650a0a0bd400f4039805200142988037005a29bc5778ca900ca4c3c634833d09a200ce9969006805b341c5a34029800600a403e8906805300a46838005006e506c30880628053015c3c580030052241c03e85648053028c20f8d0700ae1e2c0019311000a241c2d3807d1dbe15a40e681d12d42005c3c98a6f00ba0164634801b19520bd40ff8161005200b2013c027006a000200ecd070c29003e00e800e80630074665402d803a013a013c01d1111008600e8880803f0074a4e401b803a0082008c01d00f1002e00e8d1a801300740084001800200347dd4001801600240009173057e537a004c04900020b8c0b9801a8003000400f80088003002c15e801d003e000c898866921ae090402891550246168c2df85f9000244743f582c516f9000600e800b057a450c00080651886177c8d9832a803f550c005c0030015006e37d8a7c8017002c8468fbb226205ac683800914dd002e601908d229e121c846803301121efc898824b04b2435c01391728013453c0048047168e142430a800b22ee38e4418883710661e7c43487a3003645ac59f8495003e43dc8a183cb0b16023488e401b803645cc0018053226245540b986eb2661006e00e86e700ce215c86b915513fa10242538e310035002e24291768013453c0048b470b2600fc01c4009803a42340b6914f090e00b420f800f0022155c018800b00120e1441d88370f62) (ReplayFast.packedGroup 0 0x9004e4eec005800109f6149c0038065000a0004006800f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31746 : (runProg 6 (evenMask 217) (s31746,get4 s31746 0) p31746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h76 h82 h86 h88 h90 h94 h100 h102 h108 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s31746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3557,(R (R Z6932 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z7765 u122 122),(R u79 Z786 79)⟩,⟨Z1990,(R Z5599 u102 102),Z1990,Z1990⟩,⟨Z2700,Z6120,Z2700,Z2700⟩⟩,⟨⟨Z173,Z3758,(R (R Z7086 u24 24) u88 88),Z173⟩,⟨Z1096,(R (R Z5022 u76 76) u102 102),Z1096,Z1096⟩,⟨(R u44 Z2148 44),(R Z5720 u102 102),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2896,(R (R Z6366 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨Z380,(R (R Z4088 u76 76) u102 102),Z7421,Z380⟩,⟨(R u90 Z1424 90),(R Z5158 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2351,(R Z5800 u102 102),Z2351,Z2351⟩,⟨Z3124,Z6536,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),Z4660,(R Z7581 u94 94),(R u79 Z647 79)⟩,⟨(R Z1734 u36 36),(R Z5345 u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2528 113),Z5967,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),Z6723,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z6965,(R u65 Z30 65)⟩,⟨Z937,(R (R Z4937 u76 76) u86 86),Z937,Z937⟩,⟨Z2032,Z5625,Z2032,Z2032⟩,⟨Z2753,Z6155,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3799,Z7116,(R u65 Z227 65)⟩,⟨Z1235,(R Z5045 u76 76),Z1235,Z1235⟩,⟨(R (R Z2186 u108 108) u122 122),Z5750,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u49 Z2932 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z423 1),Z4184,(R (R (R Z7501 u24 24) u88 88) u94 94),(R u1 Z423 1)⟩,⟨Z1490,(R Z5195 u86 86),Z1490,Z1490⟩,⟨Z2371,Z5817,Z2371,Z2371⟩,⟨Z3182,Z6576,Z3182,Z3182⟩⟩,⟨⟨Z696,(R Z4745 u76 76),Z7628,Z696⟩,⟨Z1809,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2570 113),Z5999,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3319,Z6777,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,Z6994,(R u65 Z68 65)⟩,⟨Z978,(R Z4962 u76 76),Z978,Z978⟩,⟨(R (R Z2077 u100 100) u102 102),Z5661,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6280,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z275,Z3845,Z7167,Z275⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5081 u86 86),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u44 Z2243 44),(R (R Z5766 u36 36) u100 100),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3018,Z6444,Z3018,Z3018⟩⟩,⟨⟨(R Z483 u26 26),Z4456,(R (R (R Z7519 u24 24) u88 88) u94 94),(R Z483 u26 26)⟩,⟨Z1516,(R (R Z5258 u36 36) u100 100),Z1516,Z1516⟩,⟨(R Z2399 u102 102),Z5840,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R (R Z3228 u94 94) u122 122),Z6623,(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z728 15),Z4852,Z7667,(R u15 Z728 15)⟩,⟨Z1913,(R Z5398 u86 86),Z1913,Z1913⟩,⟨(R u113 Z2624 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3399,Z6808,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3706,(R Z7036 u122 122),(R u65 Z126 65)⟩,⟨Z1025,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1025,Z1025⟩,⟨Z2121,Z5702,Z2121,Z2121⟩,⟨(R u127 Z2849 127),Z6328,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3882,(R Z7344 u94 94),(R u79 Z331 79)⟩,⟨Z1393,(R (R Z5138 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2300,(R (R Z5782 u36 36) u100 100),Z2300,Z2300⟩,⟨(R u44 Z3074 44),Z6479,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4580 u36 36) u100 100),(R (R Z7546 u24 24) u88 88),(R u79 Z551 79)⟩,⟨(R Z1631 u24 24),(R Z5284 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2494,Z5862,Z2494,Z2494⟩,⟨(R u127 Z3255 127),(R Z6672 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4881,(R Z7728 u94 94),(R u79 Z752 79)⟩,⟨Z1935,Z5452,Z1935,Z1935⟩,⟨(R Z2671 u36 36),Z6076,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3467,Z6846,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R (R Z6949 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),(R Z4920 u76 76),Z7774,(R u79 Z793 79)⟩,⟨Z2004,Z5607,Z2004,Z2004⟩,⟨(R u49 Z2718 49),(R Z6128 u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3762,(R (R Z7091 u24 24) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1141,(R (R Z5026 u76 76) u102 102),Z1141,Z1141⟩,⟨(R u44 Z2152 44),(R Z5724 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2906,(R (R Z6371 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨Z392,(R Z4104 u76 76),(R Z7434 u94 94),Z392⟩,⟨(R u90 Z1433 90),(R Z5164 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2357,(R Z5805 u102 102),Z2357,Z2357⟩,⟨(R u63 Z3140 63),Z6544,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4684,(R Z7586 u94 94),(R u79 Z658 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5353 u36 36) u86 86) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2534 113),(R (R Z5975 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),Z6729,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R Z6971 u94 94),(R u1 Z36 1)⟩,⟨Z949,(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),Z949,Z949⟩,⟨Z2039,Z5636,Z2039,Z2039⟩,⟨Z2767,Z6164,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z238 65),Z3814,(R (R Z7127 u94 94) u122 122),(R u65 Z238 65)⟩,⟨(R u90 Z1264 90),(R Z5050 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2191 44),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u113 Z2956 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4248,(R (R Z7505 u24 24) u88 88),(R u65 Z440 65)⟩,⟨(R Z1495 u94 94),(R Z5204 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2378,Z5822,Z2378,Z2378⟩,⟨Z3196,Z6588,Z3196,Z3196⟩⟩,⟨⟨Z706,Z4761,(R Z7640 u94 94),Z706⟩,⟨(R Z1815 u100 100),(R (R (R Z5378 u36 36) u86 86) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6018,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3351,Z6783,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3663,(R Z7000 u122 122),Z88⟩,⟨(R u82 Z998 82),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2081 u100 100),(R (R Z5669 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z2808 63),(R (R Z6294 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3854,(R (R Z7307 u24 24) u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1366,Z5101,Z1366,Z1366⟩,⟨(R u44 Z2249 44),(R (R Z5770 u36 36) u100 100),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3037 63),Z6454,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z492,(R (R Z4476 u36 36) u100 100),(R (R Z7524 u24 24) u88 88),Z492⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5265,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5847,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),Z6631,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4861 u36 36) u100 100),Z7685,(R u15 Z739 15)⟩,⟨(R Z1922 u102 102),(R Z5404 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2635 113),Z6055,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,Z6816,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3729,Z7072,(R u65 Z130 65)⟩,⟨Z1048,(R Z5009 u76 76),Z1048,Z1048⟩,⟨Z2134,(R (R (R Z5708 u36 36) u100 100) u102 102),Z2134,Z2134⟩,⟨Z2860,(R Z6348 u122 122),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z341 79),(R Z3976 u76 76),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u79 Z341 79)⟩,⟨Z1401,Z5145,Z1401,Z1401⟩,⟨Z2318,(R (R Z5786 u36 36) u100 100),Z2318,Z2318⟩,⟨Z3086,(R Z6495 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R Z562 u76 76),(R Z4596 u102 102),(R (R (R Z7551 u24 24) u88 88) u122 122),(R Z562 u76 76)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5304,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2503 u108 108),Z5869,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3259 127),(R Z6700 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4890,Z7733,(R u79 Z757 79)⟩,⟨Z1939,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1939,Z1939⟩,⟨Z2680,Z6088,Z2680,Z2680⟩,⟨Z3517,(R Z6873 u122 122),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3586,(R (R Z6953 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4926 u76 76),Z7806,(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,(R (R Z5613 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u113 Z2732 113),Z6135,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3769,Z7097,(R u1 Z195 1)⟩,⟨Z1167,(R Z5031 u76 76),Z1167,Z1167⟩,⟨Z2156,Z5734,Z2156,Z2156⟩,⟨(R Z2910 u88 88),(R (R Z6376 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z401,Z4124,(R (R (R Z7490 u24 24) u88 88) u94 94),Z401⟩,⟨Z1447,Z5175,Z1447,Z1447⟩,⟨Z2361,(R Z5809 u102 102),Z2361,Z2361⟩,⟨(R u127 Z3154 127),Z6556,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z676,Z4712,Z7595,Z676⟩,⟨Z1765,(R Z5361 u86 86),Z1765,Z1765⟩,⟨Z2541,Z5983,Z2541,Z2541⟩,⟨(R u127 Z3296 127),(R Z6737 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,Z6978,(R u1 Z42 1)⟩,⟨Z953,(R (R Z4948 u76 76) u86 86),Z953,Z953⟩,⟨Z2046,Z5649,Z2046,Z2046⟩,⟨Z2774,Z6244,Z2774,Z2774⟩⟩,⟨⟨Z261,Z3826,Z7134,Z261⟩,⟨(R u90 Z1271 90),(R Z5054 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2230,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2230,Z2230⟩,⟨Z2976,(R Z6408 u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z449 65),(R Z4311 u86 86),(R (R Z7510 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1502,Z5236,Z1502,Z1502⟩,⟨Z2386,Z5829,Z2386,Z2386⟩,⟨Z3202,(R Z6598 u122 122),Z3202,Z3202⟩⟩,⟨⟨Z715,Z4782,Z7645,Z715⟩,⟨Z1885,(R (R Z5382 u86 86) u102 102),Z1885,Z1885⟩,⟨(R u49 Z2597 49),(R Z6028 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3359,(R (R Z6794 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,Z7012,(R u1 Z92 1)⟩,⟨Z1005,(R Z4989 u76 76),Z1005,Z1005⟩,⟨Z2096,(R Z5679 u102 102),Z2096,Z2096⟩,⟨(R u63 Z2823 63),(R Z6306 u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z300,Z3873,(R (R Z7311 u24 24) u88 88),Z300⟩,⟨Z1376,Z5126,Z1376,Z1376⟩,⟨(R u44 Z2258 44),(R (R Z5774 u36 36) u100 100),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3051 127),Z6460,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z504 90),(R (R (R Z4555 u36 36) u100 100) u102 102),(R (R (R Z7530 u24 24) u88 88) u122 122),(R u90 Z504 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5270 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5851,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z6647,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4865 u36 36) u100 100),(R Z7689 u94 94),(R u79 Z744 79)⟩,⟨Z1927,(R Z5413 u86 86),Z1927,Z1927⟩,⟨Z2652,Z6063,Z2652,Z2652⟩,⟨Z3454,(R Z6831 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z155,Z3737,Z7076,Z155⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R Z5013 u36 36) u76 76) u100 100),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u44 Z2138 44),(R (R Z5712 u36 36) u100 100),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2881 u24 24),(R (R Z6355 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z349,Z4036,(R (R Z7405 u24 24) u88 88),Z349⟩,⟨Z1411,(R (R Z5149 u36 36) u100 100),Z1411,Z1411⟩,⟨Z2330,(R Z5790 u102 102),Z2330,Z2330⟩,⟨Z3106,(R Z6503 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u44 Z583 44),(R Z4616 u102 102),(R (R (R Z7563 u24 24) u88 88) u122 122),(R u44 Z583 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5311,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2511 49),Z5890,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,(R Z6712 u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z761 15),Z4894,Z7746,(R u15 Z761 15)⟩,⟨Z1943,(R (R Z5469 u36 36) u100 100),Z1943,Z1943⟩,⟨Z2688,(R Z6098 u122 122),Z2688,Z2688⟩,⟨Z3528,(R Z6883 u122 122),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R (R (R Z6958 u24 24) u88 88) u122 122),(R u65 Z24 65)⟩,⟨Z917,(R Z4933 u76 76),(R Z7839 u122 122),Z917⟩,⟨Z2027,(R Z5618 u102 102),Z2027,Z2027⟩,⟨(R u113 Z2743 113),Z6143,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3789,(R Z7107 u94 94),(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),(R Z5039 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2180,Z5739,Z2180,Z2180⟩,⟨(R u49 Z2920 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z405 u88 88),Z4160,(R (R Z7497 u24 24) u88 88),(R Z405 u88 88)⟩,⟨Z1465,Z5187,Z1465,Z1465⟩,⟨Z2365,(R Z5813 u102 102),Z2365,Z2365⟩,⟨(R u127 Z3165 127),Z6564,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z690,(R Z4734 u76 76),Z7616,Z690⟩,⟨(R Z1788 u36 36),(R Z5369 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2546 49),Z5991,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3300 127),Z6745,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3639,(R Z6982 u94 94),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z966 u81 81),(R Z4953 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2064,(R (R Z5653 u36 36) u100 100),Z2064,Z2064⟩,⟨Z2781,Z6264,Z2781,Z2781⟩⟩,⟨⟨Z267,Z3831,Z7149,Z267⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5063 u36 36) u100 100),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2237 u108 108),(R (R Z5762 u36 36) u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2988 u26 26),Z6419,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z472,Z4356,(R (R (R Z7514 u24 24) u88 88) u94 94),Z472⟩,⟨Z1509,Z5245,Z1509,Z1509⟩,⟨(R Z2395 u102 102),Z5835,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R Z3224 u122 122),Z6607,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R Z721 u94 94),Z4836,Z7650,(R Z721 u94 94)⟩,⟨Z1896,(R (R Z5387 u86 86) u102 102),Z1896,Z1896⟩,⟨Z2619,Z6040,Z2619,Z2619⟩,⟨Z3392,(R (R Z6803 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3697,Z7020,(R u65 Z115 65)⟩,⟨(R u82 Z1012 82),(R (R Z4993 u76 76) u102 102),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2108,Z5698,Z2108,Z2108⟩,⟨(R u127 Z2840 127),Z6318,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3878,(R (R (R Z7319 u24 24) u88 88) u122 122),(R u15 Z317 15)⟩,⟨Z1388,Z5131,Z1388,Z1388⟩,⟨(R u44 Z2265 44),(R (R Z5778 u36 36) u100 100),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u127 Z3062 127),Z6466,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4565 u36 36) u100 100),(R (R Z7542 u24 24) u88 88),(R u15 Z518 15)⟩,⟨Z1618,(R (R Z5275 u36 36) u100 100),Z1618,Z1618⟩,⟨(R u44 Z2465 44),Z5858,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3251 127),Z6660,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4871 u102 102),(R Z7695 u94 94),(R u79 Z748 79)⟩,⟨Z1931,(R Z5417 u86 86),Z1931,Z1931⟩,⟨Z2665,Z6068,Z2665,Z2665⟩,⟨Z3460,(R (R Z6838 u94 94) u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3745,(R (R Z7082 u24 24) u88 88),(R Z164 u36 36)⟩,⟨(R Z1075 u81 81),(R (R (R Z5017 u36 36) u76 76) u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2144,(R (R Z5716 u36 36) u100 100),Z2144,Z2144⟩,⟨(R Z2885 u24 24),(R (R (R Z6360 u24 24) u88 88) u94 94),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4072 u76 76),(R (R (R Z7410 u24 24) u88 88) u122 122),(R Z376 u24 24)⟩,⟨(R Z1418 u26 26),(R (R Z5153 u36 36) u100 100),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2347,(R Z5796 u102 102),Z2347,Z2347⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6520 u94 94),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4637,(R Z7567 u94 94),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5340 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z5947,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),Z6718,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4905 u76 76) u86 86),(R Z7753 u122 122),(R u15 Z765 15)⟩,⟨Z1977,(R Z5474 u102 102),Z1977,Z1977⟩,⟨(R Z2696 u100 100),Z6111,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3540,Z6891,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R (R Z6946 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z787 79),(R Z4914 u76 76),Z7766,(R u79 Z787 79)⟩,⟨Z1998,Z5604,Z1998,Z1998⟩,⟨(R u49 Z2701 49),Z6122,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z179,Z3759,(R (R Z7087 u24 24) u88 88),Z179⟩,⟨(R Z1100 u24 24),(R (R Z5023 u76 76) u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u44 Z2149 44),(R Z5721 u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2897,(R (R Z6367 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨Z383,(R Z4092 u76 76),Z7424,Z383⟩,⟨Z1425,(R Z5159 u102 102),Z1425,Z1425⟩,⟨Z2352,(R Z5801 u102 102),Z2352,Z2352⟩,⟨(R u63 Z3127 63),Z6539,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4668,(R Z7582 u94 94),(R u79 Z648 79)⟩,⟨(R Z1735 u36 36),(R Z5348 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2530 113),Z5968,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),Z6724,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,Z6967,(R u65 Z32 65)⟩,⟨Z940,(R (R Z4939 u76 76) u86 86),Z940,Z940⟩,⟨Z2033,Z5630,Z2033,Z2033⟩,⟨Z2755,Z6156,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3800,(R Z7118 u94 94),(R u65 Z232 65)⟩,⟨(R Z1259 u26 26),(R Z5047 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2187 u122 122),Z5751,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u113 Z2952 113),(R (R Z6393 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4188,(R (R Z7502 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1491,(R Z5197 u86 86),Z1491,Z1491⟩,⟨Z2374,Z5818,Z2374,Z2374⟩,⟨Z3188,Z6580,Z3188,Z3188⟩⟩,⟨⟨Z697,(R Z4747 u76 76),Z7630,Z697⟩,⟨(R Z1812 u100 100),(R (R (R Z5375 u36 36) u86 86) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6007,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3320,(R (R Z6779 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3649,Z6995,(R u82 (R u65 Z69 65) 82)⟩,⟨Z979,(R Z4964 u76 76),Z979,Z979⟩,⟨(R (R Z2078 u100 100) u102 102),Z5662,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6284,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z284,Z3847,Z7168,Z284⟩,⟨Z1341,(R Z5084 u86 86),Z1341,Z1341⟩,⟨(R u44 Z2245 44),(R (R Z5767 u36 36) u100 100),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3024 63),(R Z6448 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4460,(R (R (R Z7520 u24 24) u88 88) u94 94),(R Z484 u26 26)⟩,⟨Z1520,(R Z5259 u102 102),Z1520,Z1520⟩,⟨(R Z2400 u102 102),Z5841,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R (R Z3229 u94 94) u122 122),Z6624,(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z730 15),Z4857,Z7671,(R u15 Z730 15)⟩,⟨(R Z1918 u102 102),(R Z5399 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2632 113),Z6051,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,Z6811,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3725,(R (R Z7054 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1026,(R (R Z5003 u76 76) u102 102),Z1026,Z1026⟩,⟨Z2130,Z5703,Z2130,Z2130⟩,⟨(R u127 Z2850 127),Z6336,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3884,(R Z7351 u94 94),(R u79 Z334 79)⟩,⟨Z1394,(R Z5139 u102 102),Z1394,Z1394⟩,⟨Z2303,(R (R Z5783 u36 36) u100 100),Z2303,Z2303⟩,⟨Z3080,Z6480,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4584 u36 36) u100 100),(R (R Z7548 u24 24) u88 88),(R u79 Z555 79)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5295,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2495,Z5863,Z2495,Z2495⟩,⟨(R u127 Z3256 127),Z6691,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4882,(R Z7730 u94 94),(R u79 Z753 79)⟩,⟨Z1936,(R (R Z5454 u36 36) u100 100),Z1936,Z1936⟩,⟨(R Z2672 u36 36),Z6079,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3498,(R Z6847 u122 122),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,(R (R Z6950 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z794 79),(R (R Z4921 u76 76) u86 86),(R Z7796 u122 122),(R u79 Z794 79)⟩,⟨Z2006,(R (R (R Z5608 u36 36) u100 100) u102 102),Z2006,Z2006⟩,⟨(R u49 Z2719 49),Z6131,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3763,(R (R Z7092 u24 24) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1151 u24 24),(R (R Z5027 u76 76) u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2153,Z5727,Z2153,Z2153⟩,⟨(R Z2907 u88 88),(R (R Z6372 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z394,(R Z4108 u76 76),Z7445,Z394⟩,⟨(R u90 Z1435 90),Z5167,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2358,(R Z5806 u102 102),Z2358,Z2358⟩,⟨(R u127 Z3151 127),Z6547,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4688,Z7590,(R u79 Z660 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5354 u86 86) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2535 113),(R (R Z5976 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3293 127),(R Z6730 u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,Z6972,(R u1 Z37 1)⟩,⟨Z950,(R (R (R Z4943 u76 76) u86 86) u102 102),Z950,Z950⟩,⟨Z2040,Z5639,Z2040,Z2040⟩,⟨Z2768,(R Z6168 u122 122),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),Z3816,Z7129,(R u65 Z239 65)⟩,⟨(R u90 Z1265 90),(R Z5051 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2197 44),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u113 Z2958 113),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4280 u86 86) u102 102),(R (R Z7506 u24 24) u88 88),(R u65 Z441 65)⟩,⟨(R Z1496 u94 94),(R Z5205 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2380,Z5825,Z2380,Z2380⟩,⟨Z3197,Z6594,Z3197,Z3197⟩⟩,⟨⟨Z708,Z4762,(R Z7641 u94 94),Z708⟩,⟨Z1817,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1817,Z1817⟩,⟨Z2594,Z6019,Z2594,Z2594⟩,⟨Z3352,Z6785,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3665,Z7001,(R u1 Z89 1)⟩,⟨(R u82 Z999 82),(R (R Z4982 u76 76) u102 102),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5670 u36 36) u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u63 Z2811 63),(R (R Z6295 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3861,(R (R Z7308 u24 24) u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨Z1367,Z5116,Z1367,Z1367⟩,⟨(R u44 Z2252 44),(R (R Z5771 u36 36) u100 100),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3045 127),Z6455,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4508,(R (R Z7527 u24 24) u88 88),(R u90 Z495 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5266,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5848,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),Z6632,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4862 u36 36) u100 100),(R Z7686 u122 122),(R u15 Z741 15)⟩,⟨Z1923,(R Z5406 u86 86),Z1923,Z1923⟩,⟨(R u113 Z2636 113),Z6056,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R Z6818 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,Z3730,Z7073,Z139⟩,⟨Z1063,(R Z5010 u76 76),Z1063,Z1063⟩,⟨Z2135,(R (R Z5709 u36 36) u100 100),Z2135,Z2135⟩,⟨Z2870,(R (R Z6350 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4012 u36 36) u100 100),(R (R Z7401 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1402,Z5146,Z1402,Z1402⟩,⟨Z2319,(R (R Z5787 u36 36) u100 100),Z2319,Z2319⟩,⟨(R u44 Z3087 44),(R Z6496 u94 94),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z579,(R Z4600 u102 102),(R (R Z7555 u24 24) u88 88),Z579⟩,⟨(R Z1657 u88 88),Z5307,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2504,Z5870,Z2504,Z2504⟩,⟨(R u127 Z3260 127),Z6703,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z758,Z4891,Z7741,Z758⟩,⟨Z1940,(R (R Z5465 u36 36) u100 100),Z1940,Z1940⟩,⟨Z2682,Z6091,Z2682,Z2682⟩,⟨Z3521,Z6879,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R Z6955 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u90 (R u82 Z904 82) 90),(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z7817 u122 122),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2016,(R (R Z5614 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u113 Z2733 113),Z6136,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3771,Z7099,(R u1 Z200 1)⟩,⟨Z1168,(R Z5032 u76 76),Z1168,Z1168⟩,⟨Z2167,Z5735,Z2167,Z2167⟩,⟨(R Z2911 u88 88),(R (R Z6378 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z402 u88 88),Z4140,(R (R Z7491 u24 24) u88 88),(R Z402 u88 88)⟩,⟨Z1452,Z5176,Z1452,Z1452⟩,⟨Z2362,(R Z5810 u102 102),Z2362,Z2362⟩,⟨(R u127 Z3162 127),Z6558,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z677,Z4716,Z7612,Z677⟩,⟨Z1783,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1783,Z1783⟩,⟨(R u49 Z2542 49),(R Z5985 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),Z6738,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,Z6979,(R u1 Z44 1)⟩,⟨Z960,(R (R Z4949 u76 76) u86 86),Z960,Z960⟩,⟨Z2050,Z5650,Z2050,Z2050⟩,⟨Z2775,Z6248,Z2775,Z2775⟩⟩,⟨⟨Z262,Z3827,Z7135,Z262⟩,⟨Z1273,(R Z5055 u76 76),Z1273,Z1273⟩,⟨Z2231,(R (R (R Z5759 u36 36) u100 100) u102 102),Z2231,Z2231⟩,⟨Z2977,Z6411,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z450 65),(R Z4312 u86 86),(R (R (R Z7511 u24 24) u88 88) u122 122),(R u65 Z450 65)⟩,⟨Z1503,(R (R Z5237 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2387,Z5830,Z2387,Z2387⟩,⟨Z3203,(R Z6600 u122 122),Z3203,Z3203⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R Z4789 u36 36) u86 86) u100 100),Z7646,(R Z718 u94 94)⟩,⟨Z1892,(R (R Z5383 u86 86) u102 102),Z1892,Z1892⟩,⟨(R u49 Z2598 49),Z6031,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3372,(R (R (R Z6795 u24 24) u88 88) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,Z7014,(R u1 Z100 1)⟩,⟨Z1006,(R Z4990 u76 76),Z1006,Z1006⟩,⟨Z2104,Z5689,Z2104,Z2104⟩,⟨(R u63 Z2826 63),(R Z6308 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3874,(R (R Z7313 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1381,Z5127,Z1381,Z1381⟩,⟨(R u44 Z2261 44),(R (R Z5775 u36 36) u100 100),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3056 127),Z6462,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z505 90),(R (R (R Z4556 u36 36) u100 100) u102 102),(R (R Z7532 u24 24) u88 88),(R u90 Z505 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5271 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5853,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z6648,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4866 u36 36) u100 100),(R Z7691 u94 94),(R u79 Z745 79)⟩,⟨Z1928,(R Z5414 u86 86),Z1928,Z1928⟩,⟨Z2654,Z6064,Z2654,Z2654⟩,⟨Z3455,(R Z6833 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z158,Z3739,Z7078,Z158⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R (R Z5014 u36 36) u76 76) u100 100),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u44 Z2139 44),(R (R Z5713 u36 36) u100 100),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2882 u24 24),(R (R Z6356 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z353,Z4044,(R (R Z7407 u24 24) u88 88),Z353⟩,⟨Z1412,(R (R Z5150 u36 36) u100 100),Z1412,Z1412⟩,⟨Z2343,(R Z5791 u102 102),Z2343,Z2343⟩,⟨Z3115,(R Z6504 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u44 Z585 44),(R Z4620 u102 102),(R (R Z7564 u24 24) u88 88),(R u44 Z585 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2514 49),Z5914,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),Z6713,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4899,(R Z7747 u122 122),(R u15 Z762 15)⟩,⟨Z1944,(R (R Z5470 u36 36) u100 100),Z1944,Z1944⟩,⟨Z2691,(R Z6100 u122 122),Z2691,Z2691⟩,⟨Z3531,(R (R Z6887 u24 24) u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,Z6959,(R u65 Z25 65)⟩,⟨Z922,(R Z4934 u76 76),(R Z7852 u122 122),Z922⟩,⟨Z2028,(R Z5622 u102 102),Z2028,Z2028⟩,⟨(R u113 Z2744 113),Z6144,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,Z7108,(R u65 Z221 65)⟩,⟨(R Z1179 u88 88),(R Z5040 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5747,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u49 Z2921 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z406,Z4168,(R (R Z7498 u24 24) u88 88),Z406⟩,⟨Z1468,Z5188,Z1468,Z1468⟩,⟨Z2367,(R Z5814 u102 102),Z2367,Z2367⟩,⟨(R u127 Z3166 127),(R Z6568 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z691,(R Z4738 u76 76),Z7620,Z691⟩,⟨(R Z1789 u36 36),(R Z5371 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2547 49),Z5992,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3316,Z6746,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R Z6984 u94 94),(R u65 Z65 65)⟩,⟨(R Z967 u81 81),(R Z4954 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2065,(R Z5654 u102 102),Z2065,Z2065⟩,⟨Z2790,Z6268,Z2790,Z2790⟩⟩,⟨⟨Z269,Z3832,Z7150,Z269⟩,⟨(R u90 Z1317 90),Z5071,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2238 u108 108),(R (R Z5763 u36 36) u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2989 u26 26),Z6424,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z480 u26 26),Z4428,(R (R (R Z7515 u24 24) u88 88) u94 94),(R Z480 u26 26)⟩,⟨Z1510,(R (R Z5248 u36 36) u100 100),Z1510,Z1510⟩,⟨(R Z2396 u102 102),Z5836,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R (R Z3225 u94 94) u122 122),Z6615,(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4839 u36 36) u100 100),(R Z7651 u122 122),(R Z722 u94 94)⟩,⟨Z1897,(R (R Z5388 u86 86) u102 102),Z1897,Z1897⟩,⟨(R u113 Z2621 113),Z6043,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3393,(R (R Z6804 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3699,(R Z7021 u122 122),(R u65 Z116 65)⟩,⟨Z1016,(R Z4999 u76 76),Z1016,Z1016⟩,⟨Z2110,Z5699,Z2110,Z2110⟩,⟨(R u127 Z2841 127),Z6322,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3879,(R Z7321 u94 94),(R u15 Z318 15)⟩,⟨Z1389,Z5134,Z1389,Z1389⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z5779 u36 36) u100 100),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3063 127),Z6467,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4568 u36 36) u100 100),(R (R Z7543 u24 24) u88 88),(R u15 Z519 15)⟩,⟨(R Z1628 u24 24),(R (R Z5276 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u44 Z2466 44),Z5859,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u127 Z3252 127),Z6663,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4874 u102 102),(R (R Z7696 u94 94) u122 122),(R u79 Z749 79)⟩,⟨Z1932,Z5432,Z1932,Z1932⟩,⟨(R Z2668 u36 36),Z6071,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3463,Z6840,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3746,(R (R Z7083 u24 24) u88 88),(R Z165 u36 36)⟩,⟨Z1084,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1084,Z1084⟩,⟨Z2145,(R Z5717 u102 102),Z2145,Z2145⟩,⟨Z2886,(R (R Z6362 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R Z377 u24 24),(R Z4076 u76 76),Z7411,(R Z377 u24 24)⟩,⟨(R Z1420 u26 26),(R (R Z5154 u36 36) u100 100),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2348,(R Z5797 u102 102),Z2348,Z2348⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6528 u94 94),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4640,Z7576,(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5341 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),Z5955,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),Z6719,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4908 u76 76),Z7755,(R u15 Z766 15)⟩,⟨Z1978,Z5493,Z1978,Z1978⟩,⟨(R Z2697 u100 100),Z6112,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3543,Z6898,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R (R Z6947 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R Z4917 u76 76),(R Z7767 u122 122),(R u79 Z788 79)⟩,⟨Z2001,Z5605,Z2001,Z2001⟩,⟨(R u49 Z2706 49),Z6123,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3760,(R (R Z7088 u24 24) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5024 u76 76) u102 102),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u44 Z2150 44),(R Z5722 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2899,(R (R Z6368 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨Z386,(R Z4096 u76 76),Z7431,Z386⟩,⟨Z1427,(R Z5160 u102 102),Z1427,Z1427⟩,⟨Z2354,(R Z5802 u102 102),Z2354,Z2354⟩,⟨(R u63 Z3128 63),Z6540,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4676,(R Z7584 u94 94),(R u79 Z656 79)⟩,⟨(R Z1736 u36 36),(R Z5350 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2531 113),Z5970,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),Z6725,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3615,Z6968,(R (R u65 Z34 65) u81 81)⟩,⟨Z941,(R (R Z4940 u76 76) u86 86),Z941,Z941⟩,⟨Z2034,Z5634,Z2034,Z2034⟩,⟨Z2756,Z6159,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z233 65),Z3810,(R Z7125 u94 94),(R u65 Z233 65)⟩,⟨(R Z1260 u26 26),(R Z5048 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5752,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u113 Z2953 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4204,(R (R Z7503 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1492,(R (R (R Z5198 u36 36) u86 86) u100 100),Z1492,Z1492⟩,⟨Z2375,Z5819,Z2375,Z2375⟩,⟨Z3194,Z6586,Z3194,Z3194⟩⟩,⟨⟨Z702,(R Z4749 u76 76),(R Z7633 u94 94),Z702⟩,⟨(R Z1813 u100 100),(R (R (R Z5376 u36 36) u86 86) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2573 113),Z6015,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3324,Z6781,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,Z6997,(R u65 Z70 65)⟩,⟨Z980,(R Z4979 u76 76),Z980,Z980⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R Z5663 u36 36) u100 100) u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6288,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3848,Z7170,(R Z294 u86 86)⟩,⟨Z1343,(R Z5086 u86 86),Z1343,Z1343⟩,⟨(R u44 Z2246 44),(R (R Z5768 u36 36) u100 100),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3025 63),(R Z6450 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4464,(R (R (R (R Z7521 u24 24) u88 88) u94 94) u122 122),(R Z485 u26 26)⟩,⟨(R Z1525 u26 26),Z5261,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2401,Z5843,Z2401,Z2401⟩,⟨(R u63 Z3232 63),(R Z6626 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4859 u36 36) u100 100) u102 102),(R Z7677 u122 122),(R u15 Z732 15)⟩,⟨(R Z1919 u102 102),(R Z5401 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2633 113),Z6052,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3413,Z6814,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3726,(R (R Z7068 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1027,(R Z5006 u76 76),Z1027,Z1027⟩,⟨Z2131,Z5704,Z2131,Z2131⟩,⟨(R u127 Z2852 127),Z6338,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3885,Z7395,(R u79 Z335 79)⟩,⟨Z1399,Z5141,Z1399,Z1399⟩,⟨Z2304,(R (R Z5784 u36 36) u100 100),Z2304,Z2304⟩,⟨Z3082,Z6487,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4588 u36 36) u100 100),(R (R Z7549 u24 24) u88 88),(R u79 Z556 79)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5296,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R Z2501 u108 108),Z5864,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3257 127),Z6695,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4883,(R (R Z7731 u94 94) u122 122),(R u79 Z754 79)⟩,⟨Z1937,Z5460,Z1937,Z1937⟩,⟨(R Z2673 u36 36),Z6080,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3500,Z6861,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R (R Z6951 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4924 u76 76),Z7799,(R u49 (R u1 Z827 1) 49)⟩,⟨Z2007,(R (R Z5610 u36 36) u100 100),Z2007,Z2007⟩,⟨(R u113 Z2727 113),Z6132,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3765,(R (R Z7093 u24 24) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1153 u24 24),(R (R Z5028 u76 76) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,Z5730,Z2154,Z2154⟩,⟨(R Z2908 u88 88),(R (R Z6374 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z397,(R Z4112 u76 76),(R Z7488 u122 122),Z397⟩,⟨Z1438,Z5170,Z1438,Z1438⟩,⟨Z2359,(R Z5807 u102 102),Z2359,Z2359⟩,⟨(R u127 Z3152 127),Z6548,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,Z4696,Z7593,Z669⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5356 u86 86),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2537 113),Z5978,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z6974,(R u1 Z39 1)⟩,⟨Z951,(R (R Z4945 u76 76) u86 86),Z951,Z951⟩,⟨Z2044,Z5647,Z2044,Z2044⟩,⟨Z2769,(R (R Z6238 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z244,Z3817,Z7131,Z244⟩,⟨(R u90 Z1267 90),(R Z5052 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2198 44),(R (R (R Z5756 u36 36) u100 100) u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2961 u122 122),(R (R (R Z6399 u24 24) u88 88) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4284 u86 86),(R (R Z7508 u24 24) u88 88),(R u65 Z446 65)⟩,⟨(R Z1497 u94 94),(R Z5206 u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2381,Z5826,Z2381,Z2381⟩,⟨Z3199,Z6595,Z3199,Z3199⟩⟩,⟨⟨Z710,Z4773,(R (R Z7642 u94 94) u122 122),Z710⟩,⟨Z1871,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1871,Z1871⟩,⟨(R u49 Z2595 49),Z6023,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3355,Z6791,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3666,Z7009,(R u1 Z90 1)⟩,⟨(R u82 Z1000 82),(R Z4987 u76 76),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2083,(R (R Z5671 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u63 Z2814 63),(R (R Z6296 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3866,(R (R (R Z7309 u24 24) u88 88) u94 94),(R (R Z298 u86 86) u102 102)⟩,⟨Z1369,Z5120,Z1369,Z1369⟩,⟨(R u44 Z2254 44),(R (R Z5772 u36 36) u100 100),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3049 127),Z6456,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4516 u36 36) u100 100),(R (R Z7528 u24 24) u88 88),(R u90 Z502 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5268 u36 36) u100 100) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5849,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),Z6639,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4863 u36 36) u100 100),(R Z7687 u122 122),(R u79 Z742 79)⟩,⟨Z1925,(R Z5408 u86 86),Z1925,Z1925⟩,⟨Z2645,(R Z6059 u94 94),Z2645,Z2645⟩,⟨Z3451,Z6827,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3732,Z7074,Z141⟩,⟨Z1064,(R Z5011 u76 76),Z1064,Z1064⟩,⟨Z2136,(R (R Z5710 u36 36) u100 100),Z2136,Z2136⟩,⟨Z2871,(R (R Z6352 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z344 79),Z4024,(R (R Z7403 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1403,Z5147,Z1403,Z1403⟩,⟨Z2326,(R (R Z5788 u36 36) u100 100),Z2326,Z2326⟩,⟨(R u44 Z3088 44),(R Z6498 u94 94),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4604 u102 102),(R (R (R Z7556 u24 24) u88 88) u122 122),(R u44 Z580 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5308,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2505 u108 108),Z5871,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3261 127),(R Z6706 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4892,Z7742,(R u15 Z759 15)⟩,⟨Z1941,(R (R Z5466 u36 36) u100 100),Z1941,Z1941⟩,⟨Z2684,Z6095,Z2684,Z2684⟩,⟨Z3525,(R Z6880 u122 122),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R (R Z6956 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u90 (R u82 Z905 82) 90),(R (R Z4928 u76 76) u102 102),Z7828,(R u90 (R u82 Z905 82) 90)⟩,⟨Z2024,(R (R Z5615 u36 36) u100 100),Z2024,Z2024⟩,⟨(R u113 Z2738 113),Z6139,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3773,Z7104,(R u1 Z201 1)⟩,⟨Z1171,(R Z5034 u76 76),Z1171,Z1171⟩,⟨Z2169,Z5736,Z2169,Z2169⟩,⟨Z2912,(R (R Z6379 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4152 u36 36) u100 100),(R (R Z7494 u24 24) u88 88),(R Z403 u88 88)⟩,⟨Z1454,Z5177,Z1454,Z1454⟩,⟨Z2363,(R Z5811 u102 102),Z2363,Z2363⟩,⟨(R u127 Z3163 127),Z6559,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z688,Z4724,Z7614,Z688⟩,⟨(R Z1786 u36 36),(R (R Z5364 u86 86) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2543 49),(R Z5986 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),Z6742,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,Z6980,(R u65 Z62 65)⟩,⟨(R Z964 u81 81),(R (R Z4950 u76 76) u86 86),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z2051 u36 36),Z5651,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2776,Z6256,Z2776,Z2776⟩⟩,⟨⟨Z263,Z3829,Z7146,Z263⟩,⟨Z1280,(R Z5056 u76 76),Z1280,Z1280⟩,⟨Z2235,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2235,Z2235⟩,⟨Z2986,Z6412,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4332 u36 36) u100 100),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u65 Z452 65)⟩,⟨Z1504,Z5243,Z1504,Z1504⟩,⟨Z2390,Z5831,Z2390,Z2390⟩,⟨Z3211,Z6603,Z3211,Z3211⟩⟩,⟨⟨Z719,(R Z4792 u86 86),Z7648,Z719⟩,⟨Z1893,(R (R Z5385 u86 86) u102 102),Z1893,Z1893⟩,⟨(R u49 Z2607 49),Z6032,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3375,(R (R Z6796 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3690,(R Z7015 u122 122),(R u1 Z103 1)⟩,⟨(R u82 Z1010 82),(R Z4991 u76 76),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2105,Z5692,Z2105,Z2105⟩,⟨(R u127 Z2834 127),Z6311,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3875,(R (R Z7317 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1382,(R (R Z5128 u36 36) u100 100),Z1382,Z1382⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z5776 u36 36) u100 100),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3057 127),Z6463,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4560 u36 36) u100 100),(R (R Z7537 u24 24) u88 88),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5273 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5855,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R Z6652 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4867 u36 36) u100 100),(R Z7693 u94 94),(R u79 Z746 79)⟩,⟨Z1929,(R Z5415 u86 86),Z1929,Z1929⟩,⟨Z2656,Z6066,Z2656,Z2656⟩,⟨Z3456,(R Z6835 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z162,Z3741,Z7079,Z162⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R (R Z5015 u36 36) u76 76) u100 100),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u44 Z2140 44),(R (R Z5714 u36 36) u100 100),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2883 u24 24),(R (R (R Z6358 u24 24) u88 88) u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z366,(R Z4052 u76 76),(R (R Z7408 u24 24) u88 88),Z366⟩,⟨Z1413,(R (R Z5151 u36 36) u100 100),Z1413,Z1413⟩,⟨Z2344,(R Z5794 u102 102),Z2344,Z2344⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6507 u94 94),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z618,Z4628,(R (R (R Z7565 u24 24) u88 88) u122 122),Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5325 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2515 49),Z5918,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),Z6716,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4901,Z7750,(R u15 Z763 15)⟩,⟨Z1948,(R (R Z5471 u36 36) u100 100),Z1948,Z1948⟩,⟨(R Z2694 u100 100),Z6108,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3536,Z6888,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,Z6961,(R u65 Z27 65)⟩,⟨Z925,(R Z4935 u76 76),Z925,Z925⟩,⟨Z2029,(R Z5623 u102 102),Z2029,Z2029⟩,⟨(R u113 Z2745 113),Z6147,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3794,Z7112,(R u65 Z225 65)⟩,⟨(R Z1180 u88 88),(R Z5043 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2184 u108 108),Z5748,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u49 Z2926 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4176,(R (R Z7499 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1470,Z5191,Z1470,Z1470⟩,⟨Z2368,(R Z5815 u102 102),Z2368,Z2368⟩,⟨Z3175,Z6571,Z3175,Z3175⟩⟩,⟨⟨Z694,(R Z4740 u76 76),Z7621,Z694⟩,⟨Z1791,(R Z5372 u86 86),Z1791,Z1791⟩,⟨(R u49 Z2549 49),Z5995,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,(R Z6747 u122 122),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R Z6990 u94 94),(R u65 Z66 65)⟩,⟨(R Z969 u81 81),(R Z4955 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2066,Z5656,Z2066,Z2066⟩,⟨(R Z2800 u102 102),Z6272,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z270,Z3842,Z7159,Z270⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2240 u108 108),(R (R Z5764 u36 36) u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2990 u26 26),Z6436,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z481,Z4440,(R (R (R Z7516 u24 24) u88 88) u94 94),Z481⟩,⟨Z1514,Z5254,Z1514,Z1514⟩,⟨Z2397,Z5837,Z2397,Z2397⟩,⟨(R (R Z3226 u94 94) u122 122),Z6616,(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R Z723 u94 94),Z4842,Z7653,(R Z723 u94 94)⟩,⟨Z1911,(R (R Z5389 u86 86) u102 102),Z1911,Z1911⟩,⟨(R u113 Z2622 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3395,(R (R (R Z6805 u24 24) u88 88) u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3701,(R Z7026 u122 122),(R u65 Z117 65)⟩,⟨(R Z1021 u88 88),(R Z5000 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2112,Z5700,Z2112,Z2112⟩,⟨(R u127 Z2846 127),Z6323,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3880,(R Z7332 u94 94),(R u15 Z320 15)⟩,⟨Z1390,Z5136,Z1390,Z1390⟩,⟨(R u44 (R Z2268 u36 36) 44),(R (R Z5780 u36 36) u100 100),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3068,Z6470,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4572 u36 36) u100 100),(R (R Z7544 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1629,(R Z5282 u102 102),Z1629,Z1629⟩,⟨(R u44 Z2467 44),Z5860,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u127 Z3253 127),Z6667,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4877,(R Z7708 u94 94),(R u79 Z750 79)⟩,⟨Z1933,Z5439,Z1933,Z1933⟩,⟨Z2669,Z6072,Z2669,Z2669⟩,⟨Z3464,Z6842,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3747,(R (R (R Z7084 u24 24) u88 88) u94 94),(R Z166 u36 36)⟩,⟨Z1085,(R (R (R Z5019 u36 36) u76 76) u100 100),Z1085,Z1085⟩,⟨Z2146,(R Z5718 u102 102),Z2146,Z2146⟩,⟨Z2888,(R (R Z6363 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R Z378 u24 24),(R Z4080 u76 76),Z7413,(R Z378 u24 24)⟩,⟨(R u90 Z1421 90),(R (R Z5155 u36 36) u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2349,(R Z5798 u102 102),Z2349,Z2349⟩,⟨(R Z3122 u108 108),(R (R Z6532 u94 94) u122 122),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4644,(R Z7578 u94 94),(R u79 Z645 79)⟩,⟨Z1712,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2526 113),Z5959,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),(R Z6720 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4909 u76 76),(R Z7758 u122 122),(R u15 Z767 15)⟩,⟨Z1983,(R Z5589 u102 102),Z1983,Z1983⟩,⟨(R Z2698 u100 100),(R (R Z6114 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3553,Z6899,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3561,(R (R (R Z6948 u24 24) u88 88) u94 94),(R u1 Z6 1)⟩,⟨(R u79 Z792 79),(R Z4919 u76 76),(R Z7768 u122 122),(R u79 Z792 79)⟩,⟨Z2002,Z5606,Z2002,Z2002⟩,⟨(R u49 Z2707 49),Z6124,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3761,(R (R Z7089 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z1129,(R (R Z5025 u76 76) u102 102),Z1129,Z1129⟩,⟨(R u44 Z2151 44),(R Z5723 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2902,(R (R Z6370 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨Z390,(R Z4100 u76 76),(R Z7433 u122 122),Z390⟩,⟨(R u90 Z1431 90),(R Z5163 u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2356,(R Z5803 u102 102),Z2356,Z2356⟩,⟨(R u63 Z3136 63),Z6543,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4680,(R Z7585 u94 94),(R u79 Z657 79)⟩,⟨Z1737,(R Z5351 u86 86),Z1737,Z1737⟩,⟨(R u113 Z2532 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),Z6727,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z6969,Z35⟩,⟨Z948,(R (R Z4941 u76 76) u86 86),Z948,Z948⟩,⟨Z2038,Z5635,Z2038,Z2038⟩,⟨Z2763,Z6163,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z237 65),Z3813,(R Z7126 u94 94),(R u65 Z237 65)⟩,⟨(R u90 Z1262 90),(R Z5049 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2189,(R (R (R Z5753 u36 36) u100 100) u102 102),Z2189,Z2189⟩,⟨(R u113 Z2955 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4232,(R (R Z7504 u24 24) u88 88),(R u65 Z437 65)⟩,⟨(R Z1494 u94 94),(R (R Z5199 u86 86) u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2377,Z5821,Z2377,Z2377⟩,⟨Z3195,Z6587,Z3195,Z3195⟩⟩,⟨⟨Z704,(R (R Z4758 u36 36) u100 100),(R Z7635 u94 94),Z704⟩,⟨(R Z1814 u100 100),(R (R (R Z5377 u36 36) u86 86) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6016,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3327,(R Z6782 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3661,Z6999,(R u82 (R u65 Z71 65) 82)⟩,⟨Z990,(R Z4980 u76 76),Z990,Z990⟩,⟨(R Z2080 u102 102),(R (R Z5665 u36 36) u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6292 u122 122),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z3849,(R (R Z7293 u24 24) u88 88),(R Z295 u102 102)⟩,⟨Z1364,Z5095,Z1364,Z1364⟩,⟨(R u44 Z2248 44),(R (R Z5769 u36 36) u100 100),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3036 63),(R Z6452 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4468,(R (R Z7523 u24 24) u88 88),(R u90 Z491 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5264,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5845,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),(R Z6628 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4860 u36 36) u100 100),Z7683,(R u15 Z734 15)⟩,⟨(R Z1920 u102 102),(R Z5402 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2634 113),Z6054,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,Z6815,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3727,Z7069,(R u65 Z129 65)⟩,⟨Z1046,(R Z5008 u76 76),Z1046,Z1046⟩,⟨Z2133,Z5707,Z2133,Z2133⟩,⟨Z2859,Z6344,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R (R Z7399 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1400,Z5144,Z1400,Z1400⟩,⟨Z2313,(R (R Z5785 u36 36) u100 100),Z2313,Z2313⟩,⟨(R u44 Z3085 44),(R Z6492 u122 122),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4592 u102 102),(R (R Z7550 u24 24) u88 88),(R u79 Z557 79)⟩,⟨(R Z1655 u94 94),Z5300,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2502 u108 108),Z5868,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3258 127),Z6696,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4887,(R (R Z7732 u94 94) u122 122),(R u79 Z755 79)⟩,⟨Z1938,Z5462,Z1938,Z1938⟩,⟨Z2678,Z6087,Z2678,Z2678⟩,⟨Z3505,Z6872,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R (R Z6952 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4925 u76 76),Z7801,(R u49 (R u1 Z830 1) 49)⟩,⟨Z2009,(R (R Z5611 u36 36) u100 100),Z2009,Z2009⟩,⟨(R u113 Z2731 113),Z6134,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z194,Z3767,(R (R (R Z7094 u24 24) u88 88) u122 122),Z194⟩,⟨(R Z1154 u24 24),(R Z5029 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2155,Z5732,Z2155,Z2155⟩,⟨(R Z2909 u88 88),(R (R Z6375 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4116 u76 76),(R (R Z7489 u24 24) u88 88),(R Z400 u88 88)⟩,⟨(R Z1445 u76 76),Z5172,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2360,(R Z5808 u102 102),Z2360,Z2360⟩,⟨(R u127 Z3153 127),Z6555,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,Z4704,Z7594,Z671⟩,⟨(R Z1763 u102 102),(R Z5359 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5980,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3295 127),Z6735,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z6975,(R u1 Z40 1)⟩,⟨Z952,(R (R Z4946 u76 76) u86 86),Z952,Z952⟩,⟨Z2045,Z5648,Z2045,Z2045⟩,⟨Z2773,(R (R Z6240 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z247,Z3823,Z7133,Z247⟩,⟨(R u90 Z1268 90),(R Z5053 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2229,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2229,Z2229⟩,⟨Z2966,(R (R (R Z6400 u24 24) u88 88) u122 122),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z447 65),(R Z4300 u86 86),(R (R Z7509 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1499,(R Z5207 u86 86),Z1499,Z1499⟩,⟨Z2384,Z5827,Z2384,Z2384⟩,⟨Z3201,Z6596,Z3201,Z3201⟩⟩,⟨⟨Z712,(R (R Z4774 u36 36) u100 100),Z7644,Z712⟩,⟨Z1873,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1873,Z1873⟩,⟨(R u49 Z2596 49),(R Z6026 u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3357,(R (R Z6793 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,Z7010,(R u1 Z91 1)⟩,⟨Z1004,(R Z4988 u76 76),Z1004,Z1004⟩,⟨Z2084,(R Z5678 u102 102),Z2084,Z2084⟩,⟨(R u63 Z2815 63),Z6302,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3868,(R (R Z7310 u24 24) u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z1375,Z5125,Z1375,Z1375⟩,⟨(R u44 Z2255 44),(R (R Z5773 u36 36) u100 100),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3050 127),Z6458,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z503,Z4548,(R (R Z7529 u24 24) u88 88),Z503⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5269 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5850,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3244 63),Z6643,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4864 u36 36) u100 100),(R Z7688 u94 94),(R u79 Z743 79)⟩,⟨Z1926,(R Z5412 u86 86),Z1926,Z1926⟩,⟨Z2647,(R Z6060 u94 94),Z2647,Z2647⟩,⟨Z3452,(R Z6829 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z146,Z3735,Z7075,Z146⟩,⟨Z1069,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z1069,Z1069⟩,⟨(R u44 Z2137 44),(R (R Z5711 u36 36) u100 100),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2880,(R (R Z6354 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z346 79),Z4028,(R (R Z7404 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1404,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1404,Z1404⟩,⟨Z2327,(R Z5789 u102 102),Z2327,Z2327⟩,⟨(R u44 Z3091 44),(R Z6500 u94 94),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4612 u102 102),(R (R Z7562 u24 24) u88 88),(R u44 Z581 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5310,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2509 49),Z5872,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),(R Z6710 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4893,Z7744,(R u15 Z760 15)⟩,⟨Z1942,(R (R Z5467 u36 36) u100 100),Z1942,Z1942⟩,⟨Z2686,Z6096,Z2686,Z2686⟩,⟨Z3527,Z6881,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R (R Z6957 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z4930 u76 76),(R Z7832 u122 122),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨Z2025,(R (R Z5616 u36 36) u100 100),Z2025,Z2025⟩,⟨(R u113 Z2739 113),Z6140,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3774,Z7105,(R u1 Z206 1)⟩,⟨(R Z1176 u88 88),(R Z5035 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2171,Z5737,Z2171,Z2171⟩,⟨(R u49 Z2917 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4156 u102 102),(R (R Z7495 u24 24) u88 88),(R Z404 u88 88)⟩,⟨Z1464,Z5181,Z1464,Z1464⟩,⟨Z2364,(R Z5812 u102 102),Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z6563,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z689,Z4731,Z7615,Z689⟩,⟨(R Z1787 u36 36),(R Z5366 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2544 49),(R Z5987 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3299 127),Z6744,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R Z6981 u122 122),(R u65 Z63 65)⟩,⟨(R Z965 u81 81),(R (R Z4951 u76 76) u86 86),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2052 u36 36),Z5652,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2778,Z6260,Z2778,Z2778⟩⟩,⟨⟨Z266,Z3830,Z7148,Z266⟩,⟨(R Z1287 u81 81),Z5062,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2236 u108 108),(R (R Z5761 u36 36) u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2987 u26 26),Z6416,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z459,Z4348,(R (R (R Z7513 u24 24) u88 88) u94 94),Z459⟩,⟨Z1508,Z5244,Z1508,Z1508⟩,⟨Z2393,Z5833,Z2393,Z2393⟩,⟨Z3217,Z6604,Z3217,Z3217⟩⟩,⟨⟨(R Z720 u94 94),Z4827,Z7649,(R Z720 u94 94)⟩,⟨Z1894,(R (R Z5386 u86 86) u102 102),Z1894,Z1894⟩,⟨(R u49 Z2610 49),Z6039,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3380,(R (R Z6799 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,Z7018,(R u1 Z104 1)⟩,⟨(R u82 Z1011 82),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2107,Z5694,Z2107,Z2107⟩,⟨(R u127 Z2837 127),Z6312,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3877,(R (R Z7318 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1387,(R Z5129 u102 102),Z1387,Z1387⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z5777 u36 36) u100 100),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3061 127),Z6464,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,(R (R Z4564 u36 36) u100 100),(R (R Z7539 u24 24) u88 88),Z512⟩,⟨Z1606,(R (R Z5274 u36 36) u100 100),Z1606,Z1606⟩,⟨Z2454,Z5857,Z2454,Z2454⟩,⟨(R u127 Z3250 127),Z6659,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4869 u102 102),(R Z7694 u94 94),(R u79 Z747 79)⟩,⟨Z1930,(R Z5416 u86 86),Z1930,Z1930⟩,⟨Z2658,Z6067,Z2658,Z2658⟩,⟨Z3458,(R Z6837 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3742,Z7080,(R Z163 u36 36)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R (R Z5016 u36 36) u76 76) u100 100),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2141,(R (R Z5715 u36 36) u100 100),Z2141,Z2141⟩,⟨(R Z2884 u24 24),(R (R (R Z6359 u24 24) u88 88) u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4056 u76 76),(R (R Z7409 u24 24) u88 88),(R Z374 u24 24)⟩,⟨Z1414,(R (R Z5152 u36 36) u100 100),Z1414,Z1414⟩,⟨Z2345,(R Z5795 u102 102),Z2345,Z2345⟩,⟨(R Z3119 u122 122),(R Z6512 u94 94),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u15 Z621 15),Z4636,(R (R (R Z7566 u24 24) u88 88) u122 122),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5326 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2518 49),Z5930,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),(R (R Z6717 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4904 u76 76),Z7752,(R u15 Z764 15)⟩,⟨Z1950,(R (R Z5472 u36 36) u100 100),Z1950,Z1950⟩,⟨Z2695,Z6110,Z2695,Z2695⟩,⟨Z3538,Z6889,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3598,Z6962,(R u65 Z28 65)⟩,⟨Z935,(R Z4936 u76 76),Z935,Z935⟩,⟨Z2030,(R Z5624 u102 102),Z2030,Z2030⟩,⟨Z2750,Z6148,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3797,Z7115,(R u65 Z226 65)⟩,⟨Z1181,(R Z5044 u76 76),Z1181,Z1181⟩,⟨(R (R Z2185 u108 108) u122 122),Z5749,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u49 Z2930 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4180,(R (R (R Z7500 u24 24) u88 88) u122 122),(R u1 Z415 1)⟩,⟨Z1471,Z5192,Z1471,Z1471⟩,⟨Z2369,(R Z5816 u102 102),Z2369,Z2369⟩,⟨Z3177,Z6572,Z3177,Z3177⟩⟩,⟨⟨Z695,(R (R (R Z4741 u36 36) u76 76) u100 100),Z7627,Z695⟩,⟨Z1808,(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2568 113),Z5996,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3318,(R (R Z6765 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3644,Z6993,(R u82 (R u65 Z67 65) 82)⟩,⟨Z970,(R (R (R Z4956 u36 36) u76 76) u100 100),Z970,Z970⟩,⟨Z2076,Z5659,Z2076,Z2076⟩,⟨(R Z2801 u86 86),Z6279,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z272,Z3843,Z7160,Z272⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5079 u86 86) u102 102),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2241,(R (R Z5765 u36 36) u100 100),Z2241,Z2241⟩,⟨(R Z2991 u26 26),Z6438,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z482 u26 26),Z4448,(R (R (R Z7518 u24 24) u88 88) u94 94),(R Z482 u26 26)⟩,⟨Z1515,Z5255,Z1515,Z1515⟩,⟨(R Z2398 u102 102),Z5839,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3227 u94 94),Z6619,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4849 u36 36) u100 100),Z7665,(R u15 Z726 15)⟩,⟨Z1912,(R Z5390 u86 86),Z1912,Z1912⟩,⟨(R u113 Z2623 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,(R Z6807 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3703,Z7032,(R u65 Z118 65)⟩,⟨Z1023,(R Z5001 u76 76),Z1023,Z1023⟩,⟨Z2115,Z5701,Z2115,Z2115⟩,⟨(R u127 Z2847 127),Z6326,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3881,(R Z7343 u94 94),(R u79 Z328 79)⟩,⟨Z1392,Z5137,Z1392,Z1392⟩,⟨Z2295,(R (R Z5781 u36 36) u100 100),Z2295,Z2295⟩,⟨Z3071,Z6472,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4576 u36 36) u100 100),(R (R (R Z7545 u24 24) u88 88) u122 122),(R u79 Z550 79)⟩,⟨(R Z1630 u24 24),(R Z5283 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2478,Z5861,Z2478,Z2478⟩,⟨(R u127 Z3254 127),Z6668,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4878,(R Z7710 u94 94),(R u79 Z751 79)⟩,⟨Z1934,Z5441,Z1934,Z1934⟩,⟨(R Z2670 u36 36),Z6075,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3465,Z6844,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3756,(R (R Z7085 u24 24) u88 88),(R Z167 u36 36)⟩,⟨Z1086,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1086,Z1086⟩,⟨(R u44 Z2147 44),(R Z5719 u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2891,(R (R Z6364 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R Z379 u24 24),(R (R (R Z4084 u36 36) u76 76) u100 100),Z7420,(R Z379 u24 24)⟩,⟨(R u90 Z1422 90),(R (R Z5156 u36 36) u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2350,(R Z5799 u102 102),Z2350,Z2350⟩,⟨(R (R Z3123 u108 108) u122 122),Z6535,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4652,(R Z7579 u94 94),(R u79 Z646 79)⟩,⟨(R Z1733 u36 36),(R (R Z5343 u86 86) u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2527 113),Z5960,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),Z6721,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4910 u76 76),Z7764,(R u15 Z768 15)⟩,⟨Z1989,(R (R Z5598 u36 36) u100 100),Z1989,Z1989⟩,⟨(R Z2699 u100 100),(R (R Z6116 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3555,(R (R Z6918 u24 24) u88 88),Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31746 ok31746)
