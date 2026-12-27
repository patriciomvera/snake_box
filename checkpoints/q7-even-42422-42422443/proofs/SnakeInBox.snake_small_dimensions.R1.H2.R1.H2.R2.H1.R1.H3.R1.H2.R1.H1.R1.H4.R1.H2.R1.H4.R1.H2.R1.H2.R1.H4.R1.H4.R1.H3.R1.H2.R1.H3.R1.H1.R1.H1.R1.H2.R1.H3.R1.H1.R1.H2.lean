import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s37742 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 882798990822244394) (lf 57349)) (node (lf 10805813393) (lf 105562780467216) (lf 10805813393) (lf 10805813393)) (node (lf 117661570236550) (lf 14630469716) (lf 117661570236550) (lf 117661570236550)) (node (lf 7047274535) (lf 120952453726216) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624369291) (lf 3424567) (lf 7969939303522319876164) (lf 13624369291)) (node (lf 11142112669538808283150) (lf 14362001432) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121509793849485) (lf 81370236092436) (lf 121509793849485) (lf 121509793849485)) (node (lf 110620845065368920025317422) (lf 9002839847275296391180) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013707411) (lf 3318163) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 688172) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 1062950674377728056) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980596) (lf 8117396136133673811988) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12550627467) (lf 864780749122306076) (lf 12550627467) (lf 12550627467)) (node (lf 12953542837) (lf 113262180548666) (lf 12953542837) (lf 12953542837)) (node (lf 68725718605909) (lf 91262015537160) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 909834881834975268) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1335435) (lf 3522833) (lf 828760193340211250) (lf 1335435)) (node (lf 6912663591) (lf 131951059927056) (lf 6912663591) (lf 6912663591)) (node (lf 14564270277) (lf 105012756471820) (lf 14564270277) (lf 14564270277)) (node (lf 7449976939) (lf 134148204068872) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479093899) (lf 3522881) (lf 111057654382666) (lf 112710479093899)) (node (lf 16174669969) (lf 7527172387765978988572) (lf 16174669969) (lf 16174669969)) (node (lf 12322920488879339945998) (lf 105015306240036) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 76972793921548) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 83418980840614172431630340) (lf 3309933) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 109962840309806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 1062960569982378058) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 7969939277134040809492) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230805) (lf 13422362691) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564735) (lf 12885590080) (lf 1564735) (lf 1564735)) (node (lf 138553297944780) (lf 909818389160312840) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249050861) (lf 990907372917112868) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 9002893914660080746552) (lf 13221666949)) (node (lf 7046750217) (lf 819754091852234776) (lf 7046750217) (lf 7046750217)) (node (lf 129207314768011) (lf 6375637000) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129722712109) (lf 828739301008506892) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5301723143) (lf 3490127) (lf 129749620686928) (lf 5301723143)) (node (lf 102816619585683) (lf 131951865233436) (lf 102816619585683) (lf 102816619585683)) (node (lf 12396576851988690042896) (lf 6980100132) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443662547) (lf 801722100888141844) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159251) (lf 3342709) (lf 12282159251) (lf 12282159251)) (node (lf 4362543157) (lf 9150449850652492824628) (lf 4362543157) (lf 4362543157)) (node (lf 12691900403601495457864) (lf 1098999263142838335) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905775325369) (lf 882796790993436708) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 270351) (lf 864770297587499024) (lf 270351) (lf 270351)) (node (lf 2105537) (lf 117661166649416) (lf 2105537) (lf 2105537)) (node (lf 876647) (lf 1062942977795899400) (lf 876647) (lf 876647)) (node (lf 909407) (lf 8707628905994274553894) (lf 909407) (lf 909407)))) (node (node (node (lf 1677860873) (lf 3326251) (lf 990893080071340088) (lf 1677860873)) (node (lf 129205167055019) (lf 12885426200) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551710733) (lf 134148203733000) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091621) (lf 6789167508031340363788) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44531361882121) (lf 3178841) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864341) (lf 12885426220) (lf 64325255864341) (lf 64325255864341)) (node (lf 133055538421906) (lf 990885382885965866) (lf 133055538421906) (lf 133055538421906)) (node (lf 112434676557187077582389300) (lf 9002758786880050085908) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 84628054252196339615170568) (lf 3506557) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1116998273120780468) (lf 102266795671606) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 121510733439179) (lf 1062926485121237000) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332443) (lf 1098971775351734308) (lf 8255332443) (lf 8255332443))) (node (node (lf 1269903) (lf 9664036880) (lf 1269903) (lf 1269903)) (node (lf 125907840311429) (lf 119860458373196) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315726437) (lf 1062950674377408520) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 91266445082662) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 990885382684540970) (lf 155655)) (node (lf 303139) (lf 109960827043856) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 1135039055815114836) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 990907372917112840) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957888523) (lf 3359035) (lf 8117540277710028996676) (lf 24740957888523)) (node (lf 11745452199) (lf 16912449560) (lf 11745452199) (lf 11745452199)) (node (lf 130305886822541) (lf 882786897200971796) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 8117450174931155845132) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 3228003) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 14362001452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672045589) (lf 972885278027612228) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147495) (lf 7748515297854340235284) (lf 8121147495) (lf 8121147495))) (node (node (lf 1286173) (lf 11678277678) (lf 1286173) (lf 1286173)) (node (lf 16980074677) (lf 117660227125306) (lf 16980074677) (lf 16980074677)) (node (lf 68725718605853) (lf 107756703219720) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227553884) (lf 107759119400996) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 872488965) (lf 3326229) (lf 9002893911361545863218) (lf 872488965)) (node (lf 127005875364007) (lf 864776894657298456) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 105015709261880) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181262891) (lf 6789068428839538032652) (lf 7181262891) (lf 7181262891))) (node (node (lf 112710479093893) (lf 3227973) (lf 8707854105766852788298) (lf 112710479093893)) (node (lf 16107552912) (lf 109961632350236) (lf 16107552912) (lf 16107552912)) (node (lf 1071978770998050958) (lf 111063492804644) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132188991568) (lf 945832894541742092) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 99516339626117) (lf 3375473) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 1135002771931168814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 972892974609006674) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077785) (lf 8117540251321749930004) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 88521223348365) (lf 117653516222531) (lf 88521223348365) (lf 88521223348365)) (node (lf 516143) (lf 119859653066816) (lf 516143) (lf 516143)) (node (lf 1135028616763637916) (lf 990883183660941320) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 16980549853) (lf 118754235842596) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1543577607) (lf 3178789) (lf 945857082321141816) (lf 1543577607)) (node (lf 7046897673) (lf 963869282075574296) (lf 7046897673) (lf 7046897673)) (node (lf 1053962173263995018) (lf 107758515421192) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 68727060930637) (lf 945832893064970252) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745239183) (lf 3260753) (lf 9002984000946279481426) (lf 11745239183)) (node (lf 8929043885775664726162) (lf 864790088797028396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 50033618231379) (lf 129749620613156) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 81369229459476) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429905047) (lf 3424633) (lf 14429905047) (lf 14429905047)) (node (lf 8120639541) (lf 8855337974269622157364) (lf 8120639541) (lf 8120639541)) (node (lf 14564376776) (lf 134155384815720) (lf 14564376776) (lf 14564376776)) (node (lf 141303956054201) (lf 990883183660941348) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 778267) (lf 1116971880478343184) (lf 778267) (lf 778267)) (node (lf 614467) (lf 136352864600136) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 97861903990792) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 828753596270444582) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1138699) (lf 3506477) (lf 1098979471933636664) (lf 1138699)) (node (lf 1053937981793255562) (lf 109956800512024) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59929625501773) (lf 76972189581324) (lf 59929625501773) (lf 59929625501773)) (node (lf 9298240007368016167116) (lf 8117333081340843999244) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10035389081661512728584) (lf 3293529) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11363716797751741415444) (lf 109956800512044) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 64327403610195) (lf 882803389875388466) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676557187076642734132) (lf 765693307493105684) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1946378259) (lf 3408255) (lf 1946378259) (lf 1946378259)) (node (lf 1531963) (lf 927841584434233398) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 765693303332175880) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 972875381952888868) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564823) (lf 7084360451406527102992) (lf 1564823) (lf 1564823)) (node (lf 125357748953220) (lf 9150666036628746534988) (lf 125357748953220) (lf 125357748953220)) (node (lf 7852630117) (lf 972885277557686280) (lf 7852630117) (lf 7852630117)) (node (lf 8658067521) (lf 990883184466690086) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 945849387216158762) (lf 1106053)) (node (lf 1368227) (lf 8855355968876922372112) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 138552827412566) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274569) (lf 990910671452045320) (lf 7047274569) (lf 7047274569))) (node (node (lf 24740957888517) (lf 3506491) (lf 8707854102468317904964) (lf 24740957888517)) (node (lf 16040452263) (lf 85767544471580) (lf 16040452263) (lf 16040452263)) (node (lf 1062962225558880396) (lf 990873288258060308) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911023) (lf 909804095912099852) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 3178857) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 16912449580) (lf 135802102669491) (lf 135802102669491)) (node (lf 12617996333166656897046) (lf 122608700686404) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 16712130803) (lf 9002893894868871446548) (lf 16712130803) (lf 16712130803))) (node (node (lf 10477894764999764770828) (lf 918836589504331834) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16980123805) (lf 109964048269376) (lf 16980123805) (lf 16980123805)) (node (lf 68725718491165) (lf 118753161674760) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599029) (lf 111057654333476) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 1098976173398556722) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1080949679992307736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 12818645087) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726059) (lf 7969660049559096819724) (lf 15906726059) (lf 15906726059))) (node (node (lf 918820095555379338) (lf 3424585) (lf 1062964968028782672) (lf 918820095555379338)) (node (lf 32439284441139) (lf 112160655638556) (lf 32439284441139) (lf 32439284441139)) (node (lf 62127843434569) (lf 6375997476) (lf 62127843434569) (lf 62127843434569)) (node (lf 1990771) (lf 990868890815528972) (lf 1990771) (lf 1990771))) (node (node (lf 98966046916740) (lf 3482023) (lf 98966046916740) (lf 98966046916740)) (node (lf 31339772813337) (lf 100067638165556) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603545) (lf 1062964968028889170) (lf 48934106603545) (lf 48934106603545)) (node (lf 113643749955258445950943320) (lf 990873288862040084) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14832378013) (lf 14362632278) (lf 14832378013) (lf 14832378013)) (node (lf 1564847) (lf 9150666030031676768320) (lf 1564847) (lf 1564847)) (node (lf 778327) (lf 828755793682972680) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 1062970465587003428) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 1062950674377605176) (lf 11208351879)) (node (lf 1333122668064702472) (lf 1135006070465789976) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 51132727140427) (lf 118753161895944) (lf 51132727140427) (lf 51132727140427)) (node (lf 110016824881924623630630988) (lf 1062926485121433612) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11745222791) (lf 3195219) (lf 1098993765584797778) (lf 11745222791)) (node (lf 31339638579237) (lf 12080021548) (lf 31339638579237) (lf 31339638579237)) (node (lf 102158438020455122562727954) (lf 882796792805621798) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 81370840072212) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 3539321) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023577) (lf 12080283700) (lf 66524816023577) (lf 66524816023577)) (node (lf 16644776136) (lf 765688905285599240) (lf 16644776136) (lf 16644776136)) (node (lf 1121531563521802424) (lf 801734195516096548) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 778255) (lf 702640712344371216) (lf 778255) (lf 778255)) (node (lf 97926681115943860034904130) (lf 963882476215369804) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 1098976173398310920) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 9002839861568947552294) (lf 2056431) (lf 2056431)))) (node (node (node (lf 5033517067) (lf 3506479) (lf 909834883848290372) (lf 5033517067)) (node (lf 59926403964965) (lf 1135017065582231576) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132458639373) (lf 909804096918732812) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135037413930598604) (lf 801717706465624076) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 87970662170764) (lf 3490139) (lf 87970662170764) (lf 87970662170764)) (node (lf 12148170901) (lf 1117002666804314156) (lf 12148170901) (lf 12148170901)) (node (lf 51132995624981) (lf 1062947375842844722) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028069) (lf 801722102901522452) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3959644171) (lf 10939924496) (lf 3959644171) (lf 3959644171)) (node (lf 11585104751532957843482) (lf 119858981978166) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138003407790235) (lf 909808493555515400) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 1098976173398310948) (lf 16846250203) (lf 16846250203))) (node (node (lf 8191210140627507527822) (lf 98965710602256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893181575) (lf 1135020364117213262) (lf 13893181575) (lf 13893181575)) (node (lf 7852564517) (lf 1098986069003108360) (lf 7852564517) (lf 7852564517)) (node (lf 17249050873) (lf 7231952432688632627242) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 9003001993354556440618) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 9664364560) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852041) (lf 136355548954736) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584161865) (lf 120953259130888) (lf 7584161865) (lf 7584161865))) (node (node (lf 81000834017453136196747268) (lf 3408193) (lf 9003074065242245660740) (lf 81000834017453136196747268)) (node (lf 131403384938639) (lf 8855247889082935050268) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 105014500835364) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 8707773006888699510796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801187861) (lf 3178861) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 100067235512366) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415315) (lf 990902975072010314) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 990873288056635412) (lf 16577880279) (lf 16577880279))) (node (node (lf 10478164980977407000588) (lf 1135012670153392192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1135012671697354908) (lf 9298077853035035983936) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 139103053766861) (lf 134148203511816) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304224719085) (lf 120952453726244) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630683653) (lf 3473693) (lf 7748515317645549535288) (lf 4630683653)) (node (lf 2617548809) (lf 112155286667288) (lf 2617548809) (lf 2617548809)) (node (lf 120410282221707) (lf 105013292728328) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846250155) (lf 9002677717688710758412) (lf 16846250155) (lf 16846250155))) (node (node (lf 3154255887) (lf 3260747) (lf 1098997064119550032) (lf 3154255887)) (node (lf 102816619602099) (lf 1080949679992766492) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535388905489) (lf 118753631862820) (lf 44535388905489) (lf 44535388905489)) (node (lf 7718199347) (lf 1098955282677825548) (lf 7718199347) (lf 7718199347))) (node (node (lf 3691192343) (lf 3178869) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023607) (lf 7527136372163099492404) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426865737) (lf 1062968266563772504) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643749955258445145505848) (lf 9003074038853966594068) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14832345229) (lf 16912769148) (lf 14832345229) (lf 14832345229)) (node (lf 11806492703664705568800) (lf 9298077857433082495048) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1827023) (lf 945849385739436040) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 1099008059235991588) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1368199) (lf 3162411) (lf 8707809059874974351416) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 12482723864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710789) (lf 12818645000) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623227781164) (lf 7231871351402665394188) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1187857) (lf 3342675) (lf 1062968266563846232) (lf 1187857)) (node (lf 64324987412517) (lf 12482723884) (lf 64324987412517) (lf 64324987412517)) (node (lf 133605092909203) (lf 1062940778773078054) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528305913909) (lf 6789149498030877360148) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 48932092846089) (lf 3391869) (lf 48932092846089) (lf 48932092846089)) (node (lf 136902151184567) (lf 119858847760436) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961290) (lf 76971182751752) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615731) (lf 93463857414180) (lf 8389615731) (lf 8389615731))) (node (node (lf 1319055) (lf 864770297587662864) (lf 1319055) (lf 1319055)) (node (lf 97926681115943859833552900) (lf 1117004865827668044) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 945857082320945160) (lf 1925283) (lf 1925283)) (node (lf 2023615) (lf 8117450189224807006246) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13624254603) (lf 3375413) (lf 990899676335702084) (lf 13624254603)) (node (lf 1351139264859291660) (lf 13825064984) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 121509793849541) (lf 76972794044428) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211023) (lf 7969822179145682452492) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570207763) (lf 3244381) (lf 5570207763) (lf 5570207763)) (node (lf 16443187381) (lf 1117004865827602476) (lf 16443187381) (lf 16443187381)) (node (lf 51133264076869) (lf 972878680957845560) (lf 51133264076869) (lf 51133264076869)) (node (lf 1135043461982863588) (lf 7231952420594004721684) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12550643867) (lf 119857706909720) (lf 12550643867) (lf 12550643867)) (node (lf 12550758555) (lf 105565599039546) (lf 12550758555) (lf 12550758555)) (node (lf 9224371956933029609626) (lf 990873288056143880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 990893079265738788) (lf 2072701) (lf 2072701))) (node (node (lf 4362346525) (lf 100065222246416) (lf 4362346525) (lf 4362346525)) (node (lf 15503909071) (lf 131955220676686) (lf 15503909071) (lf 15503909071)) (node (lf 16443547845) (lf 1062960569982205960) (lf 16443547845) (lf 16443547845)) (node (lf 17249018049) (lf 8117396148228301717546) (lf 17249018049) (lf 17249018049)))))) (node (node (node (node (node (lf 90117) (lf 3227907) (lf 882798992432857130) (lf 90117)) (node (lf 12953329821) (lf 9150449830861283524624) (lf 12953329821) (lf 12953329821)) (node (lf 126457663258758) (lf 16107044948) (lf 126457663258758) (lf 126457663258758)) (node (lf 1958119) (lf 6979977224) (lf 1958119) (lf 1958119))) (node (node (lf 13624500363) (lf 3473719) (lf 8117513256112264724548) (lf 13624500363)) (node (lf 11142328850567594852390) (lf 14630469656) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871693) (lf 122605478903828) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194347) (lf 7453367388276404027404) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 131948912214060) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327403610133) (lf 1098979471933300792) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135043461982748852) (lf 828743702276407316) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14698111115) (lf 10940022812) (lf 14698111115) (lf 14698111115)) (node (lf 12953542813) (lf 981886979388637242) (lf 12953542813) (lf 12953542813)) (node (lf 51133398294557) (lf 93461307228168) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 107757508788260) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1335443) (lf 3178773) (lf 8117396152626348228658) (lf 1335443)) (node (lf 56628003266567) (lf 136349106503696) (lf 56628003266567) (lf 56628003266567)) (node (lf 14497161412) (lf 105013293342740) (lf 14497161412) (lf 14497161412)) (node (lf 8255283307) (lf 1099008059235991560) (lf 8255283307) (lf 8255283307))) (node (node (lf 86321394720901) (lf 3547567) (lf 1062960569982255178) (lf 86321394720901)) (node (lf 16174817425) (lf 7600959364060951412764) (lf 16174817425) (lf 16174817425)) (node (lf 16040714443) (lf 105015708942372) (lf 16040714443) (lf 16040714443)) (node (lf 13577312605488510992464) (lf 1062926485121794060) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83418980840616371454885892) (lf 3342701) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651925158) (lf 113261375242286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577650899) (lf 12818645072) (lf 16577650899) (lf 16577650899)) (node (lf 9150697582724241866934) (lf 8117513229723985657876) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361549) (lf 13691543628) (lf 10537361549) (lf 10537361549)) (node (lf 532543) (lf 1116998268757901376) (lf 532543) (lf 532543)) (node (lf 121510666272924) (lf 91264834125832) (lf 121510666272924) (lf 121510666272924)) (node (lf 17249050845) (lf 115455700910116) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 107762072780933) (lf 3473695) (lf 8117477220718175928376) (lf 107762072780933)) (node (lf 3825508361) (lf 864790088797028376) (lf 3825508361) (lf 3825508361)) (node (lf 1053962173398221003) (lf 14965571592) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68726792478797) (lf 882782497342259212) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5301985295) (lf 3178833) (lf 134148204068944) (lf 5301985295)) (node (lf 133603213631667) (lf 136349911810076) (lf 133603213631667) (lf 133603213631667)) (node (lf 101553901283135817486237712) (lf 14966128676) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16443662515) (lf 828743699055018004) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642899) (lf 3252619) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542169) (lf 7527172400960118521908) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691900403601495359512) (lf 129749620686943) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956283609) (lf 909818389160312868) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 778273) (lf 918813493921251344) (lf 778273) (lf 778273)) (node (lf 12953526433) (lf 119860189937736) (lf 12953526433) (lf 12953526433)) (node (lf 942183) (lf 1098971775351734280) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 801732000116785190) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 40133852274697) (lf 3375405) (lf 8707854095871248138296) (lf 40133852274697)) (node (lf 129204361715851) (lf 1080969471201902616) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132727140421) (lf 134148203995144) (lf 51132727140421) (lf 51132727140421)) (node (lf 132507057823949) (lf 7231889365801174908940) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10035172900632860393480) (lf 3211609) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64324987297813) (lf 1080969471201902636) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089990970954113170) (lf 93465468461098) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 112434676557187077582258228) (lf 6789167512429386874900) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 84628054252200188107210760) (lf 3539325) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 136351858475188) (lf 105565330604086) (lf 136351858475188) (lf 136351858475188)) (node (lf 138003542139091) (lf 1098955282677071880) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 828760191729549348) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564827) (lf 1116971880478507024) (lf 1564827) (lf 1564827)) (node (lf 125358017413317) (lf 131955086458956) (lf 125358017413317) (lf 125358017413317)) (node (lf 7852597349) (lf 1098979471933243400) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 945847188192903206) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 155659) (lf 3326211) (lf 93465468338218) (lf 155659)) (node (lf 319523) (lf 9150485859658302554128) (lf 319523) (lf 319523)) (node (lf 48933703852101) (lf 119861129461846) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892519) (lf 115455700910088) (lf 1892519) (lf 1892519))) (node (node (lf 24740957921293) (lf 3391803) (lf 972885278631592004) (lf 24740957921293)) (node (lf 11745452175) (lf 1117024657037197336) (lf 11745452175) (lf 11745452175)) (node (lf 130306960629901) (lf 909808494965243924) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943823) (lf 882782499758440460) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161240211) (lf 3260771) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 14630469676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 990899676537126980) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 7969876226739257507860) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944730714125) (lf 12080930868) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980074653) (lf 119859250413626) (lf 16980074653) (lf 16980074653)) (node (lf 68725718556749) (lf 111055640756232) (lf 68725718556749) (lf 68725718556749)) (node (lf 14020088513050675347548) (lf 1062957271447273508) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1409359877) (lf 3375385) (lf 972875381953134642) (lf 1409359877)) (node (lf 127005338427527) (lf 900805692213133336) (lf 127005338427527) (lf 127005338427527)) (node (lf 99740291179273090748661770) (lf 107764958093380) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 7231790286609372577804) (lf 16040960235) (lf 16040960235))) (node (node (lf 702640716170477700) (lf 3260741) (lf 1098989367538286666) (lf 702640716170477700)) (node (lf 131954281660560) (lf 7600977378459460927516) (lf 131954281660560) (lf 131954281660560)) (node (lf 44535523156041) (lf 111057050353700) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194349) (lf 9002956940865608237068) (lf 16175194349) (lf 16175194349))) (node (node (lf 810733704834072708) (lf 3408241) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 7084369478396991160372) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 990907373118521426) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 972858890352525332) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805813397) (lf 1335380) (lf 10805813397) (lf 10805813397)) (node (lf 1581247) (lf 131954281152576) (lf 1581247) (lf 1581247)) (node (lf 138553297830044) (lf 91266444738568) (lf 138553297830044) (lf 138553297830044)) (node (lf 16980484317) (lf 1062968266563715108) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 2617319431) (lf 3227941) (lf 972878680488017976) (lf 2617319431)) (node (lf 1333096278577676296) (lf 12080021528) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 1053962173398212746) (lf 111057050353672) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 68727060930605) (lf 972854491231846412) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892722831) (lf 3293521) (lf 990907373722501202) (lf 13892722831)) (node (lf 8929061900174174208146) (lf 900818886352863276) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102158438020456222141603906) (lf 134153237332004) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 945837291111481364) (lf 16846315699) (lf 16846315699))) (node (node (lf 963870385950048390) (lf 3449251) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279119897) (lf 918833285667848244) (lf 66524279119897) (lf 66524279119897)) (node (lf 16644776150) (lf 666609712007053320) (lf 16644776150) (lf 16644776150)) (node (lf 1153058410315284696) (lf 91266444738596) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 188431) (lf 6641530507245635469328) (lf 188431) (lf 188431)) (node (lf 680003) (lf 138551887888456) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 972875381952888840) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 7969822193439333613606) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2885787659) (lf 3359023) (lf 9003074058645175894072) (lf 2885787659)) (node (lf 1053944578863022218) (lf 13422362648) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132727140365) (lf 747674510333100044) (lf 51132727140365) (lf 51132727140365)) (node (lf 1135039063399416036) (lf 765688909446594572) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10035389081661512712200) (lf 3359067) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12416622771) (lf 981894675969933356) (lf 12416622771) (lf 12416622771)) (node (lf 48933972369429) (lf 972875382422962226) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104933028083) (lf 8707628896098669903892) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3959660571) (lf 3506559) (lf 3959660571) (lf 3959660571)) (node (lf 32439015923739) (lf 113261912113206) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407855819) (lf 801722100888010760) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 990889780730806308) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826967) (lf 7379508356586416799760) (lf 1826967) (lf 1826967)) (node (lf 125358017388676) (lf 9298276018015710412876) (lf 125358017388676) (lf 125358017388676)) (node (lf 7315693637) (lf 990899676335603720) (lf 7315693637) (lf 7315693637)) (node (lf 8658034801) (lf 1062940778773151782) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 8707836073776157229098) (lf 1138821)) (node (lf 1400995) (lf 9150503874056812068880) (lf 1400995) (lf 1400995)) (node (lf 48933166948361) (lf 131956025983066) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642341) (lf 118754235842568) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217805837) (lf 3522875) (lf 9003002007648207601732) (lf 42334217805837)) (node (lf 16040452239) (lf 10469343260) (lf 16040452239) (lf 16040452239)) (node (lf 1062970472097464460) (lf 81370840555540) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040714415) (lf 7969903243938975268876) (lf 16040714415) (lf 16040714415))) (node (node (lf 29139004497941) (lf 3211625) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 1117024657037197356) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 1062957271447494724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 909808495569223700) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127537679366701088780) (lf 12483584058) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980025501) (lf 918839882737614912) (lf 16980025501) (lf 16980025501)) (node (lf 12839492372788973043788) (lf 120952453365768) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 139105067180253) (lf 1098989367538040868) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2483134469) (lf 3375389) (lf 1098976173398753330) (lf 2483134469)) (node (lf 1035927981061849222) (lf 98959536521240) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509478091) (lf 129755190755423) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943819) (lf 8117234002149041668108) (lf 16040943819) (lf 16040943819))) (node (node (lf 918820095354028164) (lf 3162443) (lf 1098993765584617552) (lf 918820095354028164)) (node (lf 92487031319406406334308386) (lf 113260167282716) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 44535523123217) (lf 115461539381284) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679251) (lf 8707854071681992327180) (lf 7852679251) (lf 7852679251))) (node (node (lf 810733704834072708) (lf 3506545) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279136309) (lf 9150404814656219037748) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882121) (lf 990910671653404760) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950943288) (lf 9003001981259928535060) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537312397) (lf 1117010366271782998) (lf 10537312397) (lf 10537312397)) (node (lf 1581121) (lf 918844280784126024) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 882798990016725000) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 1098999263142838308) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1171591) (lf 3211559) (lf 1098979471933440056) (lf 1171591)) (node (lf 1400875) (lf 864791188308672536) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 118753631862792) (lf 59928820162635) (lf 59928820162635)) (node (lf 110016382146554406048989228) (lf 1098955282677268492) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13892706439) (lf 3227987) (lf 990910672257384536) (lf 13892706439)) (node (lf 31339638579221) (lf 100061195714604) (lf 31339638579221) (lf 31339638579221)) (node (lf 102158438020456222074355730) (lf 945847187588923430) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329415253) (lf 1062930883167944724) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 48929945329673) (lf 3187075) (lf 48929945329673) (lf 48929945329673)) (node (lf 8120639513) (lf 1080962874132299828) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 828739301008310280) (lf 1794139) (lf 1794139)) (node (lf 1153058410315055288) (lf 828755793682972708) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 86441664369572614215221262) (lf 85771570872336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926090784102505085681668) (lf 981896874993287244) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 882806686598234120) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 7453367402570055188518) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9597722763) (lf 3162419) (lf 8707773037675025088580) (lf 9597722763)) (node (lf 59926403964941) (lf 112155823800344) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 945832893937762316) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399366860) (lf 7231952416195958210572) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1204243) (lf 3539291) (lf 1204243) (lf 1204243)) (node (lf 16443154611) (lf 1135017065582231596) (lf 16443154611) (lf 16443154611)) (node (lf 64327135158341) (lf 882806688410271800) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028021) (lf 8117369114535909539860) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6107389979) (lf 89620666875928) (lf 6107389979) (lf 6107389979)) (node (lf 12550824107) (lf 131953610063926) (lf 12550824107) (lf 12550824107)) (node (lf 9224371956933029675210) (lf 81369229328392) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 882806686598234148) (lf 16846250171) (lf 16846250171))) (node (node (lf 1318945) (lf 8855247882485865283600) (lf 1318945) (lf 1318945)) (node (lf 15503909065) (lf 8043744299713359953998) (lf 15503909065) (lf 15503909065)) (node (lf 6778560549) (lf 111056043720712) (lf 6778560549) (lf 6778560549)) (node (lf 17249050865) (lf 7453313361573549899818) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1204359) (lf 3440913) (lf 1062942977796407338) (lf 1204359)) (node (lf 1368103) (lf 1134986279256752144) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 138554572243056) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032777) (lf 1062970465587003400) (lf 8121032777) (lf 8121032777))) (node (node (lf 81000834017453136398098436) (lf 3440961) (lf 945866977925791818) (lf 81000834017453136398098436)) (node (lf 8781505959233624260750) (lf 102265050841116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806795) (lf 122606686879780) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129856946257) (lf 945832893065330700) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 83417800140907063963435012) (lf 3195245) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135801968418983) (lf 102266258800686) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748119) (lf 111063493050442) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 81370840432660) (lf 16577880247) (lf 16577880247))) (node (node (lf 10478164982626875768844) (lf 918844280247222307) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 138551351525532) (lf 113262583201856) (lf 138551351525532) (lf 138551351525532)) (node (lf 121510733389981) (lf 765703198936973320) (lf 121510733389981) (lf 121510733389981)) (node (lf 141304224719069) (lf 6979977252) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 8117450199120411656248) (lf 4630814725)) (node (lf 7046750245) (lf 5637505048) (lf 7046750245) (lf 7046750245)) (node (lf 129207314800843) (lf 81370235961352) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 747674506507878412) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301739535) (lf 3293515) (lf 120953259130960) (lf 5301739535)) (node (lf 100617462112403) (lf 117658213859356) (lf 100617462112403) (lf 100617462112403)) (node (lf 62127843418129) (lf 120959097602084) (lf 62127843418129) (lf 62127843418129)) (node (lf 111830139851395719213236274) (lf 9003074034455920082956) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5838675991) (lf 3195253) (lf 5838675991) (lf 5838675991)) (node (lf 3825655833) (lf 864790090139303988) (lf 3825655833) (lf 3825655833)) (node (lf 48933972287513) (lf 120953259155548) (lf 48933972287513) (lf 48933972287513)) (node (lf 113643749955257345633878072) (lf 765703198936973348) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8117288054694580748428) (lf 702640708586242064) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1441222253865320480) (lf 113263120072776) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 843877) (lf 972870983906312200) (lf 843877) (lf 843877)) (node (lf 1007711) (lf 6789167522324991524902) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1140924423) (lf 3244331) (lf 9002956965054864048184) (lf 1140924423)) (node (lf 90068884532266470469812234) (lf 900825483422728216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 42336231399437) (lf 6980100104) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 8117315066942334484492) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9346855575561) (lf 3359063) (lf 1062970465587101788) (lf 9346855575561)) (node (lf 64324987412501) (lf 900825483422728236) (lf 64324987412501) (lf 64324987412501)) (node (lf 133055538446547) (lf 882798991828877354) (lf 133055538446547) (lf 133055538446547)) (node (lf 68727329300565) (lf 7231871355800711905300) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 84626873552489231146975240) (lf 3416479) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136902151184565) (lf 131953475846196) (lf 136902151184565) (lf 136902151184565)) (node (lf 104575551798932480008470554) (lf 945832893064773640) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615723) (lf 972870983906312228) (lf 8389615723) (lf 8389615723))) (node (node (lf 1564833) (lf 900799095143497744) (lf 1564833) (lf 1564833)) (node (lf 125907840344261) (lf 1135019264605585484) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 972878680487821320) (lf 1990819) (lf 1990819)) (node (lf 1958111) (lf 882796793409601574) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11476787339) (lf 3391797) (lf 107759119499332) (lf 11476787339)) (node (lf 1351139264859242508) (lf 1117005965339246616) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 130305886871749) (lf 122604942589964) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584210991) (lf 8117396131735627300876) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570453523) (lf 3277149) (lf 5570453523) (lf 5570453523)) (node (lf 134702591025301) (lf 1135019264605519916) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327672078421) (lf 105015709335608) (lf 64327672078421) (lf 64327672078421)) (node (lf 9298276040563618513076) (lf 7453313349478921994260) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14698127515) (lf 1335320) (lf 14698127515) (lf 14698127515)) (node (lf 16845856939) (lf 7527172404258653405242) (lf 16845856939) (lf 16845856939)) (node (lf 9224371956382669815962) (lf 81370839941128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 101162049536036) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 2214797329) (lf 837748701165731856) (lf 2214797329) (lf 2214797329)) (node (lf 14430101639) (lf 136353267253326) (lf 14430101639) (lf 14430101639)) (node (lf 134156258156740) (lf 1098989367538040840) (lf 134156258156740) (lf 134156258156740)) (node (lf 17248952513) (lf 828755796904312874) (lf 17248952513) (lf 17248952513)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 8707746001783609655338) (lf 155653)) (node (lf 12953329809) (lf 7527172381168909221904) (lf 12953329809) (lf 12953329809)) (node (lf 126458200129670) (lf 16643981396) (lf 126458200129670) (lf 126458200129670)) (node (lf 16040911015) (lf 129749620490248) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3506487) (lf 945863680867319876) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 16107044888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960629957) (lf 765693306889125908) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194343) (lf 882782498147827724) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 3162467) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258023) (lf 136347495596076) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672045637) (lf 909834883244310596) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 8707691946493453205524) (lf 2023543) (lf 2023543))) (node (node (lf 14698373275) (lf 1335340) (lf 14698373275) (lf 14698373275)) (node (lf 16980123835) (lf 12482936890) (lf 16980123835) (lf 16980123835)) (node (lf 68725718605901) (lf 97859890610184) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020102025499227619436) (lf 945863679390810148) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 729663413244969092) (lf 3277077) (lf 828760194950823986) (lf 729663413244969092)) (node (lf 88859811120685952352403462) (lf 138548129792016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 12818571300) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 666609713080860684) (lf 7315742795) (lf 7315742795))) (node (node (lf 112709673787525) (lf 3178821) (lf 8707836091368343273546) (lf 112709673787525)) (node (lf 12886327440) (lf 900805693018800156) (lf 12886327440) (lf 12886327440)) (node (lf 13893197967) (lf 107764957872164) (lf 13893197967) (lf 13893197967)) (node (lf 13577380161132323242064) (lf 1098955282677628940) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 83418980840616371656237060) (lf 3211631) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653869361651925142) (lf 981880382318870574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134423) (lf 6980100176) (lf 14430134423) (lf 14430134423)) (node (lf 2039929) (lf 945837292588253204) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230797) (lf 13825761358) (lf 121506572230797) (lf 121506572230797)) (node (lf 516155) (lf 1135012667535818816) (lf 516155) (lf 516155)) (node (lf 138553297944732) (lf 945847186716147720) (lf 138553297944732) (lf 138553297944732)) (node (lf 139104664527069) (lf 1062964968028782628) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1105927) (lf 3490079) (lf 909828286778523704) (lf 1105927)) (node (lf 7046897701) (lf 900818886352863256) (lf 7046897701) (lf 7046897701)) (node (lf 981897982156300426) (lf 105014500835336) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 68726792478765) (lf 909804095509135372) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731956875) (lf 3211601) (lf 1099008059235991632) (lf 9731956875)) (node (lf 6863008549520194945170) (lf 138548935098396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12396716465226540187664) (lf 129749620351012) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577880275) (lf 882786895388770324) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159239) (lf 3375481) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023605) (lf 900818887158333492) (lf 66524816023605) (lf 66524816023605)) (node (lf 136903762043081) (lf 129757338239080) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956283577) (lf 91264834125860) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 221207) (lf 79170474541072) (lf 221207) (lf 221207)) (node (lf 17248559289) (lf 8855419050058031251528) (lf 17248559289) (lf 17248559289)) (node (lf 942187) (lf 828760191729549320) (lf 942187) (lf 942187)) (node (lf 2105595) (lf 7231952430489609371686) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4899086345) (lf 3391789) (lf 9003002001051137835064) (lf 4899086345)) (node (lf 837765199679471754) (lf 1116998268757737496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928820162629) (lf 666609717040283660) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 765688907835981836) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10035389073414974177288) (lf 3227993) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11363716797751741530148) (lf 1116998268757737516) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 51133264076883) (lf 122606955855914) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434528969722038816768052) (lf 765693305882492948) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 84628054252200188107194376) (lf 3359103) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 136352328261814) (lf 9150449851752004452406) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733439131) (lf 81366276538376) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 882803388063301668) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826971) (lf 95667175669776) (lf 1826971) (lf 1826971)) (node (lf 112163609419908) (lf 136353133035596) (lf 112163609419908) (lf 112163609419908)) (node (lf 7047258181) (lf 107757508788232) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 9002956955159259398182) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 1062942977796210730) (lf 286739)) (node (lf 352291) (lf 918813494458548240) (lf 352291) (lf 352291)) (node (lf 57729796874309) (lf 131955757547606) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161895) (lf 1062964968028782600) (lf 7584161895) (lf 7584161895))) (node (node (lf 42333143965709) (lf 3440955) (lf 9002983993249698086980) (lf 42333143965709)) (node (lf 16040452267) (lf 810733698323677212) (lf 16040452267) (lf 16040452267)) (node (lf 1062970472097464516) (lf 945837291984273428) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943791) (lf 8707745985290935238668) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161436819) (lf 3309923) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 16107044908) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 107764958167108) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 8117450179329202356244) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 963870386754863158) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953493661) (lf 131953878499386) (lf 12953493661) (lf 12953493661)) (node (lf 51132995575837) (lf 5369004040) (lf 51132995575837) (lf 51132995575837)) (node (lf 14020102025498824900700) (lf 1098986069003108388) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 97863514849330) (lf 2483101701)) (node (lf 819750800901554310) (lf 918820090991050776) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233316286277107722) (lf 120959097626716) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846266603) (lf 666609716033650700) (lf 16846266603) (lf 16846266603))) (node (node (lf 7526974222789667537028) (lf 3293509) (lf 990907372917112912) (lf 7526974222789667537028)) (node (lf 16107700368) (lf 918820091528314908) (lf 16107700368) (lf 16107700368)) (node (lf 62127843434573) (lf 5369225252) (lf 62127843434573) (lf 62127843434573)) (node (lf 17248952557) (lf 972854492306014220) (lf 17248952557) (lf 17248952557))) (node (node (lf 85771907383428) (lf 3441009) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558581) (lf 7379517383576880857140) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 115455701016658) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528305946681) (lf 8707836061681529323540) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121506840682645) (lf 688195) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564859) (lf 136352327729216) (lf 1564859) (lf 1564859)) (node (lf 1826911) (lf 1062940778772611080) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 1098997064119549988) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617368583) (lf 3260709) (lf 990893079265935416) (lf 2617368583)) (node (lf 1333122668064718884) (lf 1080962874132037656) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 1679437) (lf 6375997448) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 990868890009763852) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745222795) (lf 3342673) (lf 9003002015344788996178) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 918833285130780716) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102157552558725185994768402) (lf 134148203995172) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 972858889278357524) (lf 16309182643) (lf 16309182643))) (node (node (lf 13745439023113) (lf 3473785) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543129) (lf 112162266251316) (lf 4362543129) (lf 4362543129)) (node (lf 136354006221000) (lf 76968229961736) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153058410315284664) (lf 1062940778772611108) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 778263) (lf 7084252365015470014480) (lf 778263) (lf 778263)) (node (lf 1613893) (lf 9298239987019668127816) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 990889780730806280) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 828753597881057318) (lf 2105535) (lf 2105535)))) (node (node (node (lf 5033271307) (lf 3408175) (lf 909834882237677636) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 1080973869248479256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928820162573) (lf 765688908842614796) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994218402152652) (lf 9002776796880513089548) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731956877) (lf 3391835) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 13422362668) (lf 101716973740181) (lf 101716973740181)) (node (lf 51132995625029) (lf 97863514972210) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641320629) (lf 6789203541226405904404) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 6107144219) (lf 3539327) (lf 6107144219) (lf 6107144219)) (node (lf 11585104751532957909034) (lf 12214501430) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 120410684874907) (lf 828743699054886920) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 97863514603556) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564815) (lf 7527082309176361648144) (lf 1564815) (lf 1564815)) (node (lf 14430101705) (lf 963883575726997582) (lf 14430101705) (lf 14430101705)) (node (lf 7315693605) (lf 107759119400968) (lf 7315693605) (lf 7315693605)) (node (lf 8658034753) (lf 1098969576328986662) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 990885383489945642) (lf 1204357)) (node (lf 1466531) (lf 113259361976336) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 136354072559706) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 1062968266563715080) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 80999653353768227677749252) (lf 3350935) (lf 1062957271447568452) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 7379508363183486566428) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 122605479460884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855513644349823500462) (lf 8117477196528920117260) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46731190542357) (lf 3260777) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 1135043453861691436) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856315822102) (lf 945866978798223434) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 16712130775) (lf 945837291111841812) (lf 16712130775) (lf 16712130775))) (node (node (lf 10478164982626875818004) (lf 981890282822516800) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105565599989916) (lf 112163071557696) (lf 105565599989916) (lf 105565599989916)) (node (lf 12839352759550854397980) (lf 6979616776) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 16980599021) (lf 115454224498724) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4630618117) (lf 3391773) (lf 7453367412465659838520) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 105557411594264) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455051) (lf 76972189384712) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943787) (lf 666609717644263436) (lf 16040943787) (lf 16040943787))) (node (node (lf 918820095555379332) (lf 3195211) (lf 118754235842640) (lf 918820095555379332)) (node (lf 92487031301390908245950482) (lf 963856087936303132) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434513) (lf 115455096930340) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 9003001976861882023948) (lf 7852679219) (lf 7852679219))) (node (node (lf 98966516703364) (lf 3539313) (lf 98966516703364) (lf 98966516703364)) (node (lf 4362543159) (lf 102266661453876) (lf 4362543159) (lf 4362543159)) (node (lf 48934106505241) (lf 118754235899992) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955258445950812216) (lf 1062930883168501780) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506572181645) (lf 14631067738) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441187619047669792) (lf 112163608428616) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1827035) (lf 909820588183601160) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 129749620686884) (lf 1056863) (lf 1056863)))) (node (node (node (lf 11208417415) (lf 3326247) (lf 8117513249515194957880) (lf 11208417415)) (node (lf 32438747504683) (lf 12214255640) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921869) (lf 120952453586952) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016824881924623630434348) (lf 6272640659568023879692) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 13892968591) (lf 3277139) (lf 8707854113463434182744) (lf 13892968591)) (node (lf 64325255864371) (lf 12214255660) (lf 64325255864371) (lf 64325255864371)) (node (lf 133605361377491) (lf 972868785353195558) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 1098959680723779604) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 48932092846101) (lf 3219847) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719541) (lf 1135006070466052148) (lf 106115288719541) (lf 106115288719541)) (node (lf 51133398278219) (lf 882782497342062600) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410180837560) (lf 882798990016725028) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1319067) (lf 9150287701274697891856) (lf 1319067) (lf 1319067)) (node (lf 97926681079912863791333380) (lf 13690896460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 909828284765110280) (lf 1892515) (lf 1892515)) (node (lf 2056383) (lf 882796791798988838) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10403029131) (lf 3309875) (lf 945863679390908484) (lf 10403029131)) (node (lf 59926403915789) (lf 13690830872) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625468941) (lf 972854491702034444) (lf 59929625468941) (lf 59929625468941)) (node (lf 1957999) (lf 7453313345080875483148) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 3178845) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 112155823800364) (lf 134702322573461) (lf 134702322573461)) (node (lf 46734814781461) (lf 909828286174543928) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641205941) (lf 801722104512135188) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10537361555) (lf 102265520603160) (lf 10537361555) (lf 10537361555)) (node (lf 12550824091) (lf 136351656640566) (lf 12550824091) (lf 12550824091)) (node (lf 8191345281055680184474) (lf 945837291111350280) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 101160438923300) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830105) (lf 9297969740255699828752) (lf 2214830105) (lf 2214830105)) (node (lf 14430052487) (lf 117661569302606) (lf 14430052487) (lf 14430052487)) (node (lf 16443613413) (lf 972888576092618760) (lf 16443613413) (lf 16443613413)) (node (lf 17249050817) (lf 828755795293700138) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1335431) (lf 3457297) (lf 1098971775352242218) (lf 1335431)) (node (lf 3691372583) (lf 117657408552976) (lf 3691372583) (lf 3691372583)) (node (lf 57730333745161) (lf 138555109113976) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205487820872) (lf 1098999263142838280) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 86321394720907) (lf 3473729) (lf 972888576092667978) (lf 86321394720907)) (node (lf 12953444497) (lf 864776895999770652) (lf 12953444497) (lf 12953444497)) (node (lf 61028197556239) (lf 105014769303588) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856913489) (lf 972854491232206860) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 83418980732527781374738436) (lf 3244397) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135801968418967) (lf 105564793733166) (lf 135801968418967) (lf 135801968418967)) (node (lf 16577667287) (lf 111057654505546) (lf 16577667287) (lf 16577667287)) (node (lf 16577781975) (lf 1062930883168305172) (lf 16577781975) (lf 16577781975))) (node (node (lf 86322065875085) (lf 13422362659) (lf 86322065875085) (lf 86322065875085)) (node (lf 138550948823196) (lf 9150512907644345892928) (lf 138550948823196) (lf 138550948823196)) (node (lf 139103053766813) (lf 828753594659684360) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050869) (lf 129749620490276) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 10000375941) (lf 3522845) (lf 882806689014251576) (lf 10000375941)) (node (lf 3825524745) (lf 360472) (lf 3825524745) (lf 3825524745)) (node (lf 120410416439435) (lf 122605478772744) (lf 120410416439435) (lf 120410416439435)) (node (lf 9224444023324234301610) (lf 765688905285795852) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301723147) (lf 3342667) (lf 1062970465587003472) (lf 5301723147)) (node (lf 133602945179827) (lf 119857237147676) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843385361) (lf 120952655151140) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577896691) (lf 747678904554389524) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659591) (lf 3277173) (lf 5838659591) (lf 5838659591)) (node (lf 8120639543) (lf 7896071253637961613364) (lf 8120639543) (lf 8120639543)) (node (lf 66526426865689) (lf 122610311299164) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775554777) (lf 801731996492808228) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 270363) (lf 79167790186512) (lf 270363) (lf 270363)) (node (lf 1581241) (lf 963880277192114248) (lf 1581241) (lf 1581241)) (node (lf 876645) (lf 990885382684229640) (lf 876645) (lf 876645)) (node (lf 974959) (lf 765703201487142950) (lf 974959) (lf 974959)))) (node (node (node (lf 1677795335) (lf 3260715) (lf 972878681561825336) (lf 1677795335)) (node (lf 90068884532267569981440010) (lf 918839882200645656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59929625469003) (lf 14966128648) (lf 59929625469003) (lf 59929625469003)) (node (lf 132507057873101) (lf 747674510937079820) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361898505) (lf 3424599) (lf 1098999263142936668) (lf 44531361898505)) (node (lf 31339638464533) (lf 918839882200645676) (lf 31339638464533) (lf 31339638464533)) (node (lf 119861130453138) (lf 945849386612178986) (lf 119861130453138) (lf 119861130453138)) (node (lf 68727329169461) (lf 7748380189865518874644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84628054144109948558278664) (lf 3441021) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 105565532897460) (lf 136351522422836) (lf 105565532897460) (lf 105565532897460)) (node (lf 104576584825608357357961242) (lf 972854491231649800) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 990885382684229668) (lf 8389615707) (lf 8389615707))) (node (node (lf 1826977) (lf 79170474704912) (lf 1826977) (lf 1826977)) (node (lf 112713432342661) (lf 8043744298613848326220) (lf 112713432342661) (lf 112713432342661)) (node (lf 1089999768121016482) (lf 990893079265738760) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 1958079) (lf 9002893904764476096550) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13624270987) (lf 3424565) (lf 1062957271447371844) (lf 13624270987)) (node (lf 1433647) (lf 688152) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1062926485121916940) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 828739304229896204) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 3293533) (lf 10134659219) (lf 10134659219)) (node (lf 16443154581) (lf 13825065004) (lf 16443154581) (lf 16443154581)) (node (lf 51133264076821) (lf 101162049855544) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135043461982863540) (lf 828743700665794580) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12550627475) (lf 138549404860440) (lf 12550627475) (lf 12550627475)) (node (lf 16845856923) (lf 109963645616186) (lf 16845856923) (lf 16845856923)) (node (lf 1810525) (lf 1062930883167813640) (lf 1810525) (lf 1810525)) (node (lf 70926889558125) (lf 1062950674377408548) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 4362346521) (lf 102264245534736) (lf 4362346521) (lf 4362346521)) (node (lf 15503908999) (lf 138552290541646) (lf 15503908999) (lf 15503908999)) (node (lf 1892455) (lf 115454224498696) (lf 1892455) (lf 1892455)) (node (lf 1157563659344281792) (lf 8707691958588081111082) (lf 1157563659344281792) (lf 1157563659344281792)))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 909820590197129258) (lf 286725)) (node (lf 105563922071696) (lf 900799095949033488) (lf 105563922071696) (lf 105563922071696)) (node (lf 126458200178822) (lf 16912449620) (lf 126458200178822) (lf 126458200178822)) (node (lf 2023655) (lf 134148203872264) (lf 2023655) (lf 2023655))) (node (node (lf 1155085) (lf 3522871) (lf 9002956971651933814852) (lf 1155085)) (node (lf 11142328850567594819598) (lf 16643981336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121509793800333) (lf 828743701672427540) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 7748515293456293724172) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 3195235) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 138546787287084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51132995510293) (lf 945863680263340100) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147507) (lf 9002839851673342902292) (lf 8121147507) (lf 8121147507))) (node (node (lf 8043618171440365453450) (lf 548908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12550840477) (lf 1135009369000935482) (lf 12550840477) (lf 12550840477)) (node (lf 51133398229021) (lf 101158828146696) (lf 51133398229021) (lf 51133398229021)) (node (lf 14020102025499227619420) (lf 990899676335603748) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1089541) (lf 3293461) (lf 8707691962986127622194) (lf 1089541)) (node (lf 100617059360903) (lf 85764859985944) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385855918146) (lf 105015306608690) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742763) (lf 6272559594774731063308) (lf 7315742763) (lf 7315742763))) (node (node (lf 112710479126669) (lf 3195205) (lf 990902975675990090) (lf 112710479126669)) (node (lf 16107700398) (lf 8043681221830785957916) (lf 16107700398) (lf 16107700398)) (node (lf 16040714383) (lf 107758515421220) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132323209296) (lf 8117513225325939146764) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 11677630510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650839) (lf 14966128720) (lf 16577650839) (lf 16577650839)) (node (lf 66528440393833) (lf 9002956945263654748180) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14832345243) (lf 117653516222499) (lf 14832345243) (lf 14832345243)) (node (lf 516151) (lf 117660629778496) (lf 516151) (lf 516151)) (node (lf 1135028616763637916) (lf 972868784883023880) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 16980549869) (lf 1098993765584617508) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1006706695) (lf 3522847) (lf 8707773031077955321912) (lf 1006706695)) (node (lf 7046733833) (lf 918833285130780696) (lf 7046733833) (lf 7046733833)) (node (lf 1053955576194228362) (lf 122606686879752) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 62129722662957) (lf 76971182948364) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9731956871) (lf 3244369) (lf 8117540285406610391122) (lf 9731956871)) (node (lf 8929061901273753084066) (lf 11677319212) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728595) (lf 129755190755364) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 909808493555646484) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 3408249) (lf 14429642887) (lf 14429642887)) (node (lf 3825639449) (lf 109963242962996) (lf 3825639449) (lf 3825639449)) (node (lf 136354006221000) (lf 134148204068959) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905641107641) (lf 972868784883023908) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 221199) (lf 9663873040) (lf 221199) (lf 221199)) (node (lf 565315) (lf 131954818023496) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 909824986230177800) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 7453313359374526644262) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4899151881) (lf 3457325) (lf 1062950674377801784) (lf 4899151881)) (node (lf 1053944579064422562) (lf 918844280247222296) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535388872717) (lf 105012755988492) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 7969759128750899150860) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10035389081661512728588) (lf 3277145) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11363716797751741530132) (lf 918844280247222316) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 48933972369477) (lf 1062942977796333610) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434676543674628493180980) (lf 7969759133148945661972) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (node (lf 136352328261812) (lf 109963377180726) (lf 136352328261812) (lf 136352328261812)) (node (lf 138003542139083) (lf 747678904554258440) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 97861903990820) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237135) (lf 6715425569931664982032) (lf 1237135) (lf 1237135)) (node (lf 1026932878649892996) (lf 138552156323916) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047258149) (lf 945863679390810120) (lf 7047258149) (lf 7047258149)) (node (lf 8658067569) (lf 972868785957175334) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457287) (lf 1098971775352045610) (lf 77978150488493595035746308)) (node (lf 417827) (lf 112159850332176) (lf 417827) (lf 417827)) (node (lf 44535120437257) (lf 136353804124246) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032807) (lf 1098993765584617480) (lf 8121032807) (lf 8121032807))) (node (node (lf 42334217707533) (lf 3473723) (lf 990899677141106756) (lf 42334217707533)) (node (lf 11745419407) (lf 900805692213264412) (lf 11745419407) (lf 11745419407)) (node (lf 990904631520952460) (lf 972858889748545556) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911055) (lf 9002893890470824935436) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 16643981356) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856315822162) (lf 107759119622212) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 7986667575) (lf 882786897804951572) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129237020685) (lf 12215148598) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980123829) (lf 138550948364346) (lf 16980123829) (lf 16980123829)) (node (lf 68725718556701) (lf 115454224138248) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245805) (lf 111056043720740) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 1062947375842721842) (lf 4630585349)) (node (lf 1035927981531652258) (lf 10469212184) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385788735498) (lf 14966128703) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 7748299120674179547148) (lf 15906726091) (lf 15906726091))) (node (node (lf 918813498284261508) (lf 3342661) (lf 115455700910160) (lf 918813498284261508)) (node (lf 1466419) (lf 7896125283639350624284) (lf 1466419) (lf 1466419)) (node (lf 44535523155985) (lf 12818448420) (lf 44535523155985) (lf 44535523155985)) (node (lf 140753663541484) (lf 8707836057283482812428) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 98966516703378) (lf 3457393) (lf 98966516703378) (lf 98966516703378)) (node (lf 3825655861) (lf 7896026217641687826484) (lf 3825655861) (lf 3825655861)) (node (lf 66526426882133) (lf 122609640210514) (lf 66526426882133) (lf 66526426882133)) (node (lf 66527500640313) (lf 9002983966861419020308) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805813389) (lf 138549404860500) (lf 10805813389) (lf 10805813389)) (node (lf 1564855) (lf 138551351017536) (lf 1564855) (lf 1564855)) (node (lf 778331) (lf 1098969576328445960) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 120953259130916) (lf 1056891) (lf 1056891)))) (node (node (node (lf 9666265043505212620807) (lf 3309861) (lf 101162049732664) (lf 9666265043505212620807)) (node (lf 1333122668064718856) (lf 1116991671687872536) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 44535388921925) (lf 115455096930312) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792233005) (lf 76972793561100) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13892706443) (lf 3162451) (lf 1062964968028962898) (lf 13892706443)) (node (lf 1482805) (lf 98961684070444) (lf 1482805) (lf 1482805)) (node (lf 102158438002440724053245970) (lf 134155384815652) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 990873288056274964) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48929945346057) (lf 3506553) (lf 48929945346057) (lf 48929945346057)) (node (lf 8120705081) (lf 113261777895476) (lf 8120705081) (lf 8120705081)) (node (lf 136354006221000) (lf 747674506507681800) (lf 136354006221000) (lf 136354006221000)) (node (lf 9445854497302812229816) (lf 1098969576328445988) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 516111) (lf 7379400270195359711248) (lf 516111) (lf 516111)) (node (lf 46734412161093) (lf 113263388508236) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 97863514603528) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 8707691956389057855526) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2885804043) (lf 3440943) (lf 8117477227315245695044) (lf 2885804043)) (node (lf 24741897609229) (lf 1117002666804314136) (lf 24741897609229) (lf 24741897609229)) (node (lf 59929625468997) (lf 882782499154460684) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135039063399416012) (lf 6789203536828359393292) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10805715085) (lf 3440987) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025331) (lf 1080973869248479276) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327672045651) (lf 122607492726834) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664576181) (lf 7231925398996240449556) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3959644179) (lf 1335363) (lf 3959644179) (lf 3959644179)) (node (lf 11585104751532957909018) (lf 117659958689846) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138003407855771) (lf 882786895388639240) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315707) (lf 1062947375842476068) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826959) (lf 810727103401459728) (lf 1826959) (lf 1826959)) (node (lf 15503843529) (lf 13825114190) (lf 15503843529) (lf 15503843529)) (node (lf 7852564549) (lf 1062957271447273480) (lf 7852564549) (lf 7852564549)) (node (lf 8657969217) (lf 801734197529428010) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 8707854088174666743850) (lf 1335429)) (node (lf 3557138469) (lf 981863889644453904) (lf 3557138469) (lf 3557138469)) (node (lf 57730333810761) (lf 138553095848026) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121098345) (lf 1098997064119549960) (lf 8121098345) (lf 8121098345))) (node (node (lf 81000834017446539126980612) (lf 3375425) (lf 1098986069003403332) (lf 81000834017446539126980612)) (node (lf 131403384971431) (lf 98966515908636) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472097415308) (lf 1062930883168428052) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974385) (lf 909804097522712588) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 3309929) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669463) (lf 819750795330633774) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384979) (lf 972888576562495562) (lf 14564384979) (lf 14564384979)) (node (lf 16712130743) (lf 972858889278717972) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478164982626875817996) (lf 12886237248) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 138551351525556) (lf 9150503900445091135552) (lf 138551351525556) (lf 138551351525556)) (node (lf 12839492372788972978204) (lf 129749620129800) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16980599005) (lf 118753162035236) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 2483200005) (lf 3440925) (lf 882806687403638840) (lf 2483200005)) (node (lf 3825524773) (lf 109955994976280) (lf 3825524773) (lf 3825524773)) (node (lf 129207314784459) (lf 81368088477704) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250187) (lf 8707529812508821061644) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171471) (lf 3244363) (lf 1062968266563715152) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 10469670940) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62127843418185) (lf 118760074313764) (lf 62127843418185) (lf 62127843418185)) (node (lf 8255332403) (lf 1062926485121990668) (lf 8255332403) (lf 8255332403))) (node (node (lf 1237015) (lf 3539315) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 7379562419573154644020) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426882073) (lf 122610042863704) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643491687329514818043960) (lf 1098959680724336660) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14832345237) (lf 16107462768) (lf 14832345237) (lf 14832345237)) (node (lf 1441222253865320504) (lf 8855355999663247949896) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1827031) (lf 93463857414152) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 134148204068900) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1237127) (lf 3424553) (lf 945857083797553208) (lf 1237127)) (node (lf 58827026571307) (lf 1116992771199516696) (lf 58827026571307) (lf 58827026571307)) (node (lf 51132458688581) (lf 120952655151112) (lf 51132458688581) (lf 51132458688581)) (node (lf 110016824868412175078228012) (lf 6789149493632830849036) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7600842263877932630150) (lf 3293523) (lf 9003002018643323879512) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 102260219002924) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410953375891) (lf 105014501376038) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867061) (lf 6567788569145960087572) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 48930482233353) (lf 3375485) (lf 48930482233353) (lf 48930482233353)) (node (lf 136901614297269) (lf 117659824472116) (lf 136901614297269) (lf 136901614297269)) (node (lf 67626072694859) (lf 909804095508938760) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 909820588183601188) (lf 2056315) (lf 2056315))) (node (node (lf 1319063) (lf 810727101253910544) (lf 1319063) (lf 1319063)) (node (lf 97926681115941660810297348) (lf 1080976068271833164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 101160438923272) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 7748515307749944885286) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11476770955) (lf 3326259) (lf 972885277557784644) (lf 11476770955)) (node (lf 1351139264859291684) (lf 1117004865827602456) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 100344827939107644646129676) (lf 990868890211549196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211047) (lf 828739302619283468) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422724115) (lf 3195229) (lf 3422724115) (lf 3422724115)) (node (lf 12416622741) (lf 13690830892) (lf 12416622741) (lf 12416622741)) (node (lf 64327135158293) (lf 945857083193573432) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461493) (lf 8707664924895688933396) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537361547) (lf 105564055535640) (lf 10537361547) (lf 10537361547)) (node (lf 16845856947) (lf 138550679928886) (lf 16845856947) (lf 16845856947)) (node (lf 9224371956933029675162) (lf 972858889278226440) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 972878680487821348) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 2214830097) (lf 819734302656217104) (lf 2214830097) (lf 2214830097)) (node (lf 15503794311) (lf 119860592590926) (lf 15503794311) (lf 15503794311)) (node (lf 15906676933) (lf 111057654333448) (lf 15906676933) (lf 15906676933)) (node (lf 17249018097) (lf 7969822195638356869162) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1204363) (lf 3490065) (lf 9003074050948594499626) (lf 1204363)) (node (lf 6912598055) (lf 119856431841296) (lf 6912598055) (lf 6912598055)) (node (lf 12101532535098593320968) (lf 9298276037806919712880) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1925227) (lf 129749620686856) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787531) (lf 3506497) (lf 990902974870585418) (lf 112709673787531)) (node (lf 16174817455) (lf 105563585773596) (lf 16174817455) (lf 16174817455)) (node (lf 100949364644900102929465358) (lf 93464864047140) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 990868890010124300) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 83418980840616371656237074) (lf 3260781) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 135801968320663) (lf 7527172397661583638574) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384919) (lf 122609103339594) (lf 14564384919) (lf 14564384919)) (node (lf 16577781943) (lf 1098959680724140052) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361557) (lf 13423108168) (lf 10537361557) (lf 10537361557)) (node (lf 138551351476380) (lf 981890277923520576) (lf 138551351476380) (lf 138551351476380)) (node (lf 139103053652125) (lf 882796790993436680) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224653533) (lf 134148203872292) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221601413) (lf 3359007) (lf 8707746009480191049784) (lf 13221601413)) (node (lf 7046897703) (lf 136347495268376) (lf 7046897703) (lf 7046897703)) (node (lf 129206509461643) (lf 12818087944) (lf 129206509461643) (lf 129206509461643)) (node (lf 1941613) (lf 801717702841630732) (lf 1941613) (lf 1941613))) (node (node (lf 3154239495) (lf 3490125) (lf 1098999263142838352) (lf 3154239495)) (node (lf 133603213615283) (lf 9150566931048665137180) (lf 133603213615283) (lf 133603213615283)) (node (lf 12396716465226540220488) (lf 12818645028) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16846332147) (lf 765693303332306964) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838921751) (lf 3309941) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136281) (lf 105565196386356) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426767385) (lf 1062970465587028060) (lf 66526426767385) (lf 66526426767385)) (node (lf 136905775554745) (lf 828753594659684388) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 270359) (lf 810727101253746704) (lf 270359) (lf 270359)) (node (lf 1581217) (lf 13422461000) (lf 1581217) (lf 1581217)) (node (lf 942181) (lf 93465468026888) (lf 942181) (lf 942181)) (node (lf 974943) (lf 765703203097755686) (lf 974943) (lf 974943)))) (node (node (node (lf 1677795333) (lf 3309867) (lf 8707836081472738623544) (lf 1677795333)) (node (lf 102816082649227) (lf 927847081589604376) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458688525) (lf 129749620613128) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104127639757) (lf 8707610877302113878028) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 18143082815497) (lf 3539287) (lf 1099008059235991656) (lf 18143082815497)) (node (lf 64325255864357) (lf 105558753935404) (lf 64325255864357) (lf 64325255864357)) (node (lf 133055269986450) (lf 972870984376451114) (lf 133055269986450) (lf 133055269986450)) (node (lf 112434676557187077582389332) (lf 747678908983590932) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 84628054252200188107210772) (lf 3473789) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1116998273120780468) (lf 138550545711156) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 104576584825608357357895706) (lf 76972793364488) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 93465468026916) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269911) (lf 963849490866208784) (lf 1269911) (lf 1269911)) (node (lf 125907571875973) (lf 117661435084876) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 101162049536008) (lf 1876069) (lf 1876069)) (node (lf 1827007) (lf 909818391173873702) (lf 1827007) (lf 1827007)))) (node (node (node (lf 11476885643) (lf 3359031) (lf 1098986069003206724) (lf 11476885643)) (node (lf 61026049777679) (lf 136347495596056) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629963) (lf 105013292859412) (lf 130306960629963) (lf 130306960629963)) (node (lf 7449731119) (lf 8707691942095406694412) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 3342685) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 119852807913516) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327403610181) (lf 122607895380024) (lf 64327403610181) (lf 64327403610181)) (node (lf 1117027414004498612) (lf 7748461254658811691028) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14698111123) (lf 837759151358033948) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 112162668904506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294605) (lf 1098959680723648520) (lf 51133398294605) (lf 51133398294605)) (node (lf 70926889558109) (lf 1098979471933243428) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 4362346513) (lf 864770298930003984) (lf 4362346513) (lf 4362346513)) (node (lf 126458200178888) (lf 14362001492) (lf 126458200178888) (lf 126458200178888)) (node (lf 7449944167) (lf 118753162035208) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 9002839863767970807850) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p37742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c2907c1b7025d20be4a5882ea41b1a7c7ba42318c1608c2420c84103a5482e01c83d6a41338241eb48579296215a903c0611b0d22064a58880a40b1b941eb9203915a24fa770c0f71fc93b7676e8ee0a4030a2c03d8268a3ff209c49f51fd8c121d32489c5f7122547ee32d86610bb947e60c1813485331f8414c81f0a3ef01643058406a3eb0344066802487af0f1c1eb4fd79fae13a428184ff1e113f5e7eb84f709e63c2a7ebcf210a16420276ed1f51dba142c7eb51f589ee13cc76d51f389ee420a8f8c50b09ee421241ec8a3107947be0b98763099215728b4d1691f0a3b142788f86a3db14f42978a80a3d71a1434185dc9293252c4a451e986a60cf41a78a52a3cf3c4484684eb210d4796799909309ea43328eec7c70f9e1eb27f2c3c70072048470483d69fbb1b348f24b6596ca4772770cee11fca13d47ee51e5821a137a505ca6f00c2282a8f1c583182947863f9911723aa17722adc16d0992156a8efc63b0bb944c601f913090c322544304b65869a0cec5b251dd94ae0cd453251db820613828ecc5b70a95475e2da85b709b5475630486050fc10ad610782b4a3a7040c26f5169a2d23b2c2768ecea2d3141c27a8fa0a22f1fcc8b4486ba22e21aa8e8c63b010609aa112c20b009608928e7c6910d1a17721e9c3c707a5096e106806b04b547365028aa101162b9a7fbc53f178139e629b8535179138c6718815902a638a2718ce7902a238c25a0cb411fee3a2422c8eb29fef2d047fb84571d1943d620a85e507ad3fde22e8b419d323a542378e82966711ac233845520dd2cae8898810949f36c477181531fed290687a8a41149e2cac1a88b32949f0cdc19f8b40948343d45278a410672290a8e5c7cf0f8a1d4a8e4c7e70f0d471e22f845b21214716106807104b5470e2f583d8915b240445651c181f200dc17184f7225644968928120904f240441351bf8bea1e9c37d51bd8f521bf28ddc3c708e2063c89991611c1322bc414c895105137ae7048e1d09e637aa8dcd1b90a1213c470751b99c1213dc70e51b78ba2174c3bb51b58b9617343bb50f98c1643e28d9c119032946c63ea87d10f9e08a419481e7053546be3ea87d104560a6a8d6c67b075202e414251ab8fd20ee28d4c3c708ca17ac1ea51a780d645228d2c5ed0c4e0834035914304b2468e8898848a3431ad428180f702420ad44398822a33f1d943f887e0a33b16e42db8406a337054c2818120a33301c412c487392a621ca8cbd1970c9619345f3519795ee19245885195819603c28c9d193048608f47a051939f8a08e47b95099a32617c42f69098a3273e2c2f48f8ca32317743758668a31f04342714309874e0c228c6c02f07a9462e02980d5080d08c61088059052208c28c4c30d21f1461e03c8444a30b16dc339802502ea07c28c1c96710d546060ed81ed01e120d64ad88348ecb1d9c05ac7650bb902c60588013016945fe1088230a2fb01e422350f9842243e2851d0a320fa45dc83650a3a146116c22c8ea2a147428c2398e90a2f7071c073517982da157a8bbc46108b23a12254c5b901aa12a28bac079089145ce6f28e0508e635628b8d17120fa11c4751517188de11d474250bd9d3e42f42399078a2df00f488c8024a2db1d8c0b9836ea2d70eb43b991698d061f828b3c5b5075a1dd43f051658d9a043416451638d7a177438986fea2c30b6c28580f70245453682e914d1bb5457e0c4915d8aa6456e3bc85a8a2b300f40d9812a8eab1dac3f047518eaa1f1c3a85157837202ca8aac7f30f59454e06c80aea2a32474425514f91b6259c415514d848e3dda8a5c78108ea195a8a4c02908da038404b51478b8e24644a98904a28b1e0428486e6a28708240198275043145063128652a27f189c1398652a27b0de40f8513b87aa195c89cc8a9123b250c48e51378d2e0aa2402c805127a1b9a89ac72102920c92459c8b312a62292899c5ef0072142c1ec5131890e0faa897c6cb0eea0b2a896c4f701f2048a895c5f105c60862894c721029214a2893c123224b2134412c9271049448e45989531021448635885dca23f00fc1f346599062240c4a741358ed215da097c135002a04ba32ac077015516f632c85bd0ca94476312845d0cad446e03b828904d1446607f80fd03e112a634984a8a20b015c01250f3842a0bd487948558b7212a2406c80d10a921668828858a22f259c494511592a622ca889c95310b1444617b910f877a0d9a003c0070006189c12c48d5900a2352489c48507d520064008912a21b22dc4a188d2a217202442f51098cae441e459910592a62462429c95510a5440e2fc83ea917704040994809901222ea42dc94310b544060818132903b24c440e50ff8402028c0dd46738286051c012466f8ce6172c33750fd828a050401250fb8ed205ec2bb50f980b208ca87bc5b5086212a20e7c1cf038e1d7c1b887891112259c4ab43bb87460eea176c2ed02020b22381c08b01c51bf638185cd0df943d687a90f706960ccc52950f7a1ea2d941988a64a1eb0d14196834314ad0a56108829504c943ce08086c3059143c60bb817b089143be2f1872b0dbd43b628284ed20b543ae1868360a1d312c45e750e7897212ac50a50e5896e12b45dd50e1807e4382871d0e321ca00a40168e24a1cb438c6b280331a95438e0158031006e3532870c47d07d5) (ReplayFast.packedGroup 6 0x221c3e151ad84aa46b495e8370a59b1c3c18452cb8872060c2bc52c988624b1e3e287c9258b15e4961c1e110a94b0641e8196a57f20ec44852bd911621b2929c16b0ebe494c0cb5191809618048c852bb907a1e1a95cc03d01554ade04b92b5903222ba959c80710bd4ac601f8912a55f446409852ad9c423664955c2451bc54aa6417889b07714a9e31d8854a54b181c20252378ed248da951c835032d4a8633286aea53f172c2eb86fea53b380c6c6823b1b454a6e08a8192a53313242ac52978776065c94ac83b113d4a4e93283d6a523028c8c2417782ea05dc012528f8272058a946c6c123a54a2e0f883190535125624a92898bf21bfa943c657250b206449152578fd2495a941c7190fc1127e33f849e8d8f1b1c3f052818cfe0a1293fc035013149f605c867b104149ee3eb829aa4f3094c8d6527782d61d7c1b852758c62099a939c7e924e30eec937c78924db249444c525783fe023c92b526b82f648da934c03f07c949563f79254a4cf058c417881aa4cb214445752638772498690c8162a4bf43f4193525d8eea15ea92dc5ab0af14966387813f0a29495e1dd922901cd495691789350d49494e3c4883d907a258a732c2751cc905ce0b9876306e1399e7338275202549460b9855ea49f0fbc2ee524d886215d28bdd17b032d492e0de8370a49317dc1f152478276058a922c7e90775490e3d586aea437486c0ae524182f615e291fc60b080948f60f080f0a47705b42c4875d0abd48e61238e04a46f10c42bc52358bda09d48a191510cad47be21884a8925324a48c1888923de0a12919c431246306143ba85788d5304540ca46a38d521ecc351522f83f248b63f783baa4571a243575229903e227a913c4a90551489649386a6a44705ac0cb522180f202ca90fc7690af124d64508934a43b1ffc452521b906a20b290cc831113d47be0e38370a3d305b43ae84c90ab9479e1de839ea3c319fc14351c791aa22aa8e1c75d0ab9470622d8f82a37724943c451ab814e06ea8d3c8611089469624b8491086216928d0c13b02bd466e6be8f0504923cd28ccc07b010621528c8c807108546360e9890a9043039c3528821126945e62f79204a2ef243c2e351718d0e1aba8b0c0bb01d1452e6b284f71b314516444836ea277043436682caa25708448f0429987620a6288dc5f52321445e1e3913aa1eb083c8d050bd9fae479a2adc5af0ab52d96015919a92db17a48a2496b8bd2452a4b4d17121791c0e0fb870292cf16bc8f7496588c2471a4adc02f21e91d9e3b3911692b347a45b24955874646aa4a9c2092381252e1e391c2928709d48d2493d878e463249bc039237524c63149198925f09cc8d349038b5e45e2480c037225523c62299176914700e48b043a98426446a142c3a905090976106825c84b3083412c442f879210ba185c3a706150a1e1d4828685030ea4140442b879210aa183c3a7060d0db61d2836c85070ea414142198412086215bc20f056d0ace10782b287730e8c1dc43b787460eda1dac3a307690f561e383d487a30f1c1e843d9878e0f62267c3cb099d132e1e584ca89a70f2c26944cd879613322afc5af0abd127e2d9849e8ab316bc2ac480f9146203a450c8a31141224e4518892910f228c4434821914620820e9c90303a520ee481883a917f240c45f48c19206230244ac90311e1207e481881e9063240c418400f912a003a428c89510a1206644a881890ef225443b48079202201a47ec90111f923a648088e89197240446548179202205a46bc90111ad013e498804e924f24c449748679262219a43ec94b10f923764a588dc9163252c458492592b62562476c95b11d9222e4ad888a90f7256c43d486592b62192484c9671211202e4b3880a91d7259c47548db92ce236a444c967111121fe4b3887e921f249c49e48fb924e23ea473c92711cd23e64a188f8918f250c46348b7928622da409c94310251a064aa868091c7255447148c592aa2312423c953108d1ffe4a987fe919f254c46747c392da1f0a486c9690f85242e4b587c2921325943e146bb926e1aea340c9250d01171e48585c6920f24242e34905920e171a423c9050b8d211648785c6908724342e341d3908a074a41fc84303a5203e42381d2901720fc0e9404f901e013a007c80b001d201e403800e9007200c00747ff8ffe003a90bc4970891480602083ea86df0e941b74371874a0dc22aec5af0ab9143e2d8850e8a2716c428945118b62144228ac5b10a2912862d984a0a1d312dc8744429879210a2216c3c90859109e1e4842689a30f2c26851f9842648028efc5b523f104d62da8134a38b084c8ef51898c1646228d7c6292389034606891aea31f1b348c75133878e44ca8a1c5ed228544be10a912ea2db0e948b650fb8b3a43ea14dc3b105350996109826484d3084c13442678426099a2b9c5b50ae50bb610a82ec86470ebc1914327875e0c9a194c3af06510dfe1d6837e84670844119422f842208ba11ac211046909ae109826a852b01ec14a42c5842a0b12164c215059108b6108822c8a5316dc2944321875e0c82192c3af06490b3610a82cc858f085416342cb842a0b2a136c21304d9485634390f68af716d42bd45778b6a15da2bac5b50ae915e62da8578a3a3084c8e851298b6e44a28b2c21522c944d61d79134a42701048815211890a)) (q (ReplayFast.packedGroup 6 0x44a49bb93631c3e4da486f53779d72357c9b4c15326d14d8e07c937702a638849b18d94a6ef03e49b48fb726de44968929142a6df0b3c16b82c920654da607c86b3099e23644148121059e0b6c17182c91ed94d8e359820904ea133c9a98900a68f108c1ff534380760862884c06d0c4a1184884842a98b3316410c534185ea4b7299dc01f01654cae8e383d8a64f15848ed531b875a0eac9a152cf875a0eac17c931a98b321cc424426d98b209b294bc2f90df946f617c8747237932ee0fc9296995f1e9c6574cb781f61ae42684cb38bea1c02657c5f5090632963178670994717d49934ca19142254264ec90f123d319e2409346987f0adc43b8844984b1fb4592c73512a222841dc436b8fda0ee2136c26d194a2c946518ca106d64c621d0c46f12950dae6338c3f075a0eac16782f705f231fc66580f700721ad41d0893f104e048c0c4836b07350e862f78039075a0eac3738779073606240dc8123197620944558caf07b10dae66586b50bde00e407b82cf078e319c6128c4507421de43739333127224fc4a08c9d10e6209c45682b5056e048c09083d902720dac0fa804d101620cc0cb8caf88c632ba026c20b00de01340074c3f996e32cc61f82f705f231fc2858cca996f13d427384f318fe32dc66582f72655343601e8cc7820604b261fc3ad075630fc65d81b9072930fe2838c7f007a30fa65fc5cb1953175c37c4c3f836644025c1c2fd0df9203640688ae8fbf145c202426d98b2319c13687df05e6332a592cc45047a30fa3efcc5926763434633826d059e32943ef936f18fe0eb41d782cd002a03cc00f8cb309e61acc59293690dc92c9601c84f3127e209c45681232266062422680b28fbf4cec65984f30d660b3c1e385d726c632743ef8cc7164a4b3c65f86e71272233c268855322ea32a43148b82997f4cec65986b309e6175c9b18c9d197e4b3e226848b090632ec65480710c521554268910d085932fe3bc93829707311410588470c0232fa3efc7df164b4ddc59247df8fbe2c961788c7e8fbf175c99d8cb309e61acc1678b25127e1b9c3bc87de964b1acc9c647df875a0eac3c09341197509b699d83ad075e0ec41d582c5259e0b1c00f85d70d8609b464e83971966329463f84f50faa0eb43ef87cd07620eac1ca81b921f632ec3d6934d195215545c18b2504aa2bfa9c6c8ad271a1134899538d89ea235c45684d12266154c22c917519514e2e00a801f015d4e263138652a70f0064057538587b244e432953818f5619c262cd381188a08e462c53838b9a175c3385363875a0ec49b15381847631129a6c483269925ae313896aa6ff1554216537da2a2194a9b4c72526d14dee36084dea6f31b042ee537781ee03e4650933b19654dd62e88670846b099c11a82649a1b34342f385e51949343668685f3197d31169a78c44a6e717d437c85d70cd14dc62e485d10cd94dbe1d683af02020b3232cc65902bd4db6317917ca6d717d43d286f8a6d30ebc1d5895906ca328a9b3ccbf1946092461f4ee18a163b8237dc5d70df54d96008801b02614d8e03b826ca6c301ac04b535f88a6194a9add35b17bd4d7600883e6a6b72f9429b8a74a6b300441f553558bc60b6c9aa53578a6e28729aac6b5267d4d4e46b884ea6a3439c5dd84af14114d3e1d783b10c1608ba11ac5d1003208d29a6c62f22e94d2e2fb83eaa6932124427884b222a205c48e842b012e12d432953478ac245d29a2c0710c5210b29a1c7ab268306e41cd533f8e52140c3724cd78bf244c2442c8851062057a64cc48907d5311666b8c99048e311299ec6c10df14cee1d683af021a1b3416653398c5e19a299bc03f07d5204e4098096a66b12241f35333875a0ec49915331875a0ec493a532f8d860b1a996c06b0131204e409884aa6570ebc1d593298e8e0d82993c6c10f4a1c02992c3ad07560e5a991c07704c94c862fb848507c54c7e28b91d2a63b040c098531b8f4e0e5a98cc3af07560d7297ec53725f94c5e5e38bbb096a282298ac5d308051b1e36586c6a6271d7c3c453119dfa414c1718f74a61f077c2bd449f8186127a927c8550876493a986c07d00e61242882c1f1020e4412985c1850eea15da984c0c5018e0092983d22907714c160b5875f06dd4c0e38f8328a6031c3c09f830aa5ff095493b52fd82761c2c28952fb9102223297cd0fd004a0aec192516f80ee084c8b751979bc2054c7824ff79fee465c58652f78b12160c60352f5867e04e4386830a9fef465c60d864f17c539e629b853d17fd14ce73c8a8714d614cc5404e799cf23fdc60750a98c961e32837cb4112ca41bc23990a8820f042c08381f0962b19343248b14a5e707f43f4834307714bc651184af17f54bbe1d6817903e14bb60bd84370af14a3e031928ea54f09a434592a6a5d7306451184b517f5480e90186dea59b04fc966417384aa05ca974c1ab22314b9e0208130a5cb0dc44458898a5c701dc970c63104d10a1633d825504f2218c4339183113a0a140e0922ca4a31d8c92847b384aa09e443188672306227414287b307754b7e5118bfb09662f2296ec6c30dfd4b6e0b68583236545ee0fb881f107645ea969d2d302fe0b12969d16525a60b1a96cc63904d54b5e0e28370a5ab1d743c452bfa57e0652897c2cb225e1b342bb52d38d9615da968c2b122d94b3e08082c4a57b) (q (ReplayFast.packedGroup 6 0xb8c10484f70d6603e40c7912d10462094467884d09a224042a9855504de37e46e0855f8c76112224ec5f105c613dc35980f90796450c89286431092213c42684cf09a24454413890f0b6204ec2a9912d267e25b437386e5031206340c587790efa1dec395872702c616a44158c5511d62424405855f093a10aa430c14d07c6388c6cc82751c0e11b44308c838842385a430c4eb15e9053601f8041002a004c00885c90bbe172c2e685f90bee0f841ef814d10c213dc6418ccb1c46452c6b1939904ea450c425891d21be1714703914988da1a7c32950dfa286212c48e8849119e09d407c8e07198a37ec2248553271a134a7c9d17f1b5d332e0088013002a218427b8c83199613dc9b14ccb8022004c00a886109e213ac27b8c830b96437c7dc8fb31f5a332c1398f6104d20a24667c2411e9d332e6658ccf0b96177c2e491491f2611242b3824904823dfc9d28f4ea293452440c8923198a3e7a8a4c06d22923e7a86fc0110026005443084f7048e320a04dc46d01c2026a641c5cd0b92437c7db8eb91c424dbc6414ec780da118404b4c83802208e47f6917f04fa0a244a1901c90c317342e488611e6a3cdc7688d7b1c6a4da411c8edf22fe09f414489431dd131fe2a892ab13371fdc3f048618b920f2c4cd8d7d1aca35fc6a586b310c208ec6b3917f04fa0a244a18d689337172c2ef85c926a6266c63f82471da931fe2e585c909d213bc1238ec71d9a3b3c2248567190631fc12482411d863af49d2c23322fe0a4418a87e10e9215429d1c5a102f616aa9d0c5a10b564e7e0bd857aa557154438a854893374aac1238ed50d66436488a88091232118431283cb1336210c3008ebd273e3314764539f84e63afc9afc28904d1266e4cd841b1d9143662158ef18932100a662c6250d3e4d7a0a6c027002a004c86c814d198a3bc49a9c2471c493bc677892ab848e3b4a778d353048e3b2271ec2d91de110ae0368625085533162e685cb0bbe0f2c6be8d651afe352c13a86b310c2450c424884f109a444c4678817121e1b9c37287790f021cac6bc8d6d198a35ac65b8553089216a46b8818900da118404c4cc585d60b2c1b4837304b635a2430c2090b9a177c16782d905be35ac6b682c905960c341b483731ace35a430081cf8c4e469c12d414d8b9a177c2e48027002a004407c92ab0d6605340e78d971a9a4e5c46c88cf1052218449c8cc5059e0b6c6c282cb06d20dcc12d8d82998b365c359912d0dce25b40c487790b56364a0e7c6b301f20f2c0e78d610c864e5a322c779031216a2321c2e30412236446a88cf10a224e448086e70dca183c32285c6839f0b8c10486b3273e2364467882910a224e489689010dca186c0498bb2829b177c2e48e3d2742091c35980f90bbe17240a6864305b64e8c0e74643a6a63d9a0e7c93f0d661b940a686e726a603e41e5939711aa3d9c107860f0c36171c3218bb2829b1acc07c83cb199233147b782db274e0ad415b93a5127e1b9c37287e50ebe1c9c9cf88d9105244b4090818d0316063c0a6878912ba258444081d3039e0134395830aa74f21d49d2c8d7273d4e862e48247049209049d08f7d273a3d329d0c24104921acc07c85cd0b924d4c9d393a105964e941868f74a74f17342e482c904664e961758f3ea743090412493a110be4e8e46b9396a7430da412d93a1061a45fc1448f52a7430da47a6825b06e63cea12dc62704e6096a9cfc6b301f24e5a71ece3d048e09241208e411c764e761868232a7370bac1645393848238ea71ece3d05b60b8c71f4e3d8d6603e41e58241048e38ec71f8e51046645fc107830105120ad471e887310ee189c49c88450c1e1b92955d2ab1ac64d8e1238e52a5574aac7dc82471c454aae07c85cd0b96177c013801500264d8c6cc82752732450c424884f1096233c413891d024606240c78e1d2556374465b8553089216a46fd87790c4a118432b52ab9b324e4c17592aaa7274e4c5a5539985ae37449bb9395847636ba9c9c46d1c0d4dde16782dd05920c346f15363a6a6091c7cf535388da106c5d9442b88c210aa959c30d059143662e685cb0b92009c00a801126ee4d8c86c90df1f6e3ae4710936f22864d4c959536f802a0b5c16e936f206641a418682391fd94ace07c8027002600448a1884f104e04840a89069080a143426784cd0d72154c819844905d642ac2308b4aa1b303e42ef80270d664acc86c8fa91d5a384c104827505c64e5448084d1109e21342a98827121e44b4373896d03121de42d490d2a56703e42e48027002a00449598fb51c3e3adc10482e3273223644148851024244b4480809327254e6635980f900224e5a959c6b301f217342ef85c92566393c6af9395272f4e34267539585c6082446c88cf1052214449c812112021b9c327939380ce2eca959c0f907964e3c6ca9393059e0b6c1708f6d1ef60b24165830d06d20dcc7a58f5f0416012c313827300d64acc12d5393a71e1acc07c938d099e23644678829127244b4373896d03121de42d58faea72320a4090538f8d6603e4104827505c62404424884d119e243c26786e50a1a1c942a653779e6a3cdc7688d7b1c6a4da49bb938d8a1a10129b4c2d905be4da477a8f03061a08e476f537784ea1acc8a18849109e233c40b84cf0016452478d5369859e0b641648ef4a6c714ac26384050a1a) (ReplayFast.packedGroup 6 0x24c2393c1cf1b3208242ab80f9093a11340138011079611ec23c8e231c3a09d42f6818f0a9a0b5c6e885c71022444c3938dc30c4e01ac12c884704fa087c2fe8f928e4f004c31d8d628b8f063c9968dc306e647422a6d1272285073e2ab80f9093a0f74226802700261acc27b81cf08f612142e3820905c615340c78727225a208c4128873109a24041378db50c6209ac1b48373056e371a2a6c5f105c613dc35980f910ee23644a084cf0dca15340908953104609bc43988748a9b1c9428685370a9a384243bc2e304121acc07c887710a2240413788759b7a18c4135836906e60adc6e6472789ee1acc07c818f0aaa44b4321c4d10c47233c41145c781f2362c6c9818f0aaa134446988f90b29073e2ab84f70d6603e424e80150796190c2e985fd0c46365c2f481cf0e4e133c46a88cf127225b46c984791b1618942e3820b0c163602393c4f70d6603e41ee8027002214343938939127e4454413912d031e364c23c88748e4f14342f483dd004e00444b687271b26208c23c911510eb362c21584990801073e2f482cf05b63614165836906e6360c10681ce8e4f143437281210e4a14dc48346238bfa13dc35980f907ba009c1e5820905c617c4393938f22864494424884f109a233c4238827121e133c26886210c4a188c896896d0dce1b942d889030efa14dc385889518a2242a393c3dd0026004439346438aae12741ee80130022190c6cb87279c3e17c417184f70d6603e43938849109a233c48784cf0dca4cfc28687250a9a3852321c55709ee1acc07c849d07ba009c2f4864305c609d49c79143224a2124426884b119e243c48e84cf12da1b9429b8e131c2211e46ff8cc51be9190e6c68d950bd2155c24e83dd089a053401f80130022131c34f887508f2364c3c08aff123e16f413986431b052bfe27b86b301f2243c46a86df099e1c94394850d120f15346c848759b163bc421588b909ee1acc07c88d5272d190e249863b238a09ac1bd83730d9e1c642024557808235ec0208d7f0d6635942f88209093a0f74226801300220f2c2ab8d7d08f612146b88d7900da15542778643085a22dc4698907099617f49c646438d66187c3148d6904d60da41b98d6b05b203ec15b8cb711ae21d22abc0411afe12740208d6504ea1acc2f8820907ba00441e5855709de35e423c8d731ae218946628643123217f488a90d88aaf01046b282750d6617c410483dd089a005400883cb1ae61a7c2ab86430c4e18946b48d7108f235e43c085bd1246247c428890f228643bc16782d9047635b46b58d6706e60c34162455784ea1acc2f885c10bfa18048a484051ace2464491850d119e2144267914301f60b7c6b591891ad912760a6804107c612746bf85571afa35ec2108d731aee11b434f872909d22f645eb88618fee202e3a5867d8fae1aba321d1472291155e0a683e30aae010427484211aed155e0208d65004e0054008880b1ad209bc2ab8af5008205343388d730f5611ac6bc455780d609bc30f85d10bae18b4317862b1ae221846bc87ab0c86155c58346439ae21acc2f884c70aa615ec0c2864310920864167914a8c874454467842f0996126428684068aaf35e431f86b30be2082461b8c3b07962bfc2ab8643043221244269113108e243c12c86e50cfa1f9438491bb1219190e61e8c39059e0b6416f8d6b1ada0b2418886430fc1452e16582d91ad52186263857d22b5202e020814d0026131c31888611ae21124318880b261609aa6b1c37304d52186020814d084a131c6d78795101615cc8a58d7890171eac6d7449d893a2184405814d1ac6437c6c587ab1b5e360c31485a11b1601b427b86b301f2154c26888d3116e10b422a8d8ca2bf1ca42a050df8c5e4e026b1c80b188613dc0a68013098e364c0c790df22be4d4c22490fb1ac62ab29a9cd93098e362c2aa845f17a61da42b9515f9b26131c316862f1b16456e2b9914b8aaa117c5e950df9b26131c6b186710c5a18bc6c585730aaa2f4a6b1c46b1b19202e27b86b301f20534013820905c617c44058d63225a208c4128827119e213449f84d112021b9c13787790ce218c43178dbd0aaa36d26b1c80b0be20b8c10484f70d6603e40a683e30026063c6b18daf1b7a09bc4a9890110922134467890f099e1b9429b84211c2136be31886709ac7063c2f882e304121de4373894110a2240413780931b7a2d2c318838904d5202e104814d004e202c480826f1ac61eac6d74df98c6219b26d7c6710c6236fa6b1c20905c617c427b86b30796358c8968823104e24fc37386e50ef2183c338861f108d358e0c487ab0b55320e14492e0901717c417184f70d6603e44054861829a0f8c43084eb190521866cc849d029a004c4304ccb8e3a177262ac5e704320b5c16e823b1ba2378c475cdaf061a4ddc2e9823290c3381c4308e070c6218bc6e18dfb04de115457a486190c22bd423593811c39218613793810ce2370c70e826b031e11ac1c58aac905718bc223449d804e004c008886109ee12746cb8bd508da3632321c7a30b41127627b86b301f20b8c2f8849d1c3e450c424884f109a233c413890f09a244b44b686e70aa606248ad8e18893b17c417184f70d6603e424e86431c361c9c405c849109e21344678827121e1344896915f0dcd1c9e104890104de08ec6e08dad051209a42e8917e8c87)))) (q (q (ReplayFast.packedGroup 6 0x1f243e887aca3af1fc43a551c58402029c8ca51bf80c227728ddc1f92445468e19c8337150d0ad635a82b4a33b1b0c959518f8bea18c47c948db91b625128c3c7472291456e2fa91bf0f4e175c335514985f2443a877c6971225330e1048901234624c261bccc3186d3f9600f844a986f16dc2dc8c369f271e9c3354cc584ea331270ec1b325710bb618682ec9b9b13dc3724dc3861a0b2400d939c8c1f00e41eb88a510e603dc15a92f51fc916ee2dd85c30c22183c9024d63806e04826a4c3bd06b9311e11d8247188d351603b82689a7b06cc62e4d37836604ba485c90b149534be18682c69a4f17dc01f93349a3f4aa40af46b981f61ae461f4d11803e004c0964cff915e20649b04cef877a0ab4332839e99cb12d457e4cc3848e16dc2dc91f7188d326e20a893c993306dc64ac2f7025d310e1208c4298f706dc3d58c5d877a0bdc1cf4c3d8c6209aa61bd1f719352bfe95a83d492270ef415649078d3e2f8a481c08b15f921d608082ca8fa7021c24747cb8c6219aa36fc0410d6f10841f441ef8aaa32da0eec6c302020bd416540c18be64d0a026c04d0b6e31740608d370a961d1c6618cfe81831adc69e8c5d0182325402682fd025e06cc63d89071a5e07bc0ee84e50dbd03060608afe8d6f013457f85b50f5216940db8c950183030469b815318b903060268aff0b6e152c62e874702a233fa026c5b70b6a3524026844d0d6e344461b85ef0182347c6a2845708b634f463d8dc30b4616840c481b50ef2325401c91490f9634bc8c791d719de1ac448947cb8d6635ac89646b79a4e013422686b718f611542368d1f10ea351235bc04d089a16d42dc91871a3e114c2288d45256234f2026c04d1a22240c8ad8d3d0d6e35243e987cb185e35143d68781180d30be01f85f71931240e62e8c7b009a344435b81ef03ba1b7e69380f101c2286235bcd490b6e1b7c64a85030d6d1b7e6a485b7120634bc27486b79a6e10842a4404d9a92370c61e8d490bde0f64455890f009a1acc35b86df22921b9236fcaff1a92013435985ef07b2229446786b701f2358c26746b795fe16dc35b872523b239e469b46b7992a352402686b321de17bc1ec88ab121e22bc40c86df0dca0b3c35b920f1a791ade2da85b90aaa16243c08d1f1a8a387443a84830c5e112c6728c7b00d2373404c404da1de35242f783d91156243c4528873115e2bfc61785b70b5a16d4697918f19de3e4c35a88290bde0f1c16d88a301ee1b9c37281f502da1adc15b82b50b12157409c88ef11e62204449880f25ea013493b4d638e4a14dc6b14dc38a1613cc6e18c94a2b716d424381b90b452fc63c08bf09987090c6614805900a22aa8a5c5c926e945261718cc292270b6c2da848b2562244c2d085a31a221de40c485ef0dce47fc4515147890a449e2fb9200a1df16d460049138b6e16d428584f71a2234bc489801509b943661ec926526853e4e4818c9492d709cc4b54ef1a72222ba711c2fd0e0138762da85b91c23020c31d844a9bf71b0c1654dcd84de330a6e3c7a90b49318600c80aa95ff2bfc6e38c611a5d371e2da91d70b6e13742e9801b2339318663084c914f9370e4818d2e818330dc22c8d1e817b02f406087fe9b83140c53e4dbda4da1e126bbc373072935c608081309ad747fc3734d6785f21eb26b1d1d91a6d31862da8a8298ab28bc5418589151131460619280987b00ec6614c3991c6229a55ac18f156930de2da85b9230e21d463d84731a89254e4a983b897b31fbc1db4aff8b6e2a024a9d225113925069368786921714dc5ab49038b6e16d448149078d82475a481c10309b923ae392854a90ef0ef41b048758b6a16e441fc62f088520963f4875d24e120562f593848d6f1adc3af82b69023016491f47558fee1d4a393c7f30ea9171e0ea923c8aaf4d5c511454d80da117c9bf449d84ea240212dc26f1b81073e0e782d905b635920e7cd6b05c6361205fc027002a0044263849d089a155c0e78d99017e46e424284791c0e388c6fd82750bda088c62a8e20844701b43129348817f073c6cc855701f212742268027002a004c05f86b10d723744393825b1bf611ec23c8e231c3a063c2e3854d10220b3c88982cb06d20dcc111472784ea09bc7118dc30c8718c46b1425b80da073c01385571b3202fc2df86b10b8a1274226801504b6063c70e84851c0e388c41f93991c41096e0368425039e009c2ab80f9017e1ae46e886b10b8a127422680150132204440a9113222a209421681230aaa0b3c70e82cb090a21d41b48e230447096c6e140bf839e02fc6e187271bf636642ab80f9093a009c00a801310ee09d47118485044638740c785550c86048a43bc1cf017e370c3938dfb00da155c07c849d089a009c43a8e1d031e155443b809890eb37ec0368d99089a009c00a8013090a381c71185ed0c4a088c41fd3492285088e16782d71ba20dcc165813d8bae09aa05fc1cf0e4e37ec6308c631b32155c07c849d07ba1134013801500220f2c13788eb1c3a121471180bf05ae21d46e840bf8bda09bc036820901f20f2c8a1854d128621240c6818b119e1ffc11184cf027a02fc027883e91d703e40c78555265a21de26888cf102121d616e8de3089a12147038e2311d617b4314826f00da082411188111232026404b8653022612f453442238c52444c3ff88470446) (q (ReplayFast.packedGroup 6 0x4af62d892bca93b1fb45d553e18fda4f82520ca41229941de6ff9077082a42d2a4dc60307fd21ee43d8898a8df29840fa8a9e833751bc94a819aa9332eac5cd84ad1729525e2c8858917c152563198446a9271f743ed949180ea01cc0f8548f807e02aa89ec7dd0fb651d4a1f913ca91b04241ba82c4a917014c20154898c6a09a2a43c07f03e1521651781191495520e008801901655206602853b179151fe1c48266a8fb00f4059801f0259515e34387dd0fb647ac339931528ad51ee1a8853d28d551e600c8402a8ef1d745c554758c6a099a32cc6590e7151ce37786cea8e31a3434887d72892473c1088328910b0874442546f83f20ee2a36c4d50d9d50060fa9401077151ae08a81fd0b1e2554a00c89b113e20bc41d9400a8d30d0c5ae54678b3e19948ec54658fba1f443ed87d723d644ac109821528bd518e1928323028a45faa30c2c328bf517c19447b1961e1ec458046b9841e1ae28d9c16b2365517e0ef837ea8bb18ac335545b8422085419154598c6a3512a00d40102bd47a62d891e90eba23b6476890ca8af4c240f854558b1e4afe982816b257d514e315866ca44b1a3c91254518fca1b5439a544f8fba1f6c88c812c9a3f0d0c68f544d830a0e6a574cae915e228fc29d8b0495d3513429f853d15d1513651b85391475347e0fe81131a3d512e01e812c828f14a40a38402a893085436685dc834b06940595447857a0c92a22c40700ae0ca2513ca8d146628ec08c8a268f6314f451e473b8d821bfa39bc73b0f621cdaa21c0932375510636a8786a87f01ec134483d907a0652a1ec13b24c550ee36e8b5ca873162c36e878ca833024ca0c543795da2bf42558af6a86b50d41a88345146550d651a834b15914af63af92bca86704540b254318b3a4902a15c6590e69507e0468a8ea7c7007c00d80d6a67f0ae489a4b53a01610548004ab982920ca209fc13f0a252a4655c8a9115312ae6089811516a52a4608b8ab8951b4cfc5488a8ca67f044c08a8ace9c7b0d643a6494fa67e507ca158fb6906338f47cf8ec905b63d9a0ccc19927c520b636b87e5105a20c4492894f0f0a1edc39a542f9d421cac752542d9ab23a8420a8e84a8570b6c1718f6ca8530e141c782caa57b0e9c38792bd2601509e10092f4a84b04e418454238af215cc0bf84de910b22149805421a4324ad228ac70b0a29251e4928946a83f4cfc7685177a2ee1b9aa0ec54523ed4b564aa926d25a9506e6c68f83082a3e6aa0cc11302c9505e01d83d8a82b12c45cd54138e1a0cfc39c541187da1a52a07c1fd02264aa40b0540d821207c2a05c4b115f950260c2817d09c1501e0a48326a80b2524398540388ba2bda9e6d3cd161d4f6608493d8839f07e44aa41bf91da22620dec16d25824b520ccc1cf1afe0b5c6e84165833206f40cd416182ca06fc0b05401838a06529ffc2e30a1643629fed3e700b24fee3499376a7f30dcc1cd53f783720e7a531c35314c54fd602a8232a4c707f493153f3a37a17ec9f8c48707c94fbe24380b2a79701d49e553b783721232728d3b71f16119c7284bd797ae192c5ed53ed8c9619345dc53eb8b321eb29efd3df18314fa60c2837ea7cf01648bf53e585f21d1c1b353c980aa4f229f1c1cf1b314f861dc8ca10e714f7e542853d18054f760c2817b07394f6e02b851f08094f661ba82caa7af3c3c9a48f36a7ab1f9436b8734a31b1c3409c918ca7a71d1c2fd4c61802231829e8c89b10fa0ba29e7cf9f05aa3d9a9e6c53716114f2e0d180aaa7930c4c11953c780ea068c05953c586f209aa9e1c10105914f060dc80b0a77f007c05553bd820e138a548c11715214eee3868738a77312048be4297852e1a529dbc46508da390a9dac10505910ade35a80f7056d026631291168017048c0058098856b03dc15a53b3803209a235cc3cb0d71449601991248447114c11153b18c66485a88bc5eb222d33162f68cc48b7700ec2dd409b8052026a854c7e721514a3e0fd928ea1eb0b6c87a523fa3da48fa86cc5f321b13e4e2fa8f928e4f0eb4393449d841212728f4c58323d1156e2c1855aa75f17cc9d7425984e60962976c59b25d949160fc9244a46f166491b526b8b3649aa4adc3c712b524c610689309203082448050fb8b6a43ea9d7c03b07a94eb61cb839f02f20dfa64dc5e51935488601f847d24410966035862704b14eae2b08448a753176c9c2c3f500490bbe36182ef0dfd0c263868308a62f4e1498b53a782f615da9d2c2dd05c236629cbc7d70fa21b3c8f5538d8eda4e329c8c05708014e3e0ef81d703754e360bd84d50b3615da98ac01b26294e169c284b3097a2fe29c2ca15096228829bfc63308954dde3018402a6eb1f742db814726df014c0f850e7a1ce283c2598bcea6d34da451084b7141d4da625e84b917c54d8e5cd84b317214d865e58c070a762a22250c0c30cfe12829abc13103754d4e10080c703e14d26282850b1e614d0e1ab822ea06336dc6ac8e051286363271ece3d05ae0b8c8184e3d9c7a3c7a99fd33f20660b8c77a533f85b20b5c79b4cfb988a08ec11b8cfaa66b1b1c16552f58b72032c0f852b583fa057a958c2110c161d92940c1f903fe07f44dd527791f2234a607c5b1181d49c626485831e4548fe5438531181d48f615882e6a44b1a2c2ee52058d861be286cc03b21b147fe03b826aa3b3) (ReplayFast.packedGroup 6 0x542419cd4a10d260a9a04cc7c90fa21eb41c783930a56102404387790fae0a9c146868d0d264ee4a5085170a3e5424193895901320ce282dc605052245fa475cfc5028e514c24484231f8a541407794532a2612240a380ed0916120c052809f014e18ac82d829d0f4e180c22684090ef20b3ca068517294200742ee86b1289e23aa7f6c23b1b3923ae47586e19fda1b846c98d891aca3664284803922f11b869ca85e70dc14e567108ded269200ec8bc46e1a9861b849ca54c3927e22b49d7823b1b3d3fb67f694c7298617942f18f8ca98f3edc7c49349005e45e2a61d4c30dc2333aa61c93f115a090449e8f409fdb00b411c82471fda3f6c9a49178a81b0e243e8857327f6530ca5794a128e6513ca0654c38fba1f6c00d8057298d4fee30194cf0a8a0baca509473003a177282dc62b0c061a527e2c6f70b96051c3ee87d10fb61f249fd838f07261eb407680ef054e1a4c9dc8fc507b600fca4193c703e2168ca5085250af53f262a2835702953b661208fb48673256419c8f0304823b6219cd46f12b23f1ca868ba1298622645808b6d180a300c432827b0d3e0ce27e3cfc70a1613d482d4fc7a08213dc81c4fc5a7f652fa04cc239005a3f247e78fc71f8a545c2328098aa331f743ed80190036015ca4181f10b32061aa8bcfcf04e23eea6b7d5171ade35d42798d7eaa2f545c28584f51c1d545e6f884f71bcd52a627a8fa6a81b1f5ca8482ff280e5032a49c6b50dcd515e1938958a677005499d53fb81de03b40a395030d260e4c33385f70846172c8be87dd0fa21f6ca4194a10a3e145c0f89493016600541c487ab2951366e6df823b1b35487635986e680970834120804b1f223e247688fa3079201c41eb80f924394fce76e82411f6e47c476853759f0a3b1427b8f8c8e6f185c39b512b86520d920a3c0ef26ea4fec05381470fa21f5c1c480a5013e1f2489586f3299e475c3d693f30b32515a895d375028e1f443eb82a30f92545c3d68d670dee1bbc179912b064615444ac8fcb8a723f2aa8bc0ef26ea4fec05381470712029404f8599090e1ea42fd94578d0e526c9bb801d0036061ca2b4893978214c45354147aa260e3c153838927f6027c053937501de03b444986f7028e5456379855091271a443ee87d10fb61f243d68599090e17ec0a3937727b6224aa89c6932a05542e37b950aa2571f743e887db0fae44aaa85c6ef23d54fee9fd86870726542aa71d4e3176954466ff82471f2d543e4cf89a3096e26daa85d48326ed368e6d1950aaa1b543482782411f91368ea868da31b19543611e82431e89542e8278fc90482375aa84c36505d62ae2177c7d705de0d940a4823106514a76a80929c9b4708dc6d15507a06e375c20a904e9f973f2c82e82411bb549565da8b91178e2aa48729254a9af1bcc8eb5375aa0e199ca8480ef014e027ca6b81478d261a441ff9377028e007400d9375239e13541c48186aa131aaca8154d78d56541c1c782a70a921a449ed8693014a029c0779377003a006c1c494d6aa0f1aac9fdc393071e520c9fd82a6aa0b0a44a81c38f054d3efe7df8241048e3cea7dfcf5f04723efa801d29d2006540c11d8d8b089e3622a81cda1089e367aa80d5010482091c7a255019f3608e47f050039bda113c6fb4b5396a636cc6df840d1b6d2d4e5a9841b200553fe91f89aa9aa335441388d4ca03709c472a4d6184de406a12dcd6104b6365aa3fc63528fd399e1388e669cf339e460254fd9d9a05447bb54af842a52baa7dd377028e006c27054f98072142c8bc54ab8d9a52aaa7bc7a905fd4a1e313827300d64a1c04b54f58bd64262a79cdb104e2361aa78cff104e23dcaa5fc6f70bf551bea5f946e9acf1f443e48d66a9df12dc5c851a38fde19348d186a4a9db39fc22a9046a9d72f9453a853d17a91cde3f68737077153a63ee87db29cf041c26e54e5802e008405941478fae180c0a3949a964b2d9c5928bc8a9c743945e351bb955246ec5be54e183fa25eaa61d4bf29861fb41dd54df9e4613cc7865415972250545d554738fa21f5ca394539a90229ac53e8539150d39e673c8a7ca9bb1fbc35254db97c60f3c60154d9820204b2141c2550505535e3ee87d10fb64c2407881f10906122c04f81870a2e15ca801c40f2005535649386a0a9a7122c07854d18fde1a82a67c7c90fae5336379874ca9971bcc3a7522d8fde1a848d1c93524592c963f687250e1a468c59251ed9cf247b453e54c9813e029487e54c7830e07c2a62c1d703ce03c2a61d4bf245a30620b9cb7d178605cc590450f8e16143aa60c6150d4152fe0fe81f9145d50463af816b0f1120f63ae816d0b1215723c4c83d0f115036a0682cca0df180ca08489383e2006c0c347c3874a1c3419982b10f86221c4498b41861207141b74965968241bc4b2847508e241ca39bcca10e6d52f6a2782fea9770af489a46a98b1e1aa2a5cc3f30bb9066e089819aa96f12bc5fc49cd83fa07d44e654b5a09e1ca482954b3a09642e439590b4a96318ac33454afa81a0092a56c1af040d52ae08684e093d327a4a558a0306962702a55c343068a27224f4cb5d13d20d444df43398e1a0ce49f05363a6c62802a40d4810a7e14f45df54a98ae6061aa53ca6b14f212ac53a54a594d612c453c540d8fba1f6c082940ca9471fbc1dc54a18c06101aa4fc3ed0a95))) (q (ReplayFast.packedGroup 6 0x448673b8ff504de3dd2874c5cd28a53d0e23884631ced3a8e1a68a769ccb39947a18ea304de3e727aac4ad1349398e731827504e63d52731ce6304e2390a839c24f10ae226a6b0cfb51ac23ada74cce9908aa119c8394e999d1a113c74c504ba17a3f5c28084e71e4d406e8e8848ea02743a45f184aba1d212ac5fc416382c648641da500d91f222a2748c4571d21400e2c38c008adb02042b681869d0f13dc7434e459c8e113c7224feba1a213d479b4fd99fb252a476a4fd989e6142c7654edb9d8a3b6c11d8f0e9f9f3e0c7ea823b20f53d2e72c8e4304763a2a733cfd91f0e08ec84746ef80f2120c05940999cce3d2a025c04b01321bbca628feb0d123f3c6c04feb8fae08c41934b1d869e2a1a377c04b01320a8c35586890d0e19d4195947f07121bbc7e7839305ee3faca378b1d076a225c8c18ff315fa2b1c56a80c3043a0a1a7f9ce571db13fae76c8e5715251bbe04c94c504621bba58ecba115c2298458e8b79022a095475f8eeb04ea389a7a1ce6520191bbe3eb86ee9b533d0c6d44fcf8c0a08ba7e5d25529453eae31491a7126136b689094a2852f181414b47db8c4a189c7f9404b809654146c0404b8132012c3ed835b1f5654141538dad0d264a7472b8fbb95da502c5864e659f7609c47324fbb9c8e09cc7ac4e579aa23f2c7f58fbe898f0454a00404b8096131c1c780990fae54141538dad04fa400c1678da31cae361c6a989431b61395e7e782391f762cac72b4fcf9ea62cac7204dad851a0a9a025c4c7009654146d68f7d2026365a6d6cfcf202608dc6d64fcf9bc208e47e75013848608f47a64ffd9ffa3df2801d4cf247d3ff673f826f1ff93f2e13a8fca9b4f384c6d3823b1b213fae1398f489f57012ca828ed8898f1f5c26392649aa33eac6a84fcb8472406a7adc9431b75399e7338f5b04e6392a7d5c27304ea360a478c8f108da11947414f4ba0263abc1378faa9d2711b42298e929acf12b45fd4b2b925e2cac12c44c780960264a8287db0de603641ad82a7051a3b6494e82f721c61a4c34682eb072651bc1ab85450a56359c195877908425284a5f94f5003a006c9fd8f4b098e15842cc9499076a226c46e8fcb0d3e3fac8018dbf250e357a7f5cfbf1f9211b49434fcb981a2a14288c13b0a213b6676c8feb1f6a08e470f4ed99db2365c11d8dac9db3091c76c4f3d8a2e043a6edd04b1bb6106c82e404b9e7a4a4c1c787d70096535c04c9505247e3f2a949c7d71e7a4996a6b87daa4ab24d4a68523fa98a515a79ec04b1e7a533c2a851df80ce058a79ec04b0c560e3c1758f3d0cce0a9c348869323bd0f6628283d8a3bf4ddc1ff801d0a2e51cc2ee4937926e364a79ec38f0c7e012c1c994530bee0a9c34985c905ee1e9ca82867524aa4ddc1ff80190a2e20ac79e929d00ce529a73cd23f1cf1448649a94dc80971e9ca828d8101320e3ca82804b298a1f5c175832923ae0d927f6c4eb09fa4332791c50309f613a47914fe984de36ca7e8d1df1055383e28284ed1c1d36a66d48d930476386249bcd991b1235346b289371b093d0e7a18239048e3fa2025c7a700953f2672782391cb93f161b28d80809754140258d809e9f090c11c8fd09dbb3b7411c91689e971f443eb82a7239e1b3c26e854506c91b862fb9452809702643ed835b054e0324078820103e60a341c486930a8a1c9419595050ef20b3c3d582eb05ee012c315866d089a0a9c349869108421b826a7cd4f0476357a7a4d3931c9d3d0e7d782411e913d067d08ecf09ee3eca370c4092942007489086e08097102431f85df0b9a199c2fb94a10032006c41584df1e7a012c77c8b009e7b35bc8018bd48097438c94e8fbf29320ed444f88991076219477c8f431e96012c13d8f4f1e7a3af449b8f409e9708e4123826f1cb93d0e5c28bd528862ada77ccedd04724fca3edd50301325414a6287d7053a0d94377c2eb06510bbe06085f300764a4a0a3c5ef1f6d02660a380990dde03b407782a305de3be43ed8cd71ace36023edcef90fba1f6c01f87d10f921eb424393c703e236041c987c90fa21eb4243933b2906051c3eb8f431f92475a7a1c7d10f920e4c3d6848729063be434387d72a125282783cf9104823d0a76cced91e993be601f86890fa21f24108940d2a1600641c993ef0f590bbe34486870d0a4f9c77c86f70de6542c00e94a105de360277cc7d10fae108c342868927ce1a1c3e483930f5a0e24a8c94a10a8a54246c048eb9df23c1c2798efe8ddf1aac04c4339818249949d740999f8a026437782f305f20ce204cc09911d63f143e887c922621eb204cc0990846051a19cc3391b033cfc6d58d951b0208fc6c34dab9e96091411b8daa9e973fb46ef4f3f9e7e092411e82431e950ce63eb82110c0a473ca31822e8133513c3d481470132029ca27838f07124e542a28339018e03bca8c53958132029c04f80a5289e08c41c782a7071e0e2406480ef2a3252bc9ca94bca89f23ac3e887c90fae1eb46b3838f05e61bcc118832312b2367479fcfcd1e7e09047bd4fcd848e08e47e640999f8a4cdc7e280990dde0e4c1c794e5239e0a9aa06c60522fd02661c9947d028e02641c783930a8a520c19c40999f8a23ac1c987c90fa21eb4a72948320b60e3c0a3939529ee026415391cf057a25646cecddf1b3a08ec6c340998726520c04c53958fae) (q (ReplayFast.packedGroup 6 0x9142c9859519f21de40c4818f18ba323a635c5170b9a17242d884db09be006c203843117a2141462b45bb9256318caa385cd0bbe16ec6358467006a326caa683d5114a4454a9c8cb5195632e42b095578a2e136a635c5bb18c6551c2ef8c6b2a9a00bc6204c6b98c6551c49585bb18d217342e585df18d6122c65a8c671956113c64d8cb90b624c7c28b8c810a162f42635cc632a8e24ac2dd8c690afa172c6358465089e552a635c5df0b6616c464d8c6b0a1644cc45388c5097e1a7c6988d392aa3145c5ff4c9b8b6213fc39483d1187330e42a04c6b8b9a177c2d98c6b07a2229c4628c9a98d717342d98c6b193712fc34f8d31192e4c7c69c4c6b8b9a172c2ef85b30b5e230c4629115114e326c1ea80030852556caa88c6b24cf4c7c68a4c6b8b965582400c4f32ab116ee4958c632a8e17ecaae8c6b089e11342ef803b2a9a172c3d5866f0d2e558cab380b1031206d4aad82e3007616cc0e181cd03a2142c1eb85bb115e229c4148801118a555c12282470c3a1314071872924cd559e2ef803b2a9a17342e58c7318e24eac2b09565803e1382ab1c6970bbe00ecaa685cd0b66036426288c5114e0f5c27f850b2ab2172c1238c4b2ac3319c6274c6d9a1a322a635c5df00760f548cc88a50d2e4454aaf85cb0b6616bc245847f18e210a4034807118da09a4144823b18d555762ef95470076119c1ea8ccd233222940708697222a54e4aae555f8f5619baaaecc4b0f5611fc33755398b6616bca9c492b9256318aaadcc8b18ce3232aaccc7318ca4c7c63a55578a160b8c002492baa8e177c3e085b30b5e07240e187b518b6555c69d84630a0a24f4aa488a5115e22ac45380d901c2445442888fb118a31e4aa08595097e33046a186a1031224cc49580b11076219424181911a3a2404214807104f1555e2ef9547005e553469685cd00da476c64995558a16554a036c5b30b5e158468e844f127a22944539115118a54ec21484c1097e350c03680d90d2e31e424580b10b3a19baaa9c5af1801554627f85051a6634a49938d16aa8316bcaa0554d89e65532aa7d31f197155361eb91c70995552e69f8c7d1a42319c69844cb8b5e16c435984caaa9316cc260952307a1551eaa3840f081a316aaa3cd0f2a8b106c62452778b5e16c435984ef2a8a49dc26555458b5e1e042778592aa8733a48c48cd0aa831e042c9553f919e2382a9ec07300f22152a9dc5b30b5e18942134bbd8a2e2ef2a9cc06d085154de01c84f507a6471c2d785b101f21332a93c3db2971351e0d986ee999b16cca934c63999a318c1238d46aa4f4ebca9184c0a33316cca93442d8c4a10b2092c68723324b82061c0c3024954d625a8b4e9f5708347d55351a6a22ed2a99c6eb0de24892a98c3af0e2e1f82a97c2170c963df22afc0830abd54b602c952c9ddf1c543a64ec59d8a0b8c16c8eeea83f023ca0f552d8c16100a96cc37b25b13b1676282db1ec954ae36382c6a8771b54a1d46c58d921b143f04f8589de3e12a94c5051f4313cc7d05527a75e548c25f552594ce01845025523918e22a2a90c6bf0d7a1f82a8fc1f70116065aa8ec75d0b021e0aa8dc127025247d28f0c0c323c1453e08a853102be453c2894835906a22641da55198e261c442ee528f83fe0cdc954928eaa2f18c48ff46a58cf212d435253078e1614dc39c51239d8e448c21540e983fe018498380e8a5fb04ec38587ed0772226c41788dd12924ad497e84f70e69145609d85370a2949ee15580d50d2649ec2545219a432528aa89c7cf0a8a475c37883f30ec954363f887aca9bb1ef435354c79c4a0b6c71f45b9a9ba032c34388550b72080407891c5298e16e4343950d010e1a1c3f986af1a4e09b2a63c7d90c0e544c878917503e2531c87d55138fe618bc35754dd8d0e1fcca6e86aeaa1b1fcc3b387e10ed245d2a85c6eb23ad537632d868704021994065885529ba43ec8ba80f0a9bb0fbc330950b0eca196c2ee87f30d0e16e436294dd0fc1542e34386650196215432d83ed0042112487d85db0046137aa82c21704f55376a6e94f72a0730bca7254f7819653d610080f0a9cb021c13654dd8d0e533e3f986aea98f149402b8404a81f0d0ca0754c38c5e112aa5fc3ff293652f630387e0a953124c24794a78bee0fa2a4ec4ed0a0a4342a3fc211053549ee8e8829a90d749ec194405380a6100233fc1ff0775127e4a083ba850f19ec352886b050d049633f849f024a0a1a073d30701cd251e4a38784a8fb423c2789084995317d4654866aa8e71b0426d4feb9fd6425aa2bc5c90ba219aa39bc34f0e6d06f60fb808b0379513e02083e4a88f18b433554438cf212c43534c378fa21f14357487186ce44d2092c8c110e1047e61b804c800b0494002811ea8630d3419a8a54a84b304c60d858915810a5e31a82969a1b06d4686540b8c7e53d24e6c1fb1399501e3f5949ca7fb1c6ca2353fb867e50929f9c76928614fbe3909406a7cf182c9f352ed8ee24bb261fc20f187d4a2e1d8928aa79b1a4c34382a6a72b18149fe5393869a0d3c53f5293869a29f273ac46d08a639d2932d3cd1479428e30185dc9d33428c478c8f11d313a8e9328ea3172d49961a7835314b939fe73f926508ca11b473952659cee11cc81b4e7fa0a240fc2338e7ea4ab09d47a9523f8ca244e41e851a78c2e2c3a67fccff07a9) (ReplayFast.packedGroup 6 0x313a880cc532aae313a67bc41b029a0f7c66c847918ad336620483e487bf11a493b409b8b76318c04d83df19b21a7c67b93272202091c65581b924414406880824719794c9e2d984532a7612fc46288b4a2031a7c2d985af08d21e0425f88c31192445447d953b0b2e06249108d01848e32aa67bc09b18c616ec66c869f07be16cc67b8d01089a121c23e84bf1186232488a88e72a76170427d8d189a03318c2dd809b19ee3404394852b0bee471c88491011791471e2d985b117ea303c8afc68722a71fdc357510198c616ec04d8cd907be172c88051098fee1c543a551018b660fb48be8bcf08a6312a680c09b0b76336434f85b30b622f1c60683ed17f133de6298cd90d3e0f7c2d98cf7089a11f425f88c3222a54ec6254cf7807e10841f24cf188422f1a66cc5f712352bee00d812c8a8716bc2a148cd9a1a325a2e0c5b122bd150e27d859487bf17dc1ef869f12350f7e1ef85f70b96177c46685c10a86246e66488bb848e317a2a1c5b3097e232447d88e70312150c45d891a8a8716c4474842d0842310465c87290a86054c0db8c808b83170423688e991d231a22e0c5b3199231f423584551a7e34842e0884f11962a8c26245c18b820b8c47bc1b7192d23364668bb511ee172c236846908a631dc63883e5002605349d58c7291ef17dc63e846b08aa34fc6908afb07c923361ef81890bee172c2ef85b30b5e11341ed84bf11ee2334464849310a223ec48d88bb18fa34fc2cb85950dba170245dc5af085a22ec63b491b8b5e332465e88bb8f02165a1efc5f70b9a16cc2d788bb199231a434f846d097e230c464911511ce23eca9c8cab07be246c5da8479197a49dc3c085972a8232d40c784fb2a9e320248dc5b10842310465c87290a8615040a984e91902331c65a43df87be0f845da48bb917623a61238c34917717dc2e585df085a246c226846b08aa34fc6908afb11d2170416782e305b2325c45d8cf091d3177c216891b089a17dc2358d3f08aa34844748afb8bee172c009814d275634c2474c3e50bee213c47485b1084234e4394854109d2140c6988cc7192d246e2fb85df085a16cc48d884f11962a9e2608aa381c2317a48dc5f70bbe10b42d982451a020ef448d88c3098212fc06c86970559246e2fb85df0b964454a9c8d210b820b3c17182d9192e2a8c67848f5894a522a2e0c033043209bc11d8ce719b2020c9af442d8b661a7c2368275097e233446288cb10a2246c48b91430ca616f42e086d70c39026e2dd8c63085a31e447a809a9033450c24e82cf2202324a04dc5df0bee330404d8d431032450c24e82cf05b2324c6768aa3808222ea40cc5f71a8611b42d9884f119613040708c5a8137350c13a846d0312206469d88ff109e205c04d48ff893a06dc6494819831200cc13a85b30b5e1e0488485971a3a23fc40c932d19c647441c58afa91eb330463c85f71a8609d423685df0b5e0f6c1f088f5031223dc69d87810b2e23fc40c809b8136316a47bc5af0b362f0a47acc790066350c13a846d11ea11e468e822322861274167812f192523d663c8d430b6616bc69d849324ee34b447a8aa308622a9a47ac18f198e324a216c5bb198217dc6a185df18c616cc2d7803f085a1134243847d1a7634743c0953b117222d488a88fb118a24642cb84c1223a062406c82710caa338a216c5bb007e17dc6a18c630b5e33dc0c491c7037234ec3c088f70b2e01a403c88f51a3a445421648f78b6616bc3c0859711ee23148a984c0a38f11a40dc8d3a99ef16ec01f85f71a8616cc2d780b300d201e468e862508a610bc45a88c519ee13026a3c69f1a1d33e62d887290a82140c2748c89264e341a67ad1090dba450a2ddc5bb19ea343a67bc0d9016133d62dd8c3899bb13bc2848d07263e322266ac03d1a8d30e6653824718912fce2d985af00e210a445a88c5048a12fc8778cf2925701e405745bb98c6551c2e685df125616ec5f98c3900723354231850519360f444528cd3119e132a66ac5cd0bbe34fc6488465193e326c4628d33114e0f44279931f1a5530e65f995470b9a177caa68c3919a60f548d484631a7d334e45388c5193e34fc69884630a0a34e428b84db0b6616c45e8848d17db10c45f64c9f8b66119434f84be97e72fcc2318c6b98d632f261cc5b109fe1ca461c83d698d7091c62b4bf3aa8e177c2d985af19ea22944539115118a12fc63584252a7210a4213800300d201c42e28bf30bbe553464d85cb19aa327c6398cdd075208ec6694cd598ea337c1d4823b19a9327e2e685cb263e145c26d923104d63384642850505c6185c8bc4bf38b66177c64d85cb0b5e16c465c91c7193e145c1358269246212a45f94cf5a75e0f442828cbc98d7177caa38c9b19ee33d4aad8c6b238e00ecaa68c73090633e28e3d529196a132c8e383d099f316bc01d93af199a553445580d91a5623ec2828cf8aab716bc65c8d3318ea4ebc6668505090622ac06c88fb19f316540c480b098d7177c2e685b318d6145c49e88a7118a130406c8cf909064e2c26f4cf9848e31a25e8c5b117a133d66558ccd2332091406c8697122633d267bc5df2a8e326c2d985b1010e00d4aa683d51156229c47d88c50982038467c8cf718d6145c68c848f0a0a2f4267bc5af196a34ac28282450b26165467b87790312063c62e8c8c99f316bc65c8d330a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x318c00188cd00d2150c22685b30b6231bc62488191186233c2658d070a2e2fb4aa94543889a11fc2a18d0b09de341c2848c89020616cc2d8851709ba23e62188bf48a87178c206850518ee00d41ea88a7118a2a9a034c8cd0006113463180690a8611fc9aa88f91a12141469948f98bc6105c64d84fb1a15150e22685e31236105c64d842998de3414a9c88b5118a20646244069889a178c245848300d2105c64d8d0b09f6150c01e83df994e0f7c64440698bc616cc2d78d091a2e34cc20685052aa60f4491888a5222a10a42178069187a337a2a1c5e30b66105c64d85c11a0a342c47088e5222a231c47c842f0982150c66d80d9220d4d564668003089a318c2f193551a1231d4206954901c2314a9aac00308fe18bc466844d18c6178c00685b30b5e105c64d85c11a16239446388f924cf12fc2c9869715471de4335491b9a1231d468b840d10012336001844d12362a8c244848508f6233463a8d172a7222d4462881918a523360068c63119a4d54461911526be54e463b850924cd4d7e68c85090dbe322a9aac00d119a318c553850924ce206436f8c3aa4cf1b7c6324aa798ee206462b48cd801a318c55384cb11a2234c46288b711f223345dec8192a72312a466c5b3186a106c4664aa78b622a9c6398bbd1869233625f869711992a9e2d88aa72a7234546258bbd88362ef2553c8b9116a23ec4628819189e315c2d785950312063c61d8041198d20662d9881895472a9c63e8aa3123634e4001844d18c616cc2d88c5f0836038426088c3119e132c6988bbd88422ef240cc41b10312a9e48d8d39001a2a9a673c5b30b5e47fc6a2923109522fda551c91b1a7200345518c7d154f00fc35b4aa3801a246c69c8c5f0836000c2268c630b66038426088c3222a54e4690842108f20fa469f80410a12325a48dc003089a318c2d9841712362a8c27d8d3f090e11e463e8d212a7222d44628aa69547000c48d8417089a318c2d985af0b8223844729115118e23e426080d9154631f401f847d090e348469f842f0b2a339c883c1890ca9246e2268489090a11ec20b8c630b66246c27d8c771a3254e445a88c50982038462b491b882e003463185b30b8223844729115118e23e426084bf0d2e2334a9c80e1189523362d985af18ee31c42c984270ef2187c33540038006246c4668c2f11d12336001891b224e233286fc8c711c933de316862f0ae533166998d2b0b8223f6a9f84ca919b000c48d88cd001a318c1f59249198a23f42d88cd319b30fb45ff4cd38b662fba47ec4550026334c07088fd1056345c2818c8a91fb334c04385b107da28748ca8a8104022aec08a88fc99a7314c2818c3a998b16c45ef8c6d8b660fb45e74bd19922140c6994aaf89f614246474aab8c5e177247ec2471901233621092489033038426040f388d631f2001c0f318c6178c2d785b11872000c40c8467006a326c400954d1a72348469888fd1a7e158428b8bdc903303cc61c800318c6178c40c954d0076332240ccc7d1a622064690844f11fa34fc5ea850b119923f62f18c9b0b5e15f428283d117a2334c26a8bd2903334c463e85e3103215f4231850519360f446698bd10bae13548ba4819884a34c469f954b0ac2175c8ed9555192d200601a953911660f52001cc63001a000c2338463089e200447e8d19270220642d987ab278219bc06c8697098920662f188c31192231446788e7114e23fc26585c107ae00e440c48ff89fe142c279881891fb178c2d6862f269a45f4336867111fa005c013803d2a9a09b42dd88ff18ce31aa47fc5b1191a142c5ff480198e2437c63b47df8d561f82001c00d18c616cc2d88af70fbe000c26084bf01b21a5c336861f0bae18bc47f80b11002022c8e68aab07da2aba47fc5af27e62f82400c5e3193616cc2d78c71084e4454452913310020f42001c5e3193616cc2d788c3118a445445383d5127a44cc1e88027000600d428284f3085220643368843186a23f6377807922fa16e4057484398e234646368d149033175c3178d151a2e4c7c64547df98c6178c64d800d0b6616bc338866f0c3e175c3178697097e230c4629115114e109c89983d11a2e322c2799266885f16cc2d780710c5210ba308c5b30b5e16c460583ed17ed16ee33686710d0e1fcc3b487e107c31c6466543df8a061704471893b048a4d54679823b2a8503ce0068409081a106c1f18c488137145c2a4400d98c616ec2fb809b001a350c20d8c5e801b003407981339a6a106462d40f3801a10242e680f3026634b40a683e4826710241f280150a2e137a079c00d198217dc2e685cb0bbe11341f080f308fa11e463c8d3b24ee34b4099884f11fa5504284931f192504ce24e914319260b3c98e40f3889a3474a9d88bd1172445442888d511f624640798d2d026634ec24987812a82447428482711926338c8ed923123fd04ce2438c7911fe2062079c5af0b621acc1ef84cb09a634ec27b80f301f6324c67681b705e204ca006c4090bbe106c20b8cf70fbe053466c844d18961acc1e585af0b621894a9d88b910122354269800d0c22210a3efc69f0bbe31043ef844d189654ec88091150f02246462b8cc5090e30d2880c6252a76441c32847df8b921f7a67bc417083610242e48cf722021f7e1f2801118a61f7c62751018b9217349af843122014d7e1ff8c530a2e) (ReplayFast.packedGroup 6 0x151c0068c6308d62f541f585090082324a2e0d0e118f1151e2d985b10a8e10c45fa85c10a8e10c40348003001a318c2d985c30a8a2fea2e0c547086201a4001800d18c617042e1c5b309562fba2e0cd3b0b662fbc36a86d90a0a13bc2848bfd0b822d3a2ddc7bf038607343da86588a8f01a40018d3b0b5e151c60a8c630b762f0c60086d50db214142778509182e2d642e0cd0f1a5a324c1ee85bd8726331a2ddc5c30a8f01a42148003001a318c2d78545180212ae69d85050a1210b66878c9300820fa2034c5af0b6201a42168c0b0b6616c447c442d8006318c255842d0ac21316204842118b6343c696802f0bde5532255c0690b622f7c03485b30b6210b42b384ab17ea2f0425184c50a8e12dc60645478b6226c400685ad0a8e54644cd44c5800630c2255c5d108760ffa216c42900d3000c0068069095610b426284430892004c1f683e71a1d131621680030b7910b628b84ab0006318c21695528957318c00184ab0ac210b42628c63001a000c03484ab0b8216b45ea89ab08ca119c30085bb1a851806610931b1865170e2048550898b318c0018069095617048be84c508ce31e22e0c5610b6610c42168bee8957000c25585bd88f2343a255c5610006003463184ab0a82343a2a1cc2b001a16b400b803d18de11b42dd8d128a83480469684f7192512ae001800d095615142a044ab8b662fbc056c3ed0aa101a631b862f0c6601a42b084370876334c05684c508da11942be800d0b6616b42a1854517760f8c2558c2b18fd150e295800318c616cc2d681c9038607343da8bfb0daa2ff487d8ab314f2045494d8837105e25240af941306a22dac5cd83af0e421fd43f0454187c6343a262c5b3179d01a63178069015b000c6a14069898a02b403444c58b6616bc2198bf6885b13cc69640ad8b5e2f843268b0a80d318cc31785b30b5e304c5fb86af0fe610cc2d0400398c6000c03480ad187110a62d785b11815109e28b85612756175c26d43df85124f9a056c3df015a000c63185e3001a108489883e307d211e4013804111d2109c20d8c4b1876310413a82230939109e34f85e3264e10b465543df815a000c00683df0842109c226846908da447c63b442787be31ac056842100061a7c631800d0b66109c20d8247097e232447d95410a120fa40208c80884f02b4210800d18c6109c28483e9008230ea213cc630bc6000c34f878122020034aa088fb123e16f46258c4121c209d461a43df98c6000c0348c3887a31134234846d07d600fc63b40ad98c6000c034869f0b6616c41e88427015a0f7c23492771a52105c39484fb097e437c2a044278b62342468384170e5213a447e8540815b0f44056841b082e314a056c0030d3e003463185b3264e109c6948d1708f2480464784f70996234446284bf098a11b406c8c75037200fc03c80ac884f000c34f9327001a318c213850309d2323468a84792401109e631872900061a7c2f1800d0b66170447088e511ce238c46788c7122a24ec26584bf0c3a11342e192010dca32341718cb487bf34cc695841709d233121e8cc6300061a7c2d983d1082e0f7c25f88c911ce170427d8c6b18c6178c001869f07a2105c2d983df097e1ca446589170c3a01a499388c911ce1804213800d226210a4655842d18e110a62d785b108f215845da8c6d17b9109e2e0850309f634146858c8919a233e42b0920f020643e464c94bb09b90f7e001869f07a2105c9938c6300d211a423684271a0a342c637856118ce175c8ed83de884f000c23688e9089a003499b43d198a6091c65c40698d3e178c2068465193e4c9c64d88c5114e44cc1e891a9127a14142798035186a210c62983d109e624f462783d10a0a24f428b8c570b5e16c4240856117b9000e63185e30006113446680691a26103464d8d39084e141428584f31a7e325c6988517020613742b08d0d0921109e2f18d13081a113464d8d390b620f4445288cf099655446984069919a000c03484290a86551400184290916233403485431a16318c213861f0bae337230fc8cd000601a4214854318c6122c685842709de341c2848c89020611342418d05001a16cc6738cdb085e22d446284c1097e036434b8cdd0a2e19ac36484dd27e64b2c95c442780061134466842900d2150c241848b001a109c6858d050b6616bc6738cdb085e22e445a88fb118a499a213c4831a0a11342d985af0c3e18c42138cdb116a231426080d917e6329a2a1c483091611342a18d011895150e20685b318c6178c2a183d1114e231425f8697115623ec4529115001a16bc213842f0c3e339c3358ce10ef2164a2a1c40d0bc6141428584f31a323244695931f0bae339c62b8ce1127a22cc217442980d22334001844d0a86123c40c842918c6178c226840d09e6230c29585b30a2e23fc34b84bf118a229c1ea893d006a30d247fcc630bc6113420684f31186142c00688ff10023194aac81030bae13742cc866a91ff318c285800d11fe322c33581030b321372461cc731002345240cc003119a150c22684290006150c034844d18c6178c2d8840d07a2229446784cb103255446394819881a0f4445388c5114a44545de454380d223340018c630a862064631840d0bc611341e888a7118a11fc553844d081a16cc63185e307a2229c46284bf0d2e22ac47d862f001a16bc55185929033)) (q (ReplayFast.packedGroup 6 0x476c69841338bea2aaa034c0030b5a04cc42a843108760fb41fc84cb07c601a40f485dd0eda34244cf84171a1d1db61e7899e83d3548436081e880d30fe442a843b0862000c2d6876d1346177403481e98d7a07a4294476d8d82268c2ee44cb800617e42fa86af0882132c6848d0f082e1a7c5e344cb800617e42fa844108ca1db45da44419a2634e427384f91a62158469f4133899604cc25184408d1f11946a341338006132c360868b0d1e04cc2ee4441800617e421684410c2234146848d0f082e1a7c99346118eda1844a9d8d1d19561a7c8cc476d881a102c69a4611a22a229445a88c5193e4ebc6604441885a000c2fa85f90bbe34846898d391a86103428084f91002325c69f8d0d18f910b600185f50bf200340cacd21089e344a099c01707da0fa4036c4ab133d01a630087e110aa1c6421d85dc801b114c2328d04800701a40018c63001a10b4220813300d90036220806d001a04ce2d88cd8801b1db4631800d00d20654220861100da000c0998d350a06324a099c5b10082040c1f5813307da0fc44d880250c024b2a099c04102651db663180030eda01a40018d348c2311041f7806c888316cc006800300d20654036861108822fbc2048c631a6a316c68e84fb0a0634ec64991312402451c63c85991a8603840148bfd264e192c891476d89d234b2220c5b308822fba26ac17f0049110630885b3134a16c45fa806d032a01a4001800d18c634d427483f507e634b426b84d50ac21774220802500822abc5e8461180d2108c03645438c962bf2216c42d1a6904ce2cd8cc680db16cc0368133177501b60ca8003001a318c3e085ad03861ed4036854309aa04cc4cf8bbf244a148c1fc86010bba10ec2548855164207840f680cb0fc228243088bc709762ed491b8bcb0daa2f243fc8b91245a19fc31f88970c7a460c93c46118b5a1d9c3fb8bcb0daa2f22099c069000604ca2a1c069000634d42d88bc10832000c62d44ab895634242078c52895710642058c4880db16c42558003001a318c0368bfe8957065403484ab09971f5c3e884a3261e14a2255c1950a86079c42a843d02860fec001800d18c634b403684cb11aa22ac308800318c612ac687899f0bde0f5c01380248c2310c41f1454380d20fe40ca800d0a521f3c38c854110aa10ec21885dd002e0f9c255899e8a830784252857a898b49bc1dc44ab80d2000c69a840b1a1d10b627f8d0e832b16bc3088bc300d2000c5418c010a7634d204dc4330bb901a62d785b100d2302c28b8069119a000c0068c630c2201b669684f309ee10b2034c00318c601a42628069081223340018c630842343c62d85ef0a0a01b469d40698a8201a400685b1013606542a184ab182226e446544ab80d2150404d81950a861a1c4668003001a318c2d885171782303425b8bdf0b3212aa2a1c5b110aa07840658517143a30445e084b9246e2f7a0cac09b0a8201a400681950a86215437281e113721da42bd45438a8201a404d85c3000600342a18bcb0b320f8c4598bb48a8701a43e8857b273e150404d819507f614742e188430a8612dc25e876d0b3228944dc88d08edb1a1c3e8857d119a00343dd81c90386543c2d58ab116fe4da4912804b0d9e2d3415791b3228a20ca2a1c0690fa215ec0bf81830a821a1c345809b032a0fec2e188cd001a318c4db8c1b004a16641f18be329b6150c68384f7191106562e185b118222f043b485990af62f7c0f084b710aa1a1c606409b8a9201a400688cd0a822064295809b10aa1b94065899f12e212e44bd89a3032a166c4c1409b80d2150404d851d1086233400681c30fa24e7c3b6899f15522df491286cf14d60abc08a94548edb0034466854100d220642be809b108614743e8939f0eda1de42d5857b07f614ac25e88e311a2260c0ca897a91a305fc0c181d511a200923b6c6870fa2070c4db8b8d158248943b68a8491c71f440e1897113a627f491289c70edb1b3c08a876c9033026c2e1c5730aea1f449614541919a000c0068c630b6616c45fa854117fa1b545fd85451032170a0cac58f032923868f58c7e903315f42d985b117ea318c466854117fa1b545fd8a790a8a2eec29588190b362acc0cac1150329088e11191429087061492e41958392070c0e6819500ce486a40cc5b30b622fd463188cd0a822ff436a8bfb0a8a01a4001800d179e16ee1f188b28a8316cc46680690006003463193f30ed216ec2cc8bcf108615ec2a0817f0b662acc53c8819022a34146448455025a00f463748438b66318c006800300d223342dd8599179e4fcc559884314f2206408a8d05191211546868c6e8b7716cc9f98ab30b6216cc5fa852b14f204542e1854517f61b642dd8b4f06a20e3c5cd48cd8b5e30042d98bef001a01a446388cd13561b92466c6870fa21f5c0068069118e23344d58bbf1806489425b84bd09aa2f5450c857b0d9e032c1fd81d5030652bc468c0a5232923362d983ed17dd232e26a9224918f16c45ff48c39a0a118c68c48b9889e114468548b39a3a113c687484380d2000c00683eb007e31e422a8d1c9033118c2798467089e142c421476d855e4afa372c8550a2e0fe40f086598c0215ea30fc51d0fc118063b687710bb9170634388548a8f192469f40698a8e01a40018c631a76170468784630a0a2f522e0c003001a170403480031a76) (q (ReplayFast.packedGroup 6 0x11342188485091615ec42181e1171248549299411260a303407d850109ea1cc468a86130c2a200247cc6bf0bae17d42d785b1181649ac33848b380d216c41e88c110b5e302c036872500061b443dd81c9038622cc2fc9171181a241c5ef88f90859241e2be84310b36124455d88ff810e23f696091c89167000c1e880690b6230442d78c0b0da21eec0e481c30f6a22cc5ef859b1576234e45b8a809167000c1e8806d0e4a1be436086bf0afa16bc2d88069181611342d5939f11664384a7b8a1d097645c460648b38b5e16c40348c0b00061b0435f939f0d7a0f44608806d0e4a234c4598687181a23e6324854b08810f4603483d091ef000c64b846d08ca319466b8c8887a316bc2d88c0b0ed2000c3d487a711ee10c45ef88b50bf24384079c3d101e634fa47bd4230d82170a036c0690b6201b454048e991d2066e4b188a1077501b60348c0f0b5e16c4605800300da2aec47c8b57022e23dc60890fb251a308c0cd48f78ef216c40348003181e23e45ab811700da2aec2d78c0b11fe1c0435f86c111fa49ac9d3868729622f7c606864911ed23fe00185b10bf217d48e38c0d11fe344c64b928d036e34c42768d3e91ff16c43258b0891fb16b435f86c12a424e9c0db8c2291f316c40368abb0b5e302c36887bb03861ed437a86f3071a30445d388e912c622841a6895491d326c43c387850afa162c31f8bdf086249ac24684930c0200fc1f783e880db16c436887bb0392070c3da806d16ae1bcc474406d8b6201b45d383ab022a062436887bb0392070c3da82cf025e066c474c8b71821066e2d889b10b5e302c2d687692a6654c43f08b6f0e7e0cc4643406d822a06242d889b10b5e302c3dd85ad0392070c3da806d18221da4a9986f316ae04bc1a18c23190e1cfc3f041958686066a036c6d1116d01a603481ed019601b40ca80030b5e16b44da8a1f182a1c541f68bc3097a304c34395210fc21abc2fa862d11cf0fe42ee41958b5e01b40ca88e387da2f0a0cac5af00da01a40658a1f000612f46098687032a23362fa86ae832b07b42d680030b5e032c50f84bd18261a1ca9084b917c21c9495086f880db01b4034819509a6129a3d2c3b919421cca30fc0031a66118c2358d0918ea17e48704611976a282425d8bc689a71f3c2918540894f032c0f685ad0fc20fe425283ed0006129c30085f5085a1abc9b48bb4894f268c4cf84b912e110be00185f90d3e1844687406d832a10c41f6806903c248dc22681ed0b5a000ca90806d0a721be42a885f90bea34243088d3880db065421883f907da01a40f0923703da16b4001952103ce1eec0e481c30f6a1c548b387e10ee220cc21785290ac612342fa806d0bb910be1fc84310da2145c2e1859b11ce1e942ee4195894e01a61f6819509a60fe403480030b5a145c28e842f10aa10c45da89a30eda187c6158d0f2a4204cc35789071a25187e2d6840d1a5a30c427687e10ace34ea217c0690aa2134c3e88069032a145c251857b02fe060c42185c3273e1a4c343868b07f60fe400186d10f7607240e187b50c3e166447188e7004a2334419804109961bb4217841b150a2a4461d48e7937225ec45b8982919b1ed40e181c90f76000c36888cd11c72f2c53588b71551233600187a52146132c20695448f4b1bd41ce461f934654cc2d5419580d2187c2a281948c3f02b403441958c3e000c226876d09a606543b480690a2e14741fd88e3094600342bd85c3030605fc3d288cd0049238e3b480030b5a215447287e10f4a078c2bb461f800611343b684d3032a1da403485ad2a1e267c34383cf1856187a0cac3ed032923562e785db0df122d645a88e2832b1134269806900061db40ca843b11aa1cf425188e50bea19c2472c5ad116a234c3f0856711c7342c2328d3e91ab154403448d39856119461948d1822a0d4ca1548cd9a62344c27a8467192e00f463e419590aa0034216868729620652465c2f3226922de2c792bb0d5122d623184691a2522ce2d687e10ace34ec6858d3f197a1a7c206881988ca46623b6c5f907c5134e269876d10aa0fb440c48338bf20fa400b85dc90331a1c34580030b5e26d45e18c13214612dc25e85f90bea2f8450f8491091a029c6e3476d87da01a42698551000616bc3a38a83136a2f0c25183f90eda04cc3578c13096e2f8421985dd0dea2d641a38cfd081a33ca269c069000616bc2d686c309a60fb42a886ed0e8e2d6489a8a8316e20cc461485bb89465482269c5af0952215434383ed178616bc2178c128997000c36086c30b9a1ac4265844d0b7510be00186c10d86175c35884b709961a7c206841b18be134c674842f01f5134e36085cd07d20f8c2428c4f0082315c2788c3a81f716bc2d88d051a0e31bc07d84d3221a54e2217c5af0b6235146938d051a0e336c07d84d3221a10ba265c5af0b6234746768d2d01f6134c46988b72a7610bca9c8d4319c64b8c63c4069800616bc2d8806910661a2c343869309961ac436186c107da128c5e18c13150612dc29d8d171a5233ac07d84d311a622dc217953919be351463a44cb8d16000c1f684a3099617e41f480172145132e34380030b5e206491285f5085a132c25586111a8e2f12419c069000616bc2d6885503d20fb41fc876d09562f0a40cc5af13691db62fc83e907c6005c04d44cb9a2634e428084e7192e) (ReplayFast.packedGroup 6 0x16bc5fb86d10f76070c3da857d277210a407d8bcf0b3616640368bfd093e2e6a07dc0030bea17e407d406d800617e42fa80ad0812172c0c98063277210a42d985af17ee2acc2168bf9085e2ff42cc8bcf0d1e01b2217c0630b66000c2fa85f9015a10242e58193277210a4559842d17f216bc5fb85610afa2bf43dd81c903861ed432580930f1234c4a9b8d12885b0a8c4818a14885331f463c8c6918de1a7c40c4193800617d42fc80630b6616bc5fb86d10f7607240e187b5085a2f3c24684910b3615f42cc808715662ff49608786815b000c2fc806300d316ccaa38bba80c7000c0e487b500d21f140568429087a0fb403185f90bea129c0c987fb172210bc963842d0afa2ed493584911552021c65d442f8006018c2fa81930852129c034843d07da1fec5c887f70bf202b436881c308622ed445a8561225214e459241938852018c25380030bea17e421e83ed015a2f1c0c98431176a1a3c2208bbe832710a403184a700d210f41f68bc7000617d42fc80ad0f921f1436887bb0392070c3da92c7085a21542be879b176a2efc21780cb179649ac2488d390f06344c2a3808712c2140441d819280c701a421e83ed015a018c3e483f90a8216eca8785dd0876215406585c3a6d218422ddc06900c6133c001454180d210f41f680ad00c61f243e28003259210c4935879b10aa133c06585bb0a82306c5e584bd144916ee5df8c03097a28622a0c43d07da151c2a084d28a8f2aa456084bd13a5150600186d10f7607240e187b5116d134e5358a85097a271a21ec0ad00d21f1400186d10f7607240e187b50b6210f4964926b0f362aec60888d317fd10f621e85b1136202b403180690f92000c5ef84cf181a12ec25b8a1d1782032c92744cf8fee1fcc37c443d8b6201a400185f50bf21ed40e181c90f7602b421484cf17be22d43cd8c11085a2ffc21e8440899f1f1436892c9086249ac2be879b09222aec6088087120e30343fd8cbb174d132e28b854a887b193c5844429800601a43a1836ba93e1542056c5af015a0dac214834f175110a62d78069015a10a45e1872500c6000c3fa87fb182e1be460984cb0bea18546a144298b5e16c41f68c0a86d716bc2d88c0b11c602b403485af087a0dac60b87f50fe62ea40f48c1286d710f4056842912a222842d781c309960dac5d444cb80d216bc3fd8c130c962c2a21ec0ad08522534493806900061b443e087bb0b5e1ed421e94c1182510f63f98947182d10a600186d10f7e1ed439a84170e6507a600186d10f7e070c3da869f0f4902b6034842900c61f2400185af136a30543a187f707da304c5e184a7096e12f45f08a1f01960fe404d885480c707a400186c10b9a01a43e487c70b5e16c460583ed178602b429481e71506215403185af180214ec62940638b5e018c2558a1f07a34384a6240ad83d216bc03480030b6202b460541e980061b0403487c90f8a1f1c2d8843d086207a42bb93a703be132c1e885290c3e2ffc55d858d1a5613ac2738c912426342a1e8c4cb00d21f143e480030d8210f421881e90bae0f9c45a87990d5a0f42265c0690f8a1f2400186c1087a10c40f4857703be1f1c2d88bdf015a14a21f3c4210ed907a603480030f361f143e486c1087a10c43dd81c30f6a16c40f485ab09960f9c3a1854a899730445ff85cd0da21fec4748ba6887b150442a43e78b6230346088bff0d8217342eb8bdf274619a4324857b088234e4698921309d6325a0f4c06900061b042ed87c90f8a1f1c1f6854110aa10f421880ad0a5219cc001876d0f36176c2eb85d30b5607a43fb911b09562efc5e38bcb176a192422041e98312009c36086c30d6216c437e8539059e04a46758d291a12323c07b84f5099e188c09140ad8e8602b2034c00300d2151c26986bf0d8207a425483ed2aa6150442a8687177e300c30c84ca83d3000c26983e70a8e01a425181e88607044c5a841e98d8616b4a9081e9075e31146138b6d060646f461444d38a8e01a42dd84d31356170c91286e50876239a2e1c06900060f9c2dd85470bea45c4601873108622f5425b85c28e63000c2fa85f90afa1b443dd81c9038610b45ea859b0b32124455b88ff180d134e2a3806909a6129c2e1c3ed177d134e2a385bb00d216b44d5922507f218042ee843b10aa07b426987e08b7701a4aa943e780d216bc1f38c00894f000c2fc84aa87cf151c034800307ce170c360852307da0fe428b89ab177e16ec96288550ee2180425388330bea12322ddc0030d1620cc25543e7886210ec2a3806900060fe42dd87cf0fa21afc3b483ed0e62005c2e789a307ce19c447247318006177409985f911ca2f522ddc5ad0006151c2dd83f9086210ec03487310fa617742fc88b517a91f4e03489aa8e6316b400185470b760fe403489ab026516ee360857703c616ea2a3c069118d0f462fa866881f711b4036c4671a2501a6036872500d2000c2d785b118160f4407d85471576184c37c85f90bea22d45ef84310919184e35f86c1274d151e2d88c110b5a163c61685470d0e548446686f88a8f16c460885af18161eec0e481c3181a184c5ef93730a8d184e60886d10862170c36086f911fa17e43e940fb80d216c41e88c110b5e302c036872500061b443df87bb03861ed42be88b30c7e4dac3c186b10d7e1b044ae89571292222447c8abb0b56)))) (q (q (ReplayFast.packedGroup 6 0x158c26d44bf9e0a13d481f42238bda088a255cfc711d5129e1a3835316b9127e24f946914ed127e1a28351148d11060b081fd255110f623584691d1910ee21d91c11f1d10ee22a84671f0110be217846708e64302217d09508da41ea216c62f089110a62ec85cf0ce10f3e24794c3092d05fe232817e86df3b1481482d71e21051e2f2814686db119c2398f9c86670d3c531430995160d345d84223806609d41114307860e3a4c84e84611d390c1e85b8eaf08aa42920f4c64d0c9e30220e8cb151626193c60f41cd842651fa0e4d12921f1070e9f393ee83271c5c19241839cc640147c5826f1d1905fe1e6896908ce118c759417183fa07fc4e3416f8c4e195a08ed285265903ce106806b0ffd02b695b893c80db03e427b86b309a101a62fb9338809f05fc087400f86660ac4386875f0fca1b5c0348879128a255c91e82e527aa1ccc3c38785006e082427e85e100da2234982916d06de0db40e381c5039205bc0b8862704e20c243e18883110e17fc123823b001e04744118987009e1ffa007c537130e003c46c8845099a1aea007c04f001d01b636b875f0fca0ac419980690e1a2514399887905ca220411d830680d321fc4448b4080c74f9c06a952c804f1e143dc86a0801b0ec434887e0800701a42d885b300c62fd403685450e2a003455980030da21eec0e481c30f6a2fbc013950b0325009e2d9806317de01a42d88bf500da1c541f9800d1566009c4d280030da21eec2d681c903861ed42ee8a79022a02b46118c93116e2ff48cf87670c562fe434f8c96815b29e45f78ab30da204bc37988b717f901b62d9806300d200345598027000601b453c85b317de2fec2d88bf50da21efc0e181cd0f6a0454056853d06560cec6478b6b268244d2068c18309a901a6031806900c654b42d98bbb001a2acc01385b117ea16bc5fb80030da21eec2d681c903861ed45f783e9002200fc20193770ba61c7406891811b0203cc3f0876903272ff445b8a7881e70cac013806300061f042d981c3099e1d141e28bf917f62e6c30a81e91f950346031802707d2004420185d326ee00fc001876d0b662fbc0068ab3142a4c5c26786af090a19945fe8afd0b1e022c63b40ad822a14f4a15406d8b6216cc5fa86d10f7e070c0e687b50a5615145f78bfb11a229e2006c0630b6602b400684ab08462eea006c0ad0b66018c2d78bf700da166c5e78bef0b3a009c4d285ad01e643945dd8bf9079e30ac00685d70ee22382006c06301a24ee4006819281a303440c9c6711a2503ce29580ad0b66018c2d78bf700da166c5e7859d17fa15f401385b117ea000c36887bf0f761ed42a286f917f6481453c85d70d7e1b049cf917d01a21e0c4ae89490e6a0cac19f913516d50346236846518dd02b603185b30b5e2fdc036859b0b3a009c2d88bf500061db41f58013015a151437c85d70d7e1b04223939e815b009c03185b30b5e2fdc036859b07d6004c00192130eda335c5e7859d134a16c45fa80ad0c0229e4068882b273e1b0465186f90e2a0be43aa866e81a323dc068846d186a054c63a40d19a72054c62f40ad8b6616c41f98bf480db000c03185b30b5e2fdc2d88bf5134a009c03680ad01e6184c97685dd0e3a05ec3dd81c903861ed40c983e9008243fc98b91eb099e459c5c080d10d5d064e4d2861325da52e2079d2ed0c2600fca9383e8815b01b40139337000601b42d98063179e16bc5fb802701e6184c0bd89a5015901b600180630b6616bc5fb861302f6009c4d2806d179e22d4056c0ad0ba203ee3d3867080db01b400180630b6616bc5fb8613004e125c07d8b810f4e064a07dc5b10b66018c5fa89a5000616bc5fb8613004e4bb42ee871d02f61eec0e481c30f6a03ec068419b83361e1207dc6130f4e388a068c63f0da206ec9c782030f4e29e45cd8bfd0f0a255c4b1888911420dbc1dc82af06560cdc1928b6a80db000c03185b30b5e2fdc309817b0312009c3dd81c90386074404380d1089a029c57e8a1500da18fc24680fb0bda09c42148b8123a20dc46708cdb112206cc40f8c8501c6141c207893d201a1652214c5b30b5e2fdc309838b03270e1c38040fb889a06242d78cbd194e06cc640850700721654806894a80db16cc03180030b5e2fdc309817b00da034601385b300c626942d78bf700062f3c45a88b9015a17448be88c2815b1804099857880db021c00180630b6616bc5fb861302f6009c4d285b117ea070c0e892ed014202a42ee8afd00da120c9f992410aea48c426b8b8104d61c04012838d01a22e6c3d98b2280db018c689806d081a350a036c5b10b662fd41f98bba804f000c2fa8027199222ec6a140278326018c2d985af17ee000c2fa85f900da22d45e78439092e02b420480270d3e34ec6608d0f199a4ebc06c88ab11f616bc2d980fb15fa4ae43258c930a0e164a07dc1890a86165a013c19300c616cc2d78bf7000617d42fc806d116a2f3c21c8497015a10244d285b117ea2fe425f88c5114e009c05480fb274e135c9c240fb8f8a1f4446640278bea16cc5fc85f9179e125c20485df156603ec5cd82a301564ae401383d514f2322408a8bee81f716cc55985f50bf22f3c24b80870b622fd42d78bf7076603ec5fe86f7072a108c28b930a81f716cc0e487b51976163c5f7406d832602b420480030bea17e42e580630b66) (q (ReplayFast.packedGroup 6 0x7f40ca4c498c6a44f2619c2431f99309e2c69002934b140c7f649a383f24b6a4c5c4970b36112a1ddc98510da021c05389a31372193c4c58867113a0eec151899687771fa41dd498b832e09e4a82825513160e1c4c9486d832e21b44d28255130926961c589928ca317ac328486d8722065c13e82a507160e4c1c885b91316065c4c98997134a0d04628886d2306222c44b83bb076a1ebc92549b5819621524c1c9830b1226d24dbd4e1132d0eeea7083ba931309f489b497b842230a24b8c7350a951c0e10a82110e6a1c0c1ab94fe8e0708541088735129a53fa19aced305a63dba0cbc989181608541088213032e1a2414d829f03ce1c0c4b889a5132e07fc4bd881d113a0ed419583350642263a4bdc2112a0245824b8c989032e0a844b847039312065c15089711312065c344829f181626944cb84af13461c0c33f81cd13711c0e4c48c0b032e08443448213053e0a6c05b81e103b2079c4d284af1346265c0ff8985042a227c44c881f124a25ec030870301c6021c6198d510cca26e46c089b70afa06ec17b835d0f7e0d9a381c9890422084c14f899703fe2614344829b016e260c381881d113a19fc1dd89b90fc64a8233fc7e90cfd26de3f49313104a264c59289b4839b1fcc9504197832e309c4d189b71312302c7aa4197832e26dc61389711312302c25a89a4832f065c0e68989053a2c941cd8989187703246204935a9a224d45ec41cd832e16644c480c9039a012c592829d072a029c100817b187526ae9208394832f2624064829d032e26ac620c0a729e930ee011801726ad26ae4cb8c35130626dc0fc898901920734917889f107626d441289b90096262c96d89aa832f262414e8196987336a461ac9b5186a260a616c04b0729065e31f80210bb22624605844b032e124c4c480c9039a08440788201185a16946c0804b06b9065e04380a7132e26dc4c181f9245e227c41d89b502da065c61ac5831355254e0fe834d12a530ce109825a986307fca514c2d842a084410981d703b221aa615c215042607540ec837f0fa20732614c3bd1b01309e108929c98470844610c5431a9e353260fc1e70535303e05d84af24ad03a61a680e89817035434981cc981304549384bfb8a3a1012592c18516492fe6346829a8f1b2abc3a8871706b91e2e3c687af0f1524a612a867b12521a825f9c2c106fd223e13c8867111d2fb628b881097bb18e46a24bd18482091c7a348dba60e236c28a4bc585120a9a5dec73d0e861f825d8cbcb155216245e14b7f8a0e13d482a491f8fae1f243a5491b9fae42f448d891e92831fa44a083b696e313fc274908289cb13ec27c84e5210d2dbe2c1858f182d2d060fc81f714012c9610a82130eea0dfa4a9c7ef12a52c8e0fe921925692c562f783d6957708cc94e4ab99df235ba557c7f70e952aaea798de0954f1c5c3aa413f8e1e04fa551c7f12999096e6a8825a94c71c5c19345138992144c0e291c28c2305b42c3861091db1c2c4768966949b07f4a5144c78fda0d44263413f899204fa518c64b24e5276e31f9272936302e4071499b8aa6169a4c3cf7f1ffe09bc74049638fd20eda0f2c1e50fc107be01d85f308ae4cac0f7495785fa0e7a4a6c7170645251e2f582730ca644e449e49458fe2532a49dc1fd069a528a48fcf2f09ea432248dc52b2095245e3258ed8922b0c5411945438a863d22483cfb31ed60b547bc4903a19613d479848ffa18e422427990d691fb0ae40c948f99bf644ec084813491ef0d6438b83af064a0c8c0f5814520b61f82475c6c909b523a62a2910891cf163c55848e586ae4cfa471c7e10ad61b923cfc79f0f261f82470cb470a7e292a469c47f10a92346a9184c2918f3c0c81e84f520ad230e37a875091770ae41b348b98f2a452a45acf1f09ea42ca1b7cec506dd22ce2fa874a91570fcc9bc87ba8c5718ac31687e0910f1b043804883952228c408c8a4c90ff15842d248798dea17ea437c4a90e391bee2e586fa908b01ec03e863c90671f5c3e48752887f033c21f48238dd61bc42ee44cf8ff2133a40cc3b1019a02040f84801a1ea40b23e9cf1109f63c323e1c6070e2a101a217c42f1d6e10bc3e18ea08f8311943e047c3885e119474547c188a641c23dfc71706511eee38a85288f73120c9b647b5895e2e6a3d9c03907a91e9606580c5088d13661f981430a5213642ee479b9ef61ca47bf443f887e21523c4ce4f031e3b423c3c687294105361f2814d07c51e0e06585c0800b482400247718ee2019403389bc8ee3276c0308a368e6b1c8455c436f86de3e32398c73f0df11c760e491f68def507c4ed463b810618ec13446e58d8a138235dc2e322491ac62fc87008d1f11b4816868f08da091c7b3468f88da3722334c6c10caf15842704623a452039230fc5cb0bae1c02309c5b725050b3636382cc8c23024c65d41c1851e45fa075c3750599039607281c101d5177e3f5889b113a252449394dd0e7116ee1d38139101d16ce5428a75095a29e22d8c7e902da162465d45ad8e360c9c19482bd06cd165e917816b25c91656432886c8a8f11fc2544543848e3f220e3c21d038d15062e485d30e011346117822d0ba24eca0e3c75f04aa13440e381cb06e24bec18544d584ca01eca4344d184aa1d7c140886f10da220444592d706150d561aa93ee899f0d6438b8752899b) (ReplayFast.packedGroup 6 0x338638b8e3c979b2f345778ae70c922bca5e6d3ed176e193c5e64447888e111431b85768d7b17d4659861f0d7a1afc3ef866a99bf1c542a2875299bb2cfc1c28b34930b261466dccdb02b2054c7614cdb9b0e05546b24985a9fa3642026c04d1309242e026890a8fbf01343ef4bbd809a2ef266cc04d2a55206602688188c57013431548e3809a238a372c04d0dc91e7e026879e99a7013495744d5809a1352166c04d05990036026800c99a30134a734ccd809a4cd2664c04d29211b1602686c4998b0134a904cc1809a52fa65ec04d2a6132e602693528e4f01343934c7f809a31fa363c04d0d8d32d60269104996301349744cab809a4bba653c04d22dd041e0268106994701349454299809a0a623b3c04d0ecd328602691d4993f01348cf4c9b809a45aa64bc04d22311f8602687e083e301340f849a38fca510241ac1f9106a268a649c04d0d8a4ef24abc7a712ad324625492a6991f01344c28402991b18ec9184c8b8d3e44fa644d2f117c9204e8a180331025321e1de8364990b17bc64246fb8df63e4a642c2db1dc12d8e138816e86630cc45b14a5b868e0d0452d4c8187220ab2002c0390009311e01c81231c120f4a621c0e10159047e2f882d92925013608f8c43009930d661a8bee9887086c6238c4298fb2dbc55e4c798b02160c5628665158131de5d0829d164d208605d86790c96208263ac013003e04c2639c4b517dd127e24f8b9714ba0d2c59c4c7197c22f9c2c08bd498df175c2e6866c98db1e9c3374c6b80224e1a4edc9db0d5d31a61f283e3002217242014935869e185c49a496199f64d9a465c2f91195144e4b0889512ba237428947df8d5a1f7a633cebb04de407a61fc65d0cc617722dac5b500961bcc3f887690f5a1f8461cc65f0cce546261ac4b518051bd637a86ed0bb9308e1518958964b06bc32a494b8bde14142378781100a252a4dcc481278126de070816093671d5c1bf49af9c823a0416c8e6e93330b8c77649978ed24faa3a7c7150e9d26567a882731edd26461398fb8931f14dca1e49818b3605ec4c0498d960228f42988b089317166c0508439091d261602b936e837b16240de498382ee06ea4c0c201235525fe33c91a292fb034c012486b844e21aa4bcc7e90c9e4b52090d3e7095254b2004c079007e11f405792210bee18bc33885b90cd900060008009024125de3eb87c90e9925d608b83430a6204eca1083b492df027c078494d80824c72485c6032979073e0e7878ba4da1e2a462d265042e1c0e4858b5c8ddf531c72943bb886226d212bc14f1309092e10a821106ae253210fc27104ea39520f6ce3b04e63cea0f5c2551ea507367e0826f1cbd053e0cb897504aa07ac0a783891325053e4ba814f04de16dc13881cd032e09f41de82a5054e0eec1cd8b25042230d42d28eb10476396a0e6c19704fa0ef415282a707760084108801701663b64332898a829f065c13e85b7077a0a940f682a7077607ac17c89750422053c0e683650e063ea45e88d90839b065c13e82a5054e0eec01080170166247c0e686ee829f26dc17c82f70656065c12a82570422087c381899706ca263c1da87f70e96087444d87051c76215c440827304960c2c0a788c4843f0b3c0cb821504223ea47a38f691d9a3eb410f80f70bc61ad44b78c3e83d708446c0819704fa0ef4152819704fa0ef40f583bb054d07b60cb827d0b6e0ef415382a5077607ac0f689758422084c4b9cfbf1b36360a0f5c19704fa0ef415385db042a173c1088d4906ce0e541cf871728ca0ca40f5872683db065c13e85b7077a0a9415383bb0042005c0f680b312e60e6c02581cc92e716dc1de83890ddf065c13e82a5054e0eec4c541ed8b6e065c12a827d077a0a9415383bb03da08441098c231cae3b6435594c50b8e23144b98389164a10a437784851b52260c4dc46ef84223b641c48429164a00742ea86ef133226544c085891b52234c2034973873625fc0e6809313211bbe0fe82f727ca0cac29585db042a008c108821307122c941bf84e30f9e1d5c19483650e4a1bbc0b18ef9135e260c93948c592ea25cc4bb8389164a07e44be89790b1220920b1c1fd02c51bbe09c813b13660d5c4c645b7842236020f6c21504221cd40f68d491b0107b610881ed118a36020f6c2111b02084410a87350b6e065c13e82f9077a0a9c152836507761fdc38a88e91316012c92183bb0422005c6d48c350ed231fc0f287ad03b607b42bc86ef01e1262e108839b164a169461c48c58422085439a819704fa0be41de898b054d130e46284c2931744241b2497b93161242436c73506c91efe38a85450ea907960f181e4877721b400e82110baa319c6c0897b18d21fdc63583bb014e53143df835d05f223a420347bf842a08443df43bb90da2614108821308523b641dd8e5698d74714214917098d3080463483bb232931a6108821512f636041b287350baa00742034c67840217541dd8b7181e24654a4544fb89f62dc20f7c4ed03dd234e06588d291ef1fe447b4c65a1ce4d42619cc331b552fce0be8bf291fb0d5c47e4c6385fa483a266c6c9099903ae08480ea828f17cc0a3406988f601a262fc48b2781316e388950a8d1701dc96c443f8d1610fa626c0031899315e0018d2498a7000c6584c5184fa065c8fa4c4f874e4632625d01329c51aa60fa86a8832b))) (q (ReplayFast.packedGroup 6 0x53149f38d8109aa44aa959c5d1080d4abe1cd839f05720dfa7e2cfc511770c9c45d8328a5530bdc6a44e9788a63a5a735c27104ea39aa6cbc2451b2d4a960ef918d013a028c93552a186260d9294dcc9728954a460d1837507353c1e16786fc9b173c1c6c5524ba496096a946cf7d1bc2091c833528b84b6492c73051d582020bc409844d586e6475426a52839cfa091c7204d0f9a1e0e6a93cc5c90ba61be293bce05048e4302938cd59048e3a82937d50906cd49ae87e8364a4cf0bac4b85265873e0e6c930c2eb228948fe2f585050f0248fa92ecdb704e2363292bc1c31cf1308e61183651cc14956390854aa4a71ad47cf4b1d963a298273ace7529d9493e6a98d8704ea3782660c7f70e961f64660524b8492090c6b092439c9e09cc7af4cc18fee1d2c88487cf198148f66c882751ab948de7d482491b213ff6117822d0b924d72730cffd1cc209cc92a4e619c8209c473052299b02258491b4379a4520de46475237994208ba916c1490e420ae4194522984ce09942e89478a437196c3308765216d371e3ca862d0ce12a0e3fb87950cc23b848cc4a2f9512298454185b1145d34d66e38d3505be3c7a90cc1fb13a548560aa81591ad13da66888e1c9a97352c7b4520b8082529a904c07f278947d61b982c70bae47fa8f1c26106e63d1c194518d873e46341cd51d584020e6a88cc07f04d5136626c93a88b5b0ca42d687cf23f644628d5d1ab073d1ce63f587388fcb1f9460d51c98bde17cca058fb8a38f331437f477386fe1dbc3b94f3389fa3cca8e1d1e3180947060898f00a36714ec5a851ab85720e6a8d4c2eb05ee043a8d1c76907353f1e1d687e11937326c7e3519f8ede0dfa8b0c7cf22c13bb677684d4a33354643a5518d85d60dfa74ac44f1d2945f63d385f522df18ac335516b813a4a4288fc639223d458631e8f46a28b1dd49f4513d8c561dda89bc6670cbe3d1a899c5d90b9e19aa784c0191e11448e0268406a23f0dec133511b8d8a137a88cc37f0735443621a8854a20f3d2445c84028a4f149c25281f09533022c54c510593021dda670c7f919c144060268404a1ff33e411650f5840206ea873c7cf06ee0ca27b7c7971edd4396a1184daa1c31a2413e81970762437e32d87f3217b19843ca90b79e8e1f82852c7cf06ee0c92851c3570dea1d3284ec051046530b6616839aa1073dfc7b182db1d8538c61d887e10e4238c282fc0a31c79416e193832920af0bac1b3504b923e20cc37a835c9e4f3df47938f04a053108c2a294a0a04f1c5c1ab8aa2a03f1fc465e50138d1209f40cb83b10fee54643f0500d994208ca802c7e119423d1c1195003862a1f827f6c20706ca0c4c0f84fd7a1f2232c8fb4fcd8a0e339a7e5cce70a164792198cb3f06622982459c7cf11663f263168fc78ede1772665c61319950cfe525833f16613f063f281bc9f7f154477785489f6317dc6d74fad8d1209f40cb83b10cc2327a72fc82312ed1dce3b985dc9c630ec4485918a9afb397c6be81551c29352e7188d4b02aa35727c9c60128d913d627a850b1d553e2e3628f81820e137a71cce2b1c7213cc7174f6f8f461f827b4ce311aa53d760d882069eab0de40d1839a90ff16ac43f84909ea3142c284908889fb140428184fd21253d2648584029e8f1c7c38d85dc8aaf155c4e34f3d8c023cee06885789e7314748fb4f2f8c6e1f82793c2d7204d3c4639f87450fc13c3631885dc9e13007c0a54ef986f201fc61e4eed86f207c2628c1e103ce314479e918a95230e248e848839522220c53e4ee78f2a1e843f04ee18e821d243f04d6b80965172293c0570a4d048e6b58122816b02d43384ecd8fee1bd4762d5190e99273e049808f139d3aeea178e769d3b2154a964e939e0a37840a9905e9d1b18ac3cf86709cdf147c2114e6380ea02aa48ac6091229397e0ac81511e59396e6dd81511dcd395610d8c450d8e0c6c31585dc834b01d40d24e4d8e42052466492f8801300243dc4e3d846605dc87e81f091a317ac23288d1127938ee3e787c50e993626a0d8e3b1b12106c7c44e3b881a103c6ca4e238a420c7c0a54e098e4e459c2d04dc79a6a3b2264fd519193d36ae3cc8cc49b3716b41b24d838eaa1d442fa95189aa303bc07681f0910f17e444349bb9aa2360c4df81191375360e08a8117139535464e289ef022627426a3c1e103ce043a6a1c7650f5934ce69989e09a7f0e7c9fc82fe8017002c42748e191c22d7269dc0d10aed138e00d84e29a7318042b9400b8062209c40b800a9a6b0b741708f9e9a672bb42598afc9a5b34b48e84b3d8bda17c479c4a49967a292419b8b2e9a63027c012481384ea204a696d30b1c2134ae36382c8896312c460d4d2989622aca692cb47169e12c45ad4d218c6e112a2b7c56f03c9347683983b89a332ff42598a249a2f1da40c34d159f32063c7234d139eba39341398fb09a1f06040be80248a4f149c9524d0d81021122685ccb92905342698480f0850719ec1414d07840232aa618c06103f60d349308c309a0b10845f649a38b1e268a680c5f3282d33f6628829a99f70a2431d4cf980aa01440f84cf3821a1b349594c43805e119c6214ced895a2bf2675c5ef241533a616d82b49147142c4518e091629050e29481430261339e6738ce91e4e14147844ce989da13bc7884ce7a9be3cca671c07f03e1) (q (ReplayFast.packedGroup 6 0x4cc488f95190fbd3b7612b86bd1d893a0e1c391670b493916800813914f92dc609c8162885307548cc426d85f21af20a7c6630cba19940a781d585f24b3c35e414f8fee053c8cc40238bea4b3c741401783aa0de4617837903aa05f43fb82a10852005c01181c78e9a38ec38b92288047021c2fa873d1b8e499a00bc37903aa10a40e380172296021c136817d0e821f7c6e3802311674f6c6a841c782fa1d1c3a0854502fa1fdc15093e7065607540438379002e452c35580ef1a7a09b43ef90bd080e1e0c9a691670ad60e5c1ab81c688c73b746b741c795722ffc6038b8516da2c9c38781c6885305f43fb82a106f21aac21491cb197a48a2214c37902fa1aac0ea808704da470c0be8379002e10a48a5938308460754077808704da33041bc8783026642f4884840483ab0de40ea85f702fa1fdc3558dc7197a0a84914817d0fee0de40ea85f71b8e1aac8c087e10e2a171c00b914b1f6246340edc2012245075600b8b7104020e6c1bc86ab229610a40be87f703aa076c38a8eef0bea3f1a0edc1d51c8a4b042a441d582fa2dc40eb801704020e7c1cd88fd06f2452c3fb82a1045e076c0ea92c10d5610a462e81250e823b848b3837b0a92169c28b839f05f2118a092c39f05f20e6c3fb88b3198204948c64e4586f21aac0be87f7239632f472250e7a146439c1cb4b71a5820de400b914b16e14b061bc80172706452c0be82a108464f9c2a292c3224608046c08c798b561d1c9328c5d09b6118e63c929d1b5211ac2318f4aa247171c8c091952245470e2fa8e839b8e3c42228c46b08a2118c741500182c629f2733cc97025931f6742826f200131e693285ab17c2399c7e58bd480470df41cd817b2369005e63e808706f21e54330865b0f4e05f43fb86ab203e31e447491c30fc2546400b801d0046323c0a58d5098f30de43ca817d18fa021c330865b1a4e31e4933c26d0fbd31f61bc87950cc2196c0be87f70d5646043f08c79829e54622eac5d518f231f22eacc070baa30028e1cc2f04d92f865f08bd50b062ac26abc5431aad4026804826f1f3142f60088c8f009905f6151817c957f18fc1da92730fd2226449287850baa2afc36a8c00957f470c55f45d58b1231e455b417da17a05f493385d50e3e415c305905aa20b44141cd526784ae42f40be83790cc6197433283af1e8e415c2ee905b24ce029c1cd876f0fbd499e1bc86ab0b8e0a84356917f1f8e32e41cd51ab86ee46dc1cd839705e2260282bd4c929890c868bf8011191e33e20bed0bd06f2499c85e905705424f9c1bc85f70ce218bc3c18fb108520ebc6e387df0e421c7c151840702fa0c441905057854642f41bc9057084646ac933c14f09a946ae15093e702fa499c1b34321875e0de40088145258105f61bc914b08520a849f393ef258646ac20380cb0f060c8410094f7013a028c0be4321873e0e6c15c914506424d34a6251ab875e00440a28c8f064232e48d552c3824a4b8400c8406a0af053c15090bd27ce4b0c82b8d80a5870de426a914b05420ebc9f38735080a0ffc0088145024a4b066478cb90b594aee66286f8a56f43e46c050bd85460d947a64f4386fa0e6a722c2a12451323e9e385c694cb3fec73e826f1ef5290e2538a4306820d24532417d875e135401290fd02fa07c2521cb5d06a60d3c5214a2f8876391235bcf43209a119c73d417d82ee05f41cd4181810a05dc0c0839a89ab0ebc35686ab0cb642f21bcc2a127ce3b6426a82a106f21fdc35794590d0a1a0c8b887cd0cfa4f9c1518a2f256e00fc35b8c8f03464f1c9488c2d073e121c8a292bf1b5210845d84c8f81de323c95d8421072e4afe3a582f910651ade01f87d10d6e029c0dc91032a191ade025803f0fa230b495d81df278e0dd424383292a1a35242fc86b70ea54aee3e880ef1aa20134647837f080e108410a814920954ade1bc87f70d5e1a1434187d122e21f3426a80ef01da19f415093e7054635a40ef81a3185a0dd40c283292452053c6a482f9209617ec9cb851729d135a60269029191d28be26a82a106f21fdc35794590d0a1f448b887cd01de021c33e93e70546102495b8f49191e00fc00d805703464f1c1f4944b185a121c2e685f906ea4514a04950d1ad253ec3a683290a560cac5178ba100ce058c09c8b6ca03b2ec46d447cd8f9a1f743574d699ad2407413892bb08363b247cf85091f314aee7d18ed109e23eba80ed01d08363b94807850920114076774901d0a1240526b4d1b91aca09c46b452b79b1209c45a9437985463d341b3836506f2135433e82a127ce542482d80570f0e1abc3e287f3029e4a92611d5071846106c207903c9e9b0a84895437989aa03bc07682a126660de402b8eec86f30a8426a9333042601dc1bc8d450ba203b495384071e9a03bc7764f4d8ce600fc737437989aa0a846a293330ba203b403b92a701de0de226ac4d505424f9c76c41cd839a3d327e2c6830426522400c94a126ee15148148fc511d14ad617c8d488cfb1f1c33e4e578a96108a468c40f11a1308e6e9840d1bbd135615093e71cae531426a86870d061f243eb82a10426522400c93772942308c81485450e963f162fc88aa98470a8426a9475298a1f5c9f382a31f89135635787c70fee531426a82a127ce0a8c82d8c2289ab0a8415186af0f8e1f343f987f709a944ae9f38d8089ab) (ReplayFast.packedGroup 6 0x4940edc02307ee4922011c1db00461fdc1fb86af22e21a143e6948308051f3601182a303b61fdc3578c3722e20a842e394c51f8a46320edc023024b0fdc10087f70542005c35791710f9a1a14190804fa86e4a72011c2a30542005c355914b00460494027839f18ba4d0c0ed8b010a2e2ae20edc3f70a91013e092874122961aac3fb825705460a84100804f075e32f4315832121ce079ca6281450941013e092938322961aac3fb83f704ae352417b82eb070e013ca7281a31165013e10087410b8e53148c0804301e243d4770862b26121ddc2b1804e824b1aac011914b0fee0fdc884874b0fb2076c092948308090496150914b04ae0a8c2e3812483b708040ed81a322012da65708a3d16e22b52584c6af22e24dfa405c7f7073e0be44054abf986e4eb22d0c5670b412abe5888a3d161e2c04a3d8a92930340041c3857d13010fde55782a306ce0bac1b282a107ee16b69f3873487ef2abc1fb85ac93032c445878b0115b21b543af89408b5b095c15182a10cfa30dc4c043f787ee16b42428489230219742fb8aaf0656005c12b82a30d2e0d9c1b28ae105ee3d1c80087df073651bc3ab8775157e2c422d6c3f70bee19c431787831b5e371c8a586ad0d562abc1518365075e1f8439085ad080d2b1e23d8ca4955f0fdc00b82a30fee2da4357867d186e2abc2a28ac712eb2b8451e8b0915a22c040fe8974958f0fdc3fb8b690d5e19f461b8aaf0a8a14ac00b867506560a8c150835716222b8451e8b01158e51ac1c38a92958f2c445708ac716122b5456c87e9043a4af2557c6830fee0a8c1508aaf257e17e438086c3073e4eb41008d45298a31225b4c3f717524c941368b6898132c44580858116152ea61fb82f916d317dc3fb82570546108455791990f9e1f64318865d0c5e1e0c3e185ad802242f4647820123190fde15185ad06ce0a8c2d6839f072e05e41d6820107ee1fdc8b886af0d0a35a255ac3650b8e5314a7b905b0f9e46322d6c3f705f20bac2d6825705460a8433e8c3708464f9c5d48981a7ce0d9482d81e7298a05149528d4500ee174495384068b5b095c15182a10fee23a48b886af0f9a17ec81493970032006c02b84dd291249940bd8cb887ef095c15182a10d560fdc992839f072e08040bc842327ce01341b382010e823b846a483770652079c25094c488c71fa43c2926d25e50fde35686ab04ae0a8c150869705d64f9c231866313022da41f883f7187e16b4a7287b9014e122c3628d39156916b6150801925c20fdc2e385ac96d30a8c21182a127ce1a5c35586ad13022ea4175825716d2181c60480ef01da4b8ca7280a7013e029493287df073600949358c9306fa46a2604c69705461aac35682a127ce260417594c526060d924c0c42305ee15143a0898120020e6c8b38ab488c70a849f3842305d60a8c8a5846317524b0c5b4801100ae323c2d694e51a1516b602b82a127ce095c1519181197216b25d4c51d2a112da6355825705460a8496184070f062da407794e52a7a4d34932817b014649ac97a4b6985424f9c12b82a30b8e5314a7b85ad8b5a0d92231d38322960a849f3842305f20bdc00b85451602118c203801b09be2ae2231d14b0542108c2a292c327064f9c35582a30f062da4a72934d1dc2159c2b5846296d353dc63c4b17a0f22ccc74442bf857e0b0c1ae4a9f87e60fd479e4a2f81a215d2250c09d014612824abca630a952396a9e84068df3198432d86ad2a323b143c787de8bab17d437c44a1875e43f401281f102120ca221dcf0903e10de62fa92ba83df0344686417d803e20aa0a7c43b145e390a00bc2a3029e16dc0a7817d0fee0de400b86630cba3b146c1951909423ec415086650a9207bc1cf839b05e6239476683ad228a0fe43ef85a506fa2c5c6c044a184ae0de40be80170cca19740a787bf1f621fdc33186972a323b1436881ef073e0e6c4ab82f3075a45143ef85a528e61d5c47584a128622e845308a9f174e30245d444a18b4a51bc2508ba114c2175454f81151e0123ae82b88fc9183377483082471ef112862d2863f094217544a08f01158a045460341ef8fee0de4331865d1d8a546433280a723021aac3ef8edd198a0bf41c39104829f095c0be80170fee0a840a7874106f21aac3318665118205f400b87f7054207bc0a785490e820de435586630cba199434b835711d60e6c1d691671d063f1c770837d07f22ad458bc22d21fe004400c80ef298652a2250cc5509412ad62ea8da891d70bdc0538201238a0e1c8009181298a171c07884851dc232e40628043220a4c54012414f829e0de20f7c17d002e1fdc15083790cc6197433286ab04ae54640f788c1872e0d747e38cbd20ae46ac2a1d3e7065112869398a8883df0de400b817d04ae1aac3fb82a10cc6197417c919903de4cc488f8ee083df05f417c88e905d60d5c17b83790d560cac3fb80170542198c32e86652a324664295898120020e6c93283ad1f8e3b841be88eb08424004a37863f27ce0fbc6d48ab9174231541da889910ca128404384831aa209ec09b81630472091c7ed8fdf1fc607bc7e144a1876a227c460848f084a150c5b484a1162d150e1da889b11ba20bc62a8e45027249642a18ab502bd400605385c721e9260617b848b1d06234c8c094c50b8e0e6c7708cb9130246dc2034fb185420de4331865d0426)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d48604ad9952605ac56c4ffd8c9a3ff2838d2531ecd41b61bd8396a0873e542798f9e9f9f005c3374a2d8232045c5164f4b854a48ac156445588aa2f52153c017054d2e66187837503e111565ef853114e9053e5cc8455029d39463f38c0686db39441b6445588aa3f3a715ce2b043111567a5823b08aa41c2815c55f095140969e694a09d2311c47485001961212427fec09304f1026e1f7809a9fcf462c5fc4fdd895247da0d8c1b1034e07c27eac1af034607c2437c86f27cd339e3eb916097530cfc5ae4109820a0422557caaf19ce14245d44fd38e2e1d2a577caf10c2e2bba7e6cf031ef60b5c8124ecd8bea18ac3c7866a96733b346014a5d94ba2ce232bd3ab0bae195a2b7c56f15052b26564834d14652ce6523834d16712d265ae861b0c2e2d227e5cf2f08913f161978a56946b0d1c1a08a3487334e9c1cc4f0b8cea36b21b6cf8306da391a721c7f10e992d169eb8f0b1c852a965348b4502262a9252ec34706822972797c6331e5d3486690937f19793f0ea528a848c6f18cc31b8ee09d0b158426e445f9d0a117c8364bad96b654d44f84b379f921b3a52dca5b175a2cda7d8d01f06b93eb63c88e829f5732f48064f518a622d5a7a6cacd068e28e27a4ccbd06b93cce1a38a7c9e2f0ebc38b862a9c5700ec7154f0ba7ae4d2428390dc9d8b1fc47624c93875e42da199c71719250c2619983089de316cc1a694989dbb10cc2034ecd950a14c46064e2b806600dc7154bcf941e2f3c25a8be29d2b48c41cd4e838f9e1f143a54e5989da4322694caa91a522b02405c7f110152a8e55194569c8b17343354b81896a2e022b1c56b0ac6123a721d0970a12423a711c1f5022a163ca08498f8fda263a6ffc14120b536f689b8da780963b9a6b5c93122164d126a2c0551c45310e2078c4299171784645497f895a25fa4c7c351131d25e62c289788a271604289494788e6251a297c1fd0a5d32e60fa8cb89a6b140c7a84ca18cb63eb25b1c0171ad5228e01c88a292df17b45b140c5818a25ba3c1c7ef19411b2e36587829a1f00fc9f847e58fd61f9261fc257187d342e2b084790b96112400f85cd09c1341e330865b04ae1772011c21b0045332e17193989983005c15248b783ea22da056c02f0159251e31389468a5f14bc97e4cb98276453a263c53d098d32961e48faa99431864a214c93a8b64be2647d44d255d31e625493e697333f547e984551cb12e5e25792f114f214dc5fa4b93972e2e6436a8b9298b3162c5624c498b222ada501c35314051f4e27c8c4889fb316427e87d287a700e477883d298b3422484685091e15312627f8f3297a334d498840eb81d60bfa5d6c34d1489265e5d78b950b162e8222dc451213e3a7c22d907888a311444cb4ba989e23f348434b718ba200648bf4a7b869e0d3453d4b1d963a0d341a98bac9573516c92f4a7f86962e8a1a2c345068629fa198c6b7157211ac739432d86622dc4525832d14a92dc619b834316612da622c9042821304240f84b338fee1d3258bcdd308e6378255cc6b7207516462c68591180d07e60fc84c58fd213124aac7e91b7a255255ac6730a512abe8f28fcb23e6339a541c1070dc9265e58b8b331d292606a1a8a3f28d22b924bac6610fe647ec3b286129167332c3f0480baa3246643c787e08f070ddc16344458102111237accf922fd16e604e80a30049150e1bb82eb1999078e0bd81e28a4f0e7c683839689ab2c0451e853b15d912861a0834f16b9049e093812900490fde6d38bd11fce08e47d441e383c607940bc913c834b00fc24381a486430c84572834d147d0c861a7835314690ad60bb8d0e802f005c7a642a38d061a1437a897685434c2c7ee9144809f086c1178023988a328200bc2a1009e008c3f9832b002e095c15193e5056a0e546a483670ed613543d69171064215140a48ad10942265c1fb44a195da1f341d6943715ee168c0c28d5118d245ca190c2b5002e0a8c4ba42b58546008c3f9825700960c8415a83648643008c02587f304ae1abc190950323010fde5708a93161620d458043218d56196c3d38a8285430a8c01187f304ae0a841b3836500960ad626a86ae8543095c15a8d4900961fcca6b8c5b0d5e1c4c8fd404f80460a8c1c9836707ee008c1c98d49075e005c12b84d50e8e16e410087f305460a84357868528ce0c84027854512e90fde011839304ae352415ac71723ae316c3c886f123d6407a092c1a31aa1008e01181250546005c136caaf15c1076e0338c5480470494151801704ae008c13683f7073e0d5c29581db15d909b63fb839f05f2202c3a5865d0cc65462092c0230656005c151812506ce2b8417b8980824b005c15183f700462bb40539181298a171c65c91c505420494295874103b60d5c1cb87f70a860ddc7a441db86561f345b441258fee008c0539181298a171c65c91c507ee4ddc357826d1981008e1fb8023024a1544151836506020d9c17582f7059e452415080170b5a14cc0ed82a305421e0c31d93e724ca2ad48ba94830ba21012092c2a300460d9c17582f7059e45241b283f70aa20a842d685330602005c09281dba86e3e5c85c8dff1e2e40ac2f882b5005a3162092c201075e095c15080cb0f0653dc9f390bd0346149c25040238046076c09283f705420a8c1cf83571ffa005c3fb9171009d1f360338a3c824b) (ReplayFast.packedGroup 6 0xbd60aa928d1b02055c17a898504ea09c46a58a4f00ee2f14144838104c90bd617a8155251a0ccc19e452d8c962f2a19ed3df0c9614ea17acd8102aa0a9c0ab838f07262f14156852d1cc1055619981570b7a0bd40aa8a85150e1cb430b86e9106505560ac81550f36261217ac753150a2a1c19e872d0c2e295441982f50dd920ce7db82431c411d4e1a9833b16ea0bc437645bd866616f4374c7a7195116f63748a8506662a1c30b85bd1e06370483445bd82ae0bf42de46eda26a39e2374cd8104ae1ba43a989850f4e25a4a2b86ed0266108c09047538dd20ccc0ab82f51b02238473c46e99b020ccc15381570b7a261437486a50ddb19bc2fb84890f96352c1378a4e8dd30bfc4c287a10f2a0e3c0118bc5055a293c0258da704de1b1c18d8d4b27ea03ac6a845bd866616f4352866f12d2095c6c083330bee451c034804109121f2c3938a65130e105c3948bc91cf2072454f91da8b7b360419981570b7a1a9621185388b7b010473c85bd039116fe542864b151114ee603853d183914b607780ed25350cce0ab833314fa14ec535852d15021d446c088cb21f114ee0ab83d188461d441798d8111861bb49f390f91fae064c1e884a88667055c3a886f30d4a0ccc7fb85bf0c961c5429d87530ff22eac1a686e88667055c199875105fa26144628d810ea2230c41982f318462efc2988bc111c344d487c4833a39620cc15383e91b020044020803f1f56352c4c287f904de2f1452788c582b205543cdc2451af50cce19984228ddb360415684cf21f10cce12b81571b020ccc3768d7d232d1bb60ab82fd0ea10cce3a886ed0de6230c337866b28ae18bc24283dd00b221bc87c8f3d2aca0cca352c1570ea21bcc4619361180e14c46088cdf0ff22ebc1a686a51fee1ba62118cdf0ff20f746c086e903922f146638a4f04e22612352cc070a62304466f87f9175e0d3460d8a4d113a249c9468cdf0fc6306c8e5866f0cd6515c31783ed17fa1a945128423185e12141fa8d810b8e53142bc8233039252ac0c9453b978e14ec60146e9871a0ab4371cc3b054916fe59c864b180e14c460845578dd216fc371452598f247da19fc64b0fce06f20abc8e102ae28fc8a688e10f62055e54588e102ae4534521832f07ed055e54588e10a4a290c0ab829f06920cfc0e18702865f0a7c9f3415791c2055c2928b5d065e295c5458a43053e495a292c157151623842928d8127ce43e414f85568e4f413c6eb82471ee9155e5258a61042e1fb41db879b11361b4443e82e5055e21c473c4525a0a6055e47084a7229a23842538a8b002e23840ab84230aae25846c081c927ce43e411883df051e25342928523053e44d45278cdb227609bc3938d4b1faa0e7a2abc557118a481a545c8e1151628fc8a688e10f622a2e5458a4b15162d6c4708a8b16ba185c253815720ba36046ef87030392054c7818f77929a108a545c8e11fea3ddc253834915153dde7fa821711c24f7c7bb4ff591c23fd41a484a7150d3fd610b8ff50c2e3dea7fac2171eee3fd4829c8e1150d3fd610b8cdb20a604bc1c882ad054a03247fa505391c21bf4829853d042e3dfc36b8c06a0a7085c4708c1d1efe1b746024ff5840206cc0784fa9987e454a7a7c9691965385e03b8ddb851a5222597cff520a209c47ba4b2da0a60b647ba48e19b0243e48e58833099e1c5c80f82a50eaa0a2414788e105592a9e519806113ad29be38a898c94b73d3c7bf4a53a44a26d2470d3ad0632149a1a0c589143d055e0ab834115d228fc8a6434182ae0d0429c918086830d040ab8ddb11c2085c7d4434182ae0d042538a6f069229121a0d14f02af0d040ab84d52299055e0ab8a498fee294c6c04157868245345248157042e2d1a0abca4902ae29aa529d1cb106632f487c41579c2e0d046c38a490da201840ab8153178e2d1c504916117221fbc9e883b894930d046ed83411492107420c904e9493377c20b8dd6854f0eac1534341a3020d0452d84cf21222cb21a0d1731066472c1a08a53055a1fdc524875494a71fe426787530e2a2cba1a0c32f068e0d0484882ad154e294a848c4cf212145ce8c0917314b645866c091cb22c1460691b8243048a384a8b9d1732366292a8b9c347068236048e58a6122c31fe4267829d009d385e3a88e17229f14e48a64fa99b0e10747bd4e178ea214e42538a4b147e3ea425383491c2e29bc03289c89c2f385c16f8d90947f129c51f834914653ea62538017042e0d245378a8b0c323ea27e2c7f91f8944f66ee87811bc12cbe525853506762cba848c347065e29527ecc0c9287d2cb6596833b1489292665e871514913f163fb82ac959304241654a35946a2b22524ca490a6a292a35bc4a706923f12198c3310d6e40da76dc4bb13e13a46a5183b9280e3062153c3b1054b0a9c1524399a6160e623e9c7d309f939168e884a889ff1dac80f41cf822a073c27f8eda92d3175c722443d9f86044c694417f92d205fc21e49558daa2552744c4bb296d1ed63da8a00972f2e5c2ab443d887a42442368e8888bf1abc8b8949488b73f649ba445188a2116c748845ea20b441486884eb1e6d441627485031e49440633282aca1cf306c51284b517f942f66088531151142e65c29251180142de38a804b0fe2544c3f04c27984e2ada84fc4ad17dd42266038c010b122ada843cf9b1d42)) (q (ReplayFast.packedGroup 6 0x99a815c08d13b93a1e81588e08e5f1cbc57b4d6f90e20d8222dce8708b6091c6b75079a956136c2708735051e041a608c08b1599272e04789ca907f0a4c155442d9a1a3044216472f93c212ec5864267907e10b4349872f04cd37ae21684a88e5f0064119472da96652d4396872f2185281e5038deaa0ef042416240bf817e382c6c7823b1b493fd6a4b8ff4a0eb462c8fb829aa0bb28bc8db505981c23072810d021168d3c7e78f850909de3c52829d0f9253940f691288549f1b4f640dd4e2d929e20c420d8198806338b401880371c8d38b676480331c593c6678f90ad09ee3c6278fcf1f216613c485f4f899e52435c27b90c6984f37f47ca8247215d050e38c8142828f309c0a38f8d0bc63e222b7c51b0a3215ba1d6c3ad1f923b8281ac31106ee1f82810cb5b097a27c27fbc3ad05893fae01280cf221937c67f58df1081a103c7104ff597ce161c60b4f699f92518260ecf6914312ebe5d78c1c9ed328942c08a1e979f3014561858f183923fe7b488fe9067145c8fb44ad895a2f3a415c1df06ea0ca2208c07d105506b641981ad0826104420e8de4882706b483d84131c0537c66f8841b212d2e6e25a8b9a9d13271c53c84b5150912b67448a15095a28824bed0e70dae4baa227c44f0fc1033e067897c9fd7430c83f84151c0d3f4629983f69f6b4d6c1fb489391260fda776cfd1107d05f626d84df02fa508a6abceed0a51102e58a85ef240506b620c840b082e37b20d0c3af051e0c4c0d681a103e1113e0118694829f4a740a78467089e355a042c0850ce53e8683d90af09e6430a7c3d0f90462324a7c2d0fd0651379e2ef8a4c984f051c2f885e7212d2b066138ac11bcd39661238a06999f36a450384e7048e333a707cdeb184e091c5f04d4d8d8a474a273d49d1a99139627284e69bcf3e147c64d4da10a13bc84b4c279f663e847c34be1a1ba423c27990ca94d334442244a079c1e379c2778df089cb139450385051a99281e2728e59211923fe6138be089f729a40308a0689cf23fc27d909309ce4332351c6170d453da65f0857f0b1a2af27b0d0ad217e13cc83c4f5182f615d24b8c97106c93cf65628581157931266248bd4888301842204f0589de41d2667cac11f0a333a2b6c10b0ad9333e6cc8ccf1f6d2b0628284ed1f4d2ace56089d3096a2aca776c7cf0fae1f644594d0d8c5e343276dd0f911c13536277908094f729ec5a64b9d96a23d445254a7b9db62d6a52fcd4d0492393a329ca7b173a0d4c52f43d587aa194a68bc22f00461dac10d8c45045e08b487f80230032006c68b4e8f848609247d74e879fd647c479284f31e1d38e655b808b143113d671c84f51d0e3a3a772c55f26164742726ca0f01162ac2473c8e717cd384e976938d0bb9193e32786e699c70e6c178914480f701ec6714de9897227826e0c2711dc936ae00a93be970f332495c46f78dee4732594c0152235273e5948255170d1bde4e786f691c714644714d978fee005c7a54457a2ea115a6bec79117791be615386f89a9706c42d54d3190aa034c202419b8fd2066a151c2570546454a0c1c1831cc9341e3138b2c962f2c5c6a94cdb8aa2055240ac6271029060e0c1840f04b50f5689c83d4982b276c6034c1180fa07c25b8cdab0f1e242c6834b698ed60e5253bc4a7148e0d2453b445788ae2dc42378b6888af40fc8318457208d2ea60fb89c68d6f1adc5d44baf8b12305225fc4bf20b12e5ea78903e96eb40f46e982471ee52dc681d845d20692cb62f6937d04312c4e6f182e31ad92bee1f580150dc9280e9c98a7d06a62e8a4e4c6c509b527064e0834d140527064e0834f1391297e53d8a5e95172a2c16f82d51b092a2e6e882d11b311ed63da8b94950f0044202489391262efa540c0d7192d29c603b915691cb43e4114814911ca43f23a9c01b0ea5283630c8b1293a32834049808f13a12836556808b141929be01186f487ff54b41ff4a65854e0de252bcb2d204129563fd9170930f0f0488f87e08d4b020c96c43d1a506354a131c2630535055e3258c0682ab1a940ab8a5502aa261c1e884d494ab1a940aa898714de1d522b7c56f03e126460528d30930f05543d84961836602c21ffd3ef07fe4e44303832691c31a4c1334833a0ee20cc709840d1bd120ce20d840f211505560aa86a5a3024532133c0d50535055641981551cf1072614482a50702099c5b8826482ab20cc0aa82570d4a07246c088e125161aac35685f70a720fcc87c8e552269238614481c309a107260ab81551b0207241538257256e070c89a933f0e4208a434488e10d5a486c72a87df084604842b591b491c31a946c092b703860a2494546a582aa1a946c0803f054e005c12b815721f2070c1138e4d053e52b2352c8330d4923160308a0e91872e5c9ad483394920552268c28909a11e6e3f0890b0e451d4e00c818719f11bb60088afa8dd30a9415680c9053516fe72989911ec116f601780391ad914ee7828ee304e638a219ec1b306670a9c17a429594da192c538423587820efc88f823528ea0a543f0831f1dd90bd601e8f69025a03b40778c9682b3331c09680ff0af505560ab833302aa0bd458e8159150a2a1c30b838f0b7e387c1218fb482b30d4c0ac8c19071e30743258d971c3d0bd60aa833302ae360494682f5150a2a1c2df86171ef609c47fd838f1789) (q (ReplayFast.packedGroup 6 0x155e3c08557193a4472134c63904d1333e78d90c305c63e6a25bcb4d096e2d6a21ec0170879323603b92a698fb3c6c1238d7295a72b4c5804c518f421e5432f88b2988f36540a98ed0983f515c2fb91330f961dca5f5c7b728a12fa678f8f1897af3e7c86282751d492ba620e8ae88297015c0a541e983d22f5a20ec585083a096a5e4cc8d22892eae0e88beb0c962fa25d4c55508ba35aa3d2c18f1d59031e06380cb25661e925d2cac90651146e28d8f8089c7138c2034ba387220a925cfc7b70e652e6e88c829a96e323fc6d44b459216101259bcd671831112612282431bd90796040844903c92c2e7228eda960b472484c4aef842201640124ad79db60a92569cb110b1e2a4a567cff91ef209c48314a9da01e09c47cf4a618f422302506d03b16fe3c024ffc7a3243d230610d8c450c5627fa2b8cd93118111262b8844893ff1e843ca8ee70522113a4c5c2912005206600b881892b72bbc4a7c61b141924de13e8196922315cc3ca93dc90f7204414d88e1293520162f7880490334654625447188e23a2c75b846f1d6111c640c909508e2436a40cc47508e6423a3c3c7cf0f8a3b322cbcaa9178e2f0c5c88b7d0ec6165a377c3bd0549161e585858715ed18465548b910c222f0a30ec61d01e105c6377817118311bbe30d8617178d187606482a48b0b35842c292428bfb17dc6fc45859cd63582233cf9b218209c480541fb95ee33b458641718c322f22087c17108ce07ec50040cf83ce043c067456383ea2ea226fc87b076913361388e6c8987181c203446782e22982071c1cb01c511462e88229260609ac60f443b8ada1232205ca0117362eaa1b7c1f3037651ba0d3cba3174a27fc5cf8fc1153905de0fe81ff138902ae12b802502ee02aa0cccff71a55058660385851801051e153916e800b05840028747084500160a38005077a0d7415690e10549051e002814718ea0ef41ae816108461d243a0854526320ab415287df0d560e5c96c837722ce1dbc8d890751f5237aa0a3c005077a058421187490e821514204835d26320ab415286970fbe1aac0a38397073e0ddc1be916706f6467c26d91b1155e462c83a8b51053612640cc894f06de20c4228824712b61bbc45380e108ce130a0a3c397073e069c1bb837b233e38248d88c3e800b05841ad82ad000a05842118741054e1aac773400582c20d6c156816106b6108c20485450e920d5c20586ab054e3b843a0872505ee43e435582a50d2e051c19582eb0876133400285d30bfa452c6678b45089a137c26d861d003e154c2b5891125b244544b993451b16091c11d8da088773b6c35284a8800b36a40a382cf0c7e2e8450c8171076a227c40f843b03120e1c266914b236e262c3c392d90ac60a6c04380b701c6018400247879ea2120c8e880431a8d1336203907500324b6221dc39b22ce4222205c3570e820d6c15690f9054e0a9435587df099a0bac17b8c5f1eba010c6a392d905163be421d412b833e04aa1e7c6b30815058648986ab02c10de63eb8735065205143c341618d5a0a9c0b08b7102c20a9c356837882c31aac1e7816104ae0a9c1de90df06bd10b615388b2879f1aac153816104ae0f3c86f8364879f0e3c0b0427b98fa3e0a007cad3160a2c1c567800f15ad00165d08b01143207fc1da889f1132207c43280e304f608e41238edf000a3f6a15ed0891b51058688782f718a210b41de8365075e0b3c211854b07e60fb47378517166e198c15e8c3f23124f9c14782891faa108c2a5851706ca1c8412b83f3089a2abc73781890a560cac204848f079e20645d081f314fa286403083b5113e207c44d882f155e24dc580816302c2072c07a80e3188e3fa259bcaaf17aa2abc5808a1917de2e846078c0688a30ebc18993e723163f52216c2f7077a108c1758971077a0e6c1758c5106ca0ebc2118313062a182c12b82070a96145c557930b085a198c59b8c3e885b02c45ea842d08a10af61b2854b12e20fcc15e8c3e879f0fb47c983ce98a30ef417b82eb18be010c8488365075e108c2a5897107e639bc9f38c510361424621182570b560d94331865d1e8e25c42a585a50c163e4c61f479b8d8a1e6a38fc71f001928a69408a28a11713c481c5049a1ce1b5461a50378c56113a7fad04d206e13b48244b8197022e32753c75f28ed3a3e8949444958b49e499e8658957b3fd45588ac50b0a2af25f0ca19095e2fba273c4e717c138663e885788e4f1c9c70c8e03048a363270cc24904863e6a6c9ce8f1c3209146c94d478536351c67e4a819d4e30d2096cd11150204b2786cb5116be16045ac4c179c023e6412390ba8aff15fc2c58c1682ef05dc0874c8b875e4242125c24b211520863f388208fa714ac3e945438f8a150a297c46d1915098e1a8852e819b03341314d6984263c320c0c01903011f763ee8d68a0bf080482f4e3d842238f226cc5cd09b13a762048e9ca1231fcc90d508d8426478a845c7172145395610a8e54904312d441045b58b3216d2455c5451155150e3e88542a10b11bc91f4f3d9e7a2ada7f5cb11161616262c48a92986b30d450c4baf8d260fc47f54ac3975e2b0a672cb0d19ca2782840c421091d02160ef81e701093a9e559858f21cd38ce7198eb509ee3a9a83fc08b152d39666ed87e09c1f43b482045878b0e2a4a560cac11c1e396427342678abe) (ReplayFast.packedGroup 6 0x176c26c4863854e2e1a421c0331659207e4f58aca8e0b427c601463b9c6618ec6bf84f11d5518ee27785091c5d084e2778d7483d73d040f58ed509e23e9a0f5c4ef0a123b2a0e7d51723a207ac61e407b80f637ec152807b0e0a18c46fd863b2662084c146828902aa073c3e58ee71b7a54641b241cf8c7601ec0aa82f706561c143188fd90bee199c5b98639035a31046fd863f253a073c46990f72039073e5e58d29282a3f0c5df858f039d18ee3188fd926621c1403d8dfb0c760a340aa835d06ce1c5c7738c41073d1e4e6fd82a48e0b01ec0aa863123f21e4c078820500f637e45b9918f054a2f14146870523a226d4625929c8e0b19bc3828f5c8f2719bc03d92e32a2e0a740aa8f5d00f60554337951725c60a748c787058fe20e24736407b8e0a18ec144828d076201ec3ca881e80f718ec1448d810c760a7403d879307620a248e88c3d00260064382821306ca0d9c3ca87ab1b7a3cec5b847938c760ec414682890e0a1dac3c9881f9dc236023c9c63b053a1c147ae82891b011c163c9863b051236a43c9863b0f9617dc3378289051a0ec437b87050eea4c2c6c08ee109951c1603d863b0f9617dc3c9866f0dee097c144829d051a0ec46c0832b18aa5094a37852b073e0dec77087fd15860d946d094070c2e236c916870527c22e9a3c9c66f0c760a2403d918f08fe16943c9812f05ee36023c9c29d051a0ec469f839b06f63b8426588428def545c80d44e38a2e138a31dc7930cde18ec97187cb0bee123c3c9866f1fd21bda3c9d2750a430e14152423f87c254642a7407b847e01ec1c5927480f708fc998807b0a421e4c146879f203e4952290c23f040218c41c9838b187a31d478c407b847e032499882010c6248241c581f1187a01ec290828d1dcd08fe11f8c3b0cdd1bde31891f929a508fe97182010c62084c33792e1266249d4a1f801300320e1ca698cd3130507ae00994a8817302e400b81eb15cd02e640f8b7b14ce19bc5dc8ae7140a18fc1de829f163e49d405c8255047e0e3455086f7111e4bfa11fcae70c7e2d0c10b8f5f04ee3d4c431823f23060a0240fca670cde2b9c502863f07020e0c5a18aa101621bdc10b81f7184a21a41de829f103e39047278b1f049226c2533ca050f4e0e441c2838f154202c437b8b7b02d607dc5a18ae70c7e309410b88691ca620ec1de819105c239020f5c66f071e2d0c1c28a67042e0d1c5bd83bd053a2c7c93a81eaa01317dc4948a529da3005c3fc917d0e993a2e7458f7a9d4b0e3475244b189622f2a141c33b0505320e2a484ce958f04545df443d887a3492258c4b117f913462fb8ac680ff0a9c8fc828919061344152807f06263b426acd0091ab140ce0308a7ca01336dc1378d8c9d3f402474f4a9d953a43126b9c02d006e35ca609c4a90ddd239e4738c4897ef09c47ff49eb93d6022c54a4581986a439c2c08c1d17ee12d46094f37934a3e226bfcf371afe3b52815c5e7222a246430c9140a00f4a1489f4d7f848e35fa801c2d11ba13ebe3438c7e9dfb11848504d6784ae359a3c4c7891f5d2d3e4f884b3169d39de0f081d9037521ee73b818f1df9184e2fa80590c16101428e8403269e08443a1862b0bba1afc309869327cd146e360851a80a72044470805310f537f620a8dfc9ee347dc1914e0f9ee2383c8324f719ee24154279903a9ee343b427790389d4f30bc0024a37855a0a94344829a852b005c14a8a3692833a9c4a04f0995ee27842578afc82574edc24840ff81fe04aa6fdc3bd02a92dde6f182d91b892dce2fb842296330c545ee829d06c9034606884e0925318bc7b84595a41a3dea141cb7715aa2dcc58c8b610fce09543af864b1252091411f82770b2a0a0a2d7c3a50b5d37361798dfa819b17748e780cc9ac315046fd946280f73c2403d4bdd8f9e1f1c0118d6091db1acc6e645af8ec616bc47643b980ce07f43f7861920e60ee21d4c289075207242688bdd28b2187c80f929e9fef17d405a8bbc86c70d941c7836296532ca41f540b58c5a02d27abc01f0026097c67e4ceb8a1633aa6dacf57200e091c6da46fb8bea511ca2e8f110df53fa610282a49ee317dc23d866c9ba340cc7b882471ba13f6e38b8e429f970d641524fc186ae064a7d4c27d0549317e62f848b0f563f3a459c8b316893e4e3fd836694ff3f2c00f86e486a31f845de929f22c50d1653e8351068a29fa1a8cb5d06a22cea7a8c3671ea13e068ed85289ebb0e241b34f51948639e42a5914c9e3f3e349c582ca950f0f8c1f285c9150d350e2e885cb253e350a78cd1ff241206ea77cd1cf05553bc628d81f09dbf1fdc7224ed1878607c2766d02b15e93a961c081869d1709bc7fd4e6d86ce2e6e7e9835c825304a4021417983c205e45cd4dc38b9a17246e1440d8d3e10341ea4e6ba2ca4c2c9694e59a5b254325d2ccab17493096045950482471ad407b812287730d341dc453783fa14dc3858351184939163a686af0e221c4c61f4e37827614d48ef4de786a2379a713c61900ce380a712c75d253138260da82f4827b0b14163801f027937ae00b8ef09b434b6472c4aff806a2bfc93f4d939c4e38dc1388e249b172e540fe8a74951f1f841888cd8856f0b6c15b414b8a3e052a0fcca8f15e607e456d40cf83c2033a6b3c3f912e9358618a822e9a571dc45034c9d99f2245231cc1c907ed)))) (q (q (ReplayFast.packedGroup 6 0x4c840d68e9d1022182c28e847f12ea16843f041a7a562238a031c2a70d5a06b4408860b0a3a147c315832f034e15443098eef2312018c87c824b072e32ac0d58e2d16a1069e15386ad035a204428e862b0d561f8428f952d0c162fb431f825704fe0e6c1bd839f0ede3f1c61f88cd27ce02c476d824b214a069c6f8839b0ede4c2c61f8bd317262ab45ed82b70b6117fe2738df1140e106c20a8f051ec1069e195844d1b122d4c2ff942d0972183c62e9265155e069c50b89791435183e3b88a0713b917fe15b826f1a5516ee1538ef08abf0a9c0ce8127035201322abcf3d25ee2dbc600415d8a0e05722a6c2d105ba3bd229ac2df1afd141614882a489e31f3c64d44e99896005c6324469a47a385222ec3c306cd109e15387551fee2cca1f0c18907c229cc5168a4687c3044c08a8b4a87ab11bc86c43c7854e1bea1d3c40908090dc623e892a866f09c49c4415d8a0a35fa071c1f702ca20dc41c882f103a038c0ae42ed808200f424b40ad815a1e1215bc9d11d9a2a4a13fcb41139a28a20a8c47902a108b607b811a844317d46c191eb1779083e36682ec83eb3f2c11641d38fee48aa09cc3e1156902f631491af22161532037d52500ca019c4e140478a2e01ba015c5e90d6a00ac1108ceb29f21df43bd88a5115e229c414804680df3a1400f8426808f228c64281f510e60adc0b58ce90d6a03dc107850b00720f1c5b280bd06e2189c4238047066e17fc6274047808e01bc3ff40bd8e1a0e9c09c80f7041e00e41e3888d1122222c440894903a624343079413017a17fc34c862104fe1a021d8c36923a10eae87c82a5146e3b6ca4543558bd2155a19bc5bb12a2504a141cf37134a142427890c884ef13f469a87d30a0e435a110c8051629087629c83f6831b3c746e08ec882c735cc764802b1b19057ea3a8868826f296454d821d026e0b3c0898217068e04bc7614137966a087452c8a9b03ea005c5c68137053a0e3c58d8b8f0c96057c5be81550a5615145c28b89022a04ec0b18b61050622120b1c7f907561c5c67082fd22fa466a0afc017171a0e3c5c787e70c96087414e8b1b0cf6081454d8a590812019c30c86a1125a24cc42b883b031a2d8464187f907560d5446591fd0dea059c3548b84826f2cd410e8a59153607d400b8b8d16f20e6c91786f30fe2226c417822116fa04dc5b08139066e057c29585350e9e2e2209bc717128a14ac1a680670772058c10d813714c5088600b8b8d14b205542958545170a2e2408a813b069a2c8a10eca59153607d400b8b8d13260cac1de8b792946226c44c888110ca0f5459a835716c204e4616839b08d22df422e84e904360874110823916360ec4064829b216e094c5c482770e1e4b3432086470d7232e45c244e99326311498090b71711117652c81f5002e2e34a51889b105e1172234ca5916c204e40fa8017171a528c44d882f00ce117622e815a82bf057c22ec11517090f561de82cf0729063619d821d049d03ce08982e8815b1ebc5cf4049a3ba475a014c06b0bd6310c1e38627031a062c014911707aa24f405687e7114a036c88982590cf61a9c49981d301ea01240794459890e4f0208fc1b500da11b4226811f24263c6c23a83e7217642d488180150cd2380c7cd90af02a603e427591250472090c16b8fe1209e4624347411f80da11b423a81b5089a430c22c8f1b008242ec900944f1a1610847cd90af216a13a422e8849109a233c487811e88bb11b48a18727253a0b3c16c8dc30d1d047e0db94d90d1e32dc8ae811e88b311b4701846d08ea06d4226845908ba42ec85a90af0842342c1f1445d88b2140c0a9846d08ea06d485d90af0ac23e6ca5586bb01ee1a3a22cc46d089a11640a684212169116623684f701f2054c35d8f9a80db393c0da844d1d4211a4758806d1d52054668583eb0026005432b406d88ba38d475084691d6206d4226806d1d72440c00a8d5f0abe3ab427582431cfa08e472e8151059e0b5c8ce8e7082a3357c01b815108b1157e6af82430abd11662f6863f08b208620a8c0f9109e209c6b1815302a23ab42afd1bd1cf901b622e8e35006e3a842348eb10bda06d431f844d05c601b427b85530abe1614480884f109a209c487912d0c8a487222ecea108d23ac464c8d5f048639f20fdc1fb002e3c2222ccc2119f616120dac9b10c9e11640da845320f506d622e864f08a606d485a82f58842343a0dac64f08a6117466b90c30f8244c42e481b51e3600dc701815304723f8402c872715764e741808800836b06d469182f488bb193c229845d21751f0632784531f351ace086830d0d9a4e6a327d0a1136211a485381b9136211a485387c1089a16aa036c2e30bd21acc27b806d11b2233c42889390c9e24023e0c45308d2429c3e081a513d611345338d1b01de3dbc6fb8f91048608e482287d51fbd299e66b90ab007e012c0dc8f91025e3c4c17180b300ee36d41388a8d146527ae2298469214e11349e049b1936211b474b49b19dfa3a8226cc5d709b1033601080cc8fb30a9c70447d58fb232720e0c2a7194d014602881c08a871f542a1407b802e01ea472c5cd1ed11f7610888e48303004c0c046038c061f724c3c21120bd260e9128d30875f0ebc83c48e384223e1a46dc8e32235234e671839e87ab17ac1ea488f8bf2471a434c3ab130d176e100916a89b3) (q (ReplayFast.packedGroup 6 0x29f460380c9069a2934325889b113a20bc43e8881124e017c5f7867912fe534449a8bd5180a31040798bff0a8a055421183f307b6082409b878321f108262a2868d123e412c0a488aa81e703246208ab714fa0d341dc83b3027608243e486910d1a03cc1258b6d20964c042958241248d082628691f7026f032414d807b1db1017e53e834d149a2264432889b11ba301c32580c908120fb4254869317fe0fbc1f884250a2a017c55b94f7010e02743ea827904a60a6a02fca7d069a293444c8925113e22fc44a883b180e192c1dc8017031248ec60083bb0cde31245ea85ab1c3649cc85494190126017c3ac917908ed000e1278003041608243f8819718ee2c0451487ef07460f3c5938a7d156e2ffc064834d149a04ec44d8897113221f4440886501e6012c8138b6d26021c3c10d829b04a604dc7fe8bd4826f16d4600864117de19e44848763071204da079ca7d069a0ecc5a8821701e6347c368852b17360552320c38916150f3e104819704a2151438a91d7142e2c9a127c2090fe231dc0cb8b0104a228a41dc83b3049e151438a88692a2619040aa835d0c4219340a4912917aa108c62d8b2707b651c2127c24f23ee4a72127cb011452093c3268bd518ee065c12883b904124a4ca51889b11ba082c3f783cf0d262c9a1e7c9b508660fbc3be83db084614ac53e8ab717fe04ec92c8d1f16da409c5a8424f98ee28a40cb82510772082494994a3113e225410587f10e4a1de42048dad0c8e19d44da83f107de093c44886a317aa10cc411877d0cce0f6c70290b1218a41f401783ce8d4726d421287f1076611341528e8711fe20dc3b590b8849f0fbc1f887f10ed232f455d420b84121fc463b81971602094451483b90766080410586e317aa193432092931b5a191c33a80cb232a0fc4a9e82b707de43ec12782a48c8f0ee46d6867917dd19063f885450e2a544c0aa862106563c2a2efc0a70c39082e10082090fe231dc12883b30c3a029c1058bd4849f1f54743420b813a029c10080170e0a2c9c065869307e20fb41f782b70faa43ec74342098ef231dc580825114520ee400b83b314063a4444d889d1292249c10482010c3a029c60289a704162f541f687048417185c44e89270d4627ac2ef420998ee0ecc50180171602094451483b91d222274493889f1076226c4a488570ef21fbc6028617134e0824295815506ca0d9c1f68721059e29f455b8bef0cf225fc350864124de0e2410d8b85049e09340b58153246a0642104cc77002e2c0451487790766280c1dc8e911136252444e8927180a185c42b87ef0e6e1ce49dd8ab70f7a1c1c38486a10c8e190453e89ad04122414423885312721b9c10b940f044a0932104c209041609324d3c6170766280c1dc87ef23da152c39b873902aa1ef438587070e120d9c35089a713520b3c323864122ed291e08384e09453005c601478386ae0e7a26bc02509ae34ea128c017180631dc1dc929304a10ee60fe8a7c84a329f45df8c7729462274493889b10ae2c04033861907721e0c128821b164e2fbc10b88e116a201ec5238a29180d291e4708a91095128a630c864b1c3d285e37586f1239e05547d687ae93d71934a7549d19cbe1df21f0c3e115590c3e187874e939b1dec3e0499985220aaa395cb690f590a0e39582831e4635fa2f8cd9304e609d475f41238be2048a227d083089e35fc16b8dd0889f0b644cc42c39232444c12c8ffb1b62091c7a942979926113c3028297239e0b0c3b940bd9dc63c0477f8e29017a3bea109d1b91afe084c6bc472b85063e246bf84ef1e41190e75d89cd0c861cac7ba912104ea0dcc61e90508c872f5c7cf826f0c86403a4e6d0871f3609bc321900a854f1e9c5324221854e088228dc2a70a352726153942693870a9c7d749b1854e399a4d2c2a71da1264e1538d6693170a9c5944351854e0d42459c2a71165261e1538ba492f30a9c7fb4235854e08d24bac2a714fd25461538da0928b0a9c628493d854e2bea499c2a7151d24ae1538b44921b0a9c5cc490b854e40da480c2a71315236e153907691b30a9c81a479b854e1e6a467c2a721bd04b6153812c8adf0a9c2b748cd854e3532227c2a7089d22be1538d4a914f0a9c46d48a3854e35f2448c2a71391223e153888e911b0a9c537488b854e446a442c2a715911d4e153875282130a9c08441b1854e06c2434c2a7216d176e15385da8c6f0a9c31b4787854e1e1a426c2a71fa920e61538f2e906f0a9c7d54829854e45f240ec2a71505202e1538ee6900b0a9c6d34801854e202a092c2a702491ffe1538f6e8fc30a9c7f647df854e441a3eac2a7130d1f06153900c8f5f0a9c788479f854e3b823c2c2a721fd1df61538c9e8ef70a9c67c476f854e3a323b3c2a71c791d3e1538d508d7b0a9c35e45b5854e16d2026c2a700991c36153890a8df70a9c3ef46f5854e2ef2379c2a719b118ae153862a8dcb0a9c37246c7854e1e7a362c2a719a50b3615382cc8d770a9c66846b9854e333235ac2a719911a9e15386c48d330a9c662468f854e31fa340c2a70d8d19a61538cb48caf0a9c6584107854e041a327c2a70ecd191615391848c530a9c64b4621854e1f820f8c2a703e10ade1538f8a80c72efc15b80632492183e23d81208b630a9c80240638d5a018c330865b034d0ade152828f0d5a1aac12b8bbf054e) (ReplayFast.packedGroup 6 0xe2c1b48e6b22ca43cc10a86ff1a86289c2fc9217017916a6179932f070a4ca436182c905821e9c1b984471cc2007c1c583690f5239ac8b290f30f221bd451387050179111e179932f070a0cb2160c6c305e64ed49ec87a70e9e1c22110c6c305e61bfa066c70905e61ea436182150bf2033416582c711f2005400f86ff22061b9c24940cd8bf21b0c1798215019a47ac2fc91530dfd033636182f30f5203341608101002a0e141b985f90e121e4424a821504420d1437f910322c61cfc31e84330b522a4c6728a3510f64132110c6c3070a17e410a8ef8819b1b0c17982c90bf21c243d4879d042a0334249844723d60882223c6c3070a17e410a8ef90f521b0c17982c90bf21e743c882150e45033606682f3070a0dcc2fc86c327b21ea43ce8791042a1c1c39c82ab0e3e238427a85dd197a18f439d84468e7317e417987a90f3a1e44361821523d61c8e65e8d4319251c1e1c28706819b0e142fc80cd0e0f0c3418d83190e0d03363ce87910e1a085436185f90bba1e443ce80cd05e60e143d482ab23d632f46a140cd8e3e0332384c709070a1e747a547098d860bcc24a8dab0595008e011917e8dcf1e743c88cbd2a66348224ac6c307221e441c9879d07160b2c163801f0036050424a884d0dce0d14499831b1b0112561c8838b03ba1b0c1c987a91f1a076447c82cb003e125438291d1058e0d1418d8a368e0b1b0c10a93b126fe17e491244958d860e4c1c582cb058e006c00f879d0f220e4424a8d2f062224cc4a88a370dcf0a4c373883e892b1b0c1c9838b058e0b2c0a08391092a0d142828326892b0e2c36183930596007c1638141092a2134132938b0f52085467385f9091909961458264892b1b0c1c987a909fa12541c583930f521e741c884fd0e091c1e3618215068a0c9c8f589988e0b1b0c165801f002a08546a1910304d6259424f8e6115ed1b9e34380d68d7f0c6c304823300360b32351c6e902ee0a922edc0ed0bb51a2e12b91ea8c8b440c00a937a8b530cb4730455f809a1f0a27ec4fd0f221bac3788ba309ea1ebc0aa44fd8f221bac37886f5174613d613e8197239d11de14694748823473c8f582aa805711dc015402988ee00a2200c47710810ff623b880e86df11dc48443458f3a1e4431042d993c22bb425e8b0c85330a64446427798ca199498b41efa0ca3de416c902282ef24041b2415d8fa613f413b815d1e5103ee5df8bd509722862023c01709a20014317867122964e0c07d86ab0846360402c86ad065e0af41b781ef0afa011c1fe86fb0eae159c8da83770b5206dc1c38177068a127c4c089e9011e13d20bbc017089e12ac59d8b5502ee276a1fecd810a3a3ce439184a5063e22ba1b7ce3b106d07be26884230996005c268862f000a360402c8257057a0ff402181ef0d561ab4197836f084603ec557854b07da147437d87570802305c60a87b48803265c5808c0717aa2fbc6078a1887fb005c26880051b024e0c1978423263e0ff420081ab0a9639bc1f6841103e11006317839b261629a21fec62f21e2343490488d2857b13442118063293e1ee2133c6ab04ae1e5446790f90e1a0ff413382bc87fb1eac3ca866104ae18bc4059519085a233c3cd8eed26162c2c87c82bd8dde360207dc5f501f5088612b86af119e13420f1c7c50fe64eb20eacbcb1552163c5df406384ae018c0ea81e30dd6196c3c7822083c7075403185f504ae078c3aa8d830e221c4c38a862f185e4d1c211898284570a7c89541e380c61fdc39e862b0bea19c40f18c3f03aa182c6c041f59e06091c6b641e380c61cf435f86fa83ab018c0ea87f70e7e18ac3a385f504ae1bac8f5880083ab075403141af8f823602031cc2f00c6005c12b868b0cba198ca8c86fb0d561fdc722800523321994241848b07fa06bc15284a903c6318420085170a3e081c35a8863155e4b6493282bc83c702a40508f8506ba157c96c8d470a2e014a0d7c6ab0fee1a2c1de8e4480c7005c35587f70d16391432e82570cc65464332806319c20f0c14f822f0f0a07d42e981e318c1018e32e82570cc6546437d8665054a0a3c0318fc9279221341cd4063854a0a3c00b82570cba198ca8c86fb0fee466400286650ba608ac0d78f430cca34f4152828f002e00142458257035e081c2dd8aaf00c506be05480a1035e19142a4468b8d561fdc00b8c6b0d1620dc45c86a3002e31ac34581f5051e02c49e4884c8d171b9c3518017000a31ac3fb8705054a1a2c47087de8e0b0ef435146e78d46005c0028c6b0df61c4c38a84048d47005c63586ab0fee1b9a1fec6ab0fee005c1fe8c6b0d461b9e71d88371b011a8e00b83fd27161aac3fb868105d60664165837719790ff635587f71c8a0bac00b86ab0fee3914677801704ae197433195190df61fdc8cc86ab1c8a00143408c3f0cca120c24580a901421b2c2a4851707fa28bc01282c1236d11de23b8c4c8c8f17d43cc865f0c831c342ee45e9a8ba1bd465445158f4e3d3a005c18f093a0b8c005450d885622f442885e904ea33d223bcc53048e315a1e7c0cb0bb653da18fc31f062e36021dcc27d069b2abc00143038c122a8a128c29d2255093e100861c841725641c686b6841337846eb846d1aa504de61b915481cf07fc07340f384fa000a02fca7d06062ada001cb0118ee0ecc0cb825114521fbc1dc8003164e))) (q (ReplayFast.packedGroup 6 0x1c543e58969010a3e020a1c1430d5a05320a1c005008217dc12b81430c561c84362471f877a4eb2362c2f710ed050e33585dd0d561a9c17b814288bb1ae4002871f0e72108402085f704ae1c8c32e86ad0e6646648fc82f708ba1b1239cc2fb0d791cce39186ab0d721c7c35688cd077a001421084d104ae21bc1528635146e546c35e878d06cd1c8e35c8005084217dc26887cb12d2515c33591d310de3f9c154471f8d72449c00247099d4e1ae61de8fcf0dc63172046c08d011e2a4a2e6c54b0842173483745f1825e07d4223c4471549173613e8003099612aa286cab113962a4a24eca2708c304bc0fa442b86561b1c4834405941a2dfc84541ab96ee361a0cfc19f035607c21fec5f11b263b4c1378eea87cf049c0dd43e5813a43f442643e38c420ddc35c423987fa23ca0a6c3c50ff900569f38da8801710849248015001605348678e0d048e3e920a6c421029900562108517150d002e2108015029a0f8c2e483e50022101428b8f9507ce108400a9269029a31a424c83e30b920f9400884050a2e42cc28e93db289e3a6c215909b11ea128c2308e9b04722fa400590ac88c31ffc457442b84ea10ac230850d117a2ecc428902b093a3c92005cf151f2a002c8594239a15a11d474d411f84e2341a005c2750015005621083e724d20f8c1f2814d289e438c2e485cd0022101428b811f002a39246c78fa308da038434f8bb7002e281208fc42107ca00441f185c9080a145c2e6944f24d2438c0a683e70e12005600a811f048e1a7c11d8d5b1aea332c6d2827508da0f7c6838db8823f047c7548f251c16434407082e30472204c7f1806b07be4042384cd8f08363e8a383c2f127851c167d883668d8f0b7c80146078c0e1aac5b9825702aa1b1c6d78a370dff016448a46c7991632841b246358d561ab412b80050cc60f7432e8cc10d8e18d46778c5d07360bac7ab8d4725b21b9e649901306c91b1e002847b090a3a5231ece950aad18d644886a7297117be3b9839a86e300fc1b8421f843e073208ec11d2711172e89f898904b107d60fa8ec28b530dcc22745879252134423d82658d5a099a0a0c37323fe01dc8fa85d704ca0b2c9ec8885002a05043a78b248a771b746bf45358d9652344e645278e7e0d1437586f1239d11de23b82c1162511de6c393a51ac9111e22384771455148630580590ecd031e23e803f00f201643058211244202bc2ed80ef018e1d9a282d135080e181c7b844e18a960552196cfdb0659137e34487f3299e1c7c64541af893e06ba26bc42102a910069518400884f15ac4ba41af8d0e1fdc8af83f107de109c3e78717035d127e00b915f000a0a9425483ef19421342056d5190d8d009e3f38027129202b4399895f0f7a5352013c7e7125a25740134477822a04645224447822a045c54a4411a0323ad41378fb287ff0d9c1ae87170626202c29343e1a3ee016426b43d985823b3c1708fb286fb3b64138897286c321346d5820703e21ad41be91a3030d0d062ab8570809f1d3471d8717009d0c762ab8da886230ef4175886c85cf095c1cb84f127590b264e9834114490b0616e85348533145c69c427f969e2d1a10ac5ef07b1041623b86b9003e099408440cd8de21bac8e7901e817b02f40828423017a1b0c17993d90f521e743d38791042a17e406686ff04fe4ed416491651cd61eec00a801f0036440c3a784930e0a0d14a8c87131db909fe17986c30dfe085465e91cf0f2504163c8810504fe1e7465e80bd0d861bc410a91cf099e0a9213fc1050f2202f436182f30f3a4ed416491650f760a620eec74f0131041605e82f3020a4cbc1c2853906c22902082c0bd020a0d141888154820b077408287a7019a1c2405e82f30f3a1e44160837304fd0b0636182cb0533006c495427f8a6606b404c8aec820b07743ce86c305e61e4413f85210fae0b2c00d810500460c9c1de905a84ff0bcc36180c91ea208141c2888483bb02f417987a90d861c848948345021a44eca1484e12462128c1b383fe817b07742a886c303ba0a6410a80bd0a921c841a292250e8e0ffa0eec27f017a1b0c17993d903ba1d3c0a48105028a0c74a1490250689077613f87a9002e02f436182f327b2085416081dd059623e487a8015003e006c17383510f521e743d3854b1a861c84837834486a30a741ca42e78f521e743d38791197a54cc37390290926440a160c27f070a53143ce80bd0f220b0465e87470a0a298a160c2f30f520e2c1c2946f025e0dcc3d382af0da2108424b817f093e0b04173849f06ce14ea173c2f30f4e1ea4210849702fe0e2c1738a2d16990b9e179838b0f521e9c210849702fe0f8214cc6f10aa109fe05e827f05ce1ea417987a7092a0e5436182cb020a0334384817f092e4f643ce8791065629dc38b8a63077e0a62173c7a905e61e9c24a827f0d860b2c00f88f903ba0334384879d0f220854173826b0b9618d41a842e7872a125c0bf83bd1cc22a4c51c8acd0b0e470213fc27f070a1e9c06687a90e1205fc24b80bd05e61e743c886c3042a127c3788411197909fe1c283730f4e03343d4870902fe125c24a82f3055e1b4417387471cc209fc16042e7892e05fc1c28373055e09fc1608f5d1cc10b065498a39159a2b7408984df05cd02f62d482f3265e0e1499486c305920b043d38373088e39843ce87a9003e) (q (ReplayFast.packedGroup 6 0xe4c3ca88050a323bb42b988ff0ae103ce00b866f01e6000c2e78fa881e7005c33780150f56152c9b88d810b9e298452187210a3208cc7078011269500561de80150f2a1e8403d80170ba6012c35180170d5231bc00a85d3100a012c3dc8c950f561e541e3879f0e2a2dcc336862f21ca0a0c07946a9802a174c402804b0f2a1aa41b2825708551aa600a804b00f6005c18a86e88ba71ee464a80150f561e543d083c700f60d9c1ae83950e0a3f4c38b8bf30a8a0a8426e86a90cce0a9412b89010ba613d2354c3c7002e1b8435447b9802a0f1c03d801704021ef43e082a501920e4c3d087950f560d9c1ae8e6d0f3e1c5c3dc86e1279a40a23e0c39100291ef61c886e2802b005c33780150f770ef43714015802e25a41e387bd0f761f0404287c5185e36a400a80ef21f209f41d7834c8f8b1f043dd801700f6171c1de82a504fa1f1400b808512d20f1c2fb8b732aae0d323e2d44723191f063dd85a48f7b155c3ddc07b0e610f1e3d383c6830f061c3a743c7802e0be41e346a99f520d322d9c333155d148e52f82450486357a286c50d0a4616ca252cf9d1c8e3d647cc8f9f04b221644b5444f833e04ba170ca57094a4f3a16fc44f0d520b7c1704649803e004c1028d088b231644473447183d219220e8c1d108e1192658181e9160e192457a47b9854a051411386e9130e43a48ec41bfa48a06fc91d47a9840a448a2cfc4fd0fe2167c3a58c3923b91e7603b89508f3713f409b4799834a0b6c8c6479386ca05523c2c6c70bfa16fc16a89948ec7344c3b1827104ea39a23b3c68919f91c66147877b0ecd1396272920b05051afe84285c512950af615e929e8b9f005c2e746318f8e1afa19bc5ed066d13c63e284f080ff18c403f4235851208d20f2c83903c9136638c84d88e77004c3c242db807e0b6a380c5f90e751bb600b8700825b1bb409645d38ba623920c0c0570fb900860108180881b17942064575922215d23c6c8d515891d661d98e908adf199c4a244518d22114215bc56f056d146e0f3851a87c7302c5d7417182e2413a0ccc19906360f8a170c2d505c23b0238dc9771dbd1bfe2188c788d5335fc6e882d3089d13b63548f311e1e13b479246a9a8fa141c481467184ae17d48a5867112f232fa315c699026518261de8e608bfb26bc36387591ca516ce60889ec8a47148c2864595811a278c04989d48a47023404989d688e32eac57c406d9d6e01b4238449fa48a4a5435442bf857e467a1f5c5951ef90d8e43a8f1e86bf01044d842798016055205ac60b27ce43e405a89008287002c0aa849f0286095c1b183eb002e17dc6e386fb0d5a1aac13286ef09520ef46e3870d04f20d7c38d8f471c6235a45fc427999120ef43da87ed06560edc44c88651e1218fc29182531b5e09e41c98e4c8a471bbc1889074893f050c12b924907d617dc6e386fb0d561c4438987151ad2148c0aa83bd0dde127c83a45238f3e36021f5c5f71b8e148c1ef85f71b8e1bec30486ad0d56449c1f58011122a45fc3e08837053e0c6c15382ff2759148e35686ab0bee196c9ac85b086c7050c12b86ab0bee1c9c291865b1b8e1bbc467901306c5148e0a186ad0bee19c4315862d09a21aac29181430e4e17dc33885b30c5a449c6d784d10bfa1bfc9208731877a499237fc6ad0bee1aac49e45fd8bee19c45f48cf7266e2bd46388e9e8b67050c35685f70ce218ac39393830e61148e2fb93a10a46262a0a1c5fd0bee095c3378c6f28a6050c80485cf054a1ba413e878d0c3a080455886ff0b6637ac2fb945326e219bc89383eb0006004408a823303ea0c5440546ff828619bc12b8c6f2012173c2fb94530bfa1ba49b880b50dfe1c9c3cf8b1910151bfe0aa85f728a619bc37f880a8f1b17dc99b4143855a19bc49482a90952050c1de84ad1b451e1600f807719f91e0e17082df1da516462c88c5918911df63c8879d0f82240401147639d6609bc80b475985aa38fa252c6c714ad128e9d386ed1a7510ae3f88c390c410e9e24784910f56169215ec12f09fa187a133c72b073d07be2fc86c30d1504d621581ee81d703ac6fd8009002e055417c8f4b0fe61fdc37e40eb802e0dc403c8e1d137205740d68bbe8013317c2418caf19aa002407586ad04ce0af41d38763090603ac3568267057a018c2a840eb890618bc336875916e631bc3378cd5195e1ee49a684a509460fb440580eb271602c41c5884d0722351493d40eb90161e543d08c5f00f603bc2a582a1056e1d0480f8135274e03ac1a8912a8eb3002466a8caf18be0e9c3ac876382ba2efa3acc4830cde4dc43dc848311ea4f6c251884d1016520c5fd43a7890609942e487b9081206b447a93db094621340589483002e0e9c337851d10150996317867104ca19b23a1c73d0e86051a079c0f305491d562328dd68e7f50343574739a61a02040f847338806151420347238e2e2ae2384cbe117a91c06344868727c50b6e2438a7080570b6c01546c5853e070a35ccae3002e276225ac4b51819176617986c3017a1c022e7c3bd0286360222ec5d90b9e19b200ec011003a006ca418d0882871fd41088143053a08141c887951182345c011888d226e520c2e34143877a050c32f845c8287050c1de845d895a1c9a0a1c7f50cce069a042c6b9000a1c2402085f709a2095c210873908ba2a7c1f9814311d2) (ReplayFast.packedGroup 6 0x1aac214821d14ca33ec0ae84e50206083c372856b05ee1c7a099c0b9017e03ec00e8d33086211fc33286ad0336068414f93e70265068633282a51db630240f9419b8cc6095c32e8f47086a1a1c33283bd054a06841ab819b04523f1c1cb419b8336324a0d0c687077a0a9433182570cba324c21a814f03374b64470414f8cc619743438c93102208a41898c3f0d920dac6ab4133981236a205fcc1301f61aac35680b90cc61974332801d065618fc05f8bcb026601fc0a783bd054a4d8c087819b12020d5c3ab92df12aa2efa0cdc32b17964d8c3f4810f04ae0d94a8c90130eae066c4ed86d10e9614ac5df850914d61104504414f877a1bbc1cb8d4911b208a417341338266154410e4133803a02e407d8665017e2f2c35586ad0cc6197412b80632a321bec3ab813306b60a949b1810f13b615f417b814f06f6073a0a7c57d053607840ec81bb24ca2ec2099c0b901f619943318257077a1bbc1cb8d4920da04ca05fc0fb0172198c32e866504ae02fc1de86ef072e35241b3901306f604ce1bb91b11f9102fe00e80b901f6199468c86ab0d5a198c32e82570c7e04cc30d841b25be018ca8c835b0df64d8c08787570336276c368857d0e9604846108549091e52a428b80be8267007405c80fb0cca346435586ad0cc619741de825706564d8c08783a30fd2258c44d8897105e04cc25989c700ce38dc6fb8d1d143a126c10d82eb085a1cd46e7875713f20c141b7413384ae0cac53c8a1500ce38dc68e8bf504360be4175842d06221cd47418b6b0a564a3a07dc3bd003a0ab205cc01d0b861ab400e80fb034e452c9c192490b8613a40d080b90a9206b444940b9803a170c2749249034e4e0c8a580fb0342095c0fc80b90266442410e40b986ea06b41fb80b90a72018c0a741f9803a170c2749249034e03ec34386712556270c60984270b422b020d0c687003a095c63c93c900a204cc02c90f9065e4f9c48a890103ca07c42138ac108b6068410341a7803a170c274868704ae196c33081a70a56200429c41a7803a170c27486870fe6198432d81a7132615241fb41f380fe36a200ec30f077a01ec00b81f3003a029c04e82010146068c9b882a50e321ba200ec1f318be002469383bd00f6005c00e896924ca0e7c17c82f701de0ef415280ed04fa291c1a6401d83e60c3c1de807b002e1e843ca80ef0856007426b41f3861e00241de807b002e171c30e86e903b208041ff82eb03e617dc0fc87a10f2a10ac9ae84d683f3307c1cd41f380120ef430e81d9061e005c03d86e9040207cc2e3832b0c7e138c2be87ab0cde463423f87571d3a07e45e38bcb14622e42271c009077a18740ec830f002e01ec37483ff05ee0be4152827d069a2fb422ec15d00050c3e00483bd00f61f44187845d185a0a949e682910b8e463415f84f50cce13a494e445d877a093c187c017077a0c3c05380a30cde117407683e507260d72187cc5f0012349c00b87c90fae20a41de8c2d061e0a9413e829110560d7402582f712d250241a6430f877a30b43e8807b231a0dfc025830f06b910ae152827d032e10ac35144d78dd220dc35144cd8d3647a225ac9e7067626fa14cc563243102b61c882ad04ae0a64056868917450a6612b879b0d560a62056d4cf0cc2196c05643c7825e26ec0fa43b989f6019c03289c4874f182c300437589520a921acc58316b10b16123906885432fdc83542998cc2196ca8c880a84a313f435e423386b235220a3c1470de5071e38886ce828f0b1437688da800b002400240f3896a2fd2068c5bf04ea1332062c7f91ddd00560f8810701a10026004801701e600540a394470bee031423f848b038e166c3ba8250838f46d41d383830dc5031600b8009028e511c2fb801502aa071c654913301e6132c1b582330542120c062423381e600240a380150eea08cc128c2510735051e00a8155038e005c004913312d203cc14c814706ea120c052942307ea3cea1bac5c7099615da0a3c29901e6051c2fb801502aa002400b81c7195244cc4b495570542120c2a583ed018b530c062864904020a9468883b8853303cc00a81550012071c23f848b0b8e132c2bd85a5046709443714147802a05540e38017001244cc4b494570cd618bc0a382330532508a119c0f30916171c2658658828f03cc119801700125174335862f136a00540aa81c7195225a4a2b84e30542152c2d2851d0dc60f040a342a1891e029c2d9800304fa44aa119c01509ad071e0048015002e05540e385f50e85071e00a897702aa151400b800928ae03cc0e3848b0f5208ca0e3c01505420a743fc81c68543002407986e3002a05542a2807b07360a841a0423381e601ec00b847f0a4a1ba2006cc07104a3002004c23304ae00243f880f30cbe199c00a801718723b144e88787001a0a92004c7f1002a337c4d287d70e261c5c004423386ea005411985cf293e05521bac7bd01e508ce00a823302a90a5e1ee84d92a4d08ce00a854b046603cc4ac82970b6e15ba14bc7a7002a03cc32f8017009604bc2e642338f2a1e84079865f0cce005400b8721226a4fbca2d880507da0e541ba829681e703cc00b8c6c840b1c8c2a540f3802a055400a80170cde03cc3f88fdb1dde25dc9b8800980f608cc4da8009232a081456b423380f641d42e782a481e7152c1f680170cde03cc00a87ab0a96))))) (q (q (q (ReplayFast.packedGroup 6 0xa240028e65077a00fc48993cb186e074ca67918d25422132038d29d05123d64147800504fa0a740b78e6501de041c23e80711f1d041e01f8291278e06043a7407180e200fc0028f9d0c4e065c2268487014e027c7cc810710be24fc12e8369072a0bac17c907112da3e7a083c0710792083440493450aaa3e5435981071ece009407b8045100d05be14e8017253a0a247ac80051f3a3e6c2f0827d161a185c30c826304ca031c7c7893110be444c4048919266e113424380a702de4d142c48f9884cb03641068d8d000a3e74723861d04b201ac100885f10ba216c5498817121e34547638f8f02a23e541e580f911da200c7cf805d05f228ca131c29d01b20a247ac80051f3a09f42e485f927923e7c1318e47094a187412c820110be21745768817121e0f6c76388ed0b463e3c2b08f9484c71d3c0d28f990a120d540638f8e817f00140b1823304fa07e494e8289047e49dc2f68c7d04e2098c14e8265048e09a410c8943109249c48898931018e02fa134c2cf05ae0d74186902c84cb001413282cf05ae0d741868dc884cb0a2413e8219206221248898931018e37ca131c16318fa4a74144823f000a49dc13885ed052209f413482631c0e17e41328219206221241b89113126237ca134c16318fa001493b929d051208fc13e824704d20b3c16b902d077a0ab40e98ccf1b864b72134c2710bda08644a1884924e2444c1b88931017d099616782d71b920c3411086cb0f5d098e1718e051b6e40c41388cc306e237ca11fd00b048e36da119c6ef0e4d087670b82a504d20f1431042138dea0552107c2f71a6d07e66f2907b048e3e0a0f9c00503d7363413a8e04819f033c81e41e197d6268a0ecc7870bea17a20e7c3351ef9072e16e82d11ded06ee29183d0834f045c29d41a18ea21cb41708b5c833700fc0574179a42a396a0bbd485022a045c54b415d9b2238547ad8d5c829f10140fa414da1f24e5465e41339236000a081d151043103ee15680b5816a2c9c0998b00816b03ec55b80b51806053c603814d02d61d7c081414f871e02d20a6c381170904ce07d8e39156e02d450c8a7d0532300c1c78c07067e192c6008133104247bc5f74133816216442d5866f1d6502d607d812f14fa2adc5a88113077a02d207dc0fb13ba0e344f78c031e66085c1c18391077a286c0998f4f12d233844fd89ef13ee0b1c1588f6282670ef4a9740fb87220e345a88a7d1e6601841198dd7180631cc25d8bd50ff20e0c15480fb23de12a434987170866188471d86990eed040e50c91ad160103ee5858c3481d304bc44181f4816b3ccc0fa4093a37e28ea03fc00502a9018e24180b08087278c4de826313bd00860df883d0aaa209200ed231135500363a4814c800b03ec006929d016a199435586ad01d2007400284d110de182c010401d816a183c006807f0086018c07481030172024c00e827b09f20ee2031c00d01d202e403185388207010c074800d00fe02d4331865d0d561ab412b8103000a02e46ac80630a660574216410389123562021c0e9016a198c33280930086003412b8103000a13445698c09074e4902081c4d5017103a6099800d0d5a1aac081852b00fe02d43328093003a0cac1de93e5029e381c0ae8d59147a2784588877f15c203a40e5926282bb1bbc14783bd003a018c9508360829f053c03380611411053e5358065138d02fe7c78247214102d600686ab0d5a02d494e8103017e00142fb8dc6820718843cf8bdd053e05da05fc00d016a4a7403f80430d561ab400e82570016182c0908bed0c562b042a883b91602018c6ac40b9aa2242d205ac00d0d5a4a7405a86ab27ce204487c812122520c542138900816b095c5b980b48127010c0068c1680871aac63d800d253a024c02186ad01721c5405f876f08fe048205fc7ab0b92198c02893c9115d02e6408809380861eac356800509a217dc24280930ede18b438a80b880871eac3568c870086001426885f7090a024c3b7862d0e4202e64c593a080874c84006929d003a321c3d5825706260ef462f86ef00860a3c11381b1056a1f82049c5f72421003637780b9000a108400640858126023c4e9400d801a03ec1de80b90d5a1a2400285f7003a09946e384a90c42181c0f081d91c62157c1b240218d4e30fa006c0fb0cca02e40028485010a11ec24486ad0d120ef400e863f017e18d41cd839f00fe0a3c91882f90042155c0a78891001a040c580414f8cba001412b8133052d02fe07d86650172001424280850cba12243568689077a17dc12b938f017e1f3c0a781330a521a9ca93414f817200142fb83bd01f61ab423d8489090a199432e8085017e0f743448257095214940bc81bb03b20a6c96c837b0032007c203888b20b904ce21080048207084c31d80e113c102fe34482570dcd003605f8ba1143207fc00640bf83d6084c31d826f048e405205cc0b9017e03ec081847b026610d424186630cba199412b86ad02ba0ef4377836706ca0bdc1758f47029e010c7c2415d84ae10a2099c68708fe11ec33186650aa2152400e825707f20eb437b83bd072e0d5c1d54103803a04cc05c80bf08fe120c23d80fb0cc6197412b81030aa208fc3a387f70d561bec0ae8ac107722efc6c4952d1a9e09bc3528b5282bb229c2b58fe4820702e407d8665017e11ec0d68bbf08fe198c32e82570d5a) (q (ReplayFast.packedGroup 6 0x281c27382491c1d07360028726838302fc09741af80fe011c0028d8123ee147c0d490f91e720cbc0d786fa808f011c07cc1ed000a01fc02c860b22fe005c07c4047800a36040d4832f008e0dd20d7d0a5072d06a612b80050cc21fcc32d81a90d0e360402c92b10b6106a60028d8100fe198479c92b10df5011e02381a18d5a1aac3328663034207b41ef832f0c1643e472a82e6834300146c086ad0d561974332866304ae0014197860b00b2238c87c85dd00a213c472a850527fa17040ef81d708fe120c21a83e70735050e1e6800081a700140dd40cf839a01a42e1827708f6489a04ac7d10f921f5c0028d810522242a034c0692416033c2fb82d90bb20252034c66f0912121403480052102055204ac0690bee511c33784850286490424487cb0cd6517412b81a110aa10fc0698e77024e01046b88094834318fc61a90e70b02104436e8bad071a0e1c087840b24e6209410941438cde12142fb944728ba01a40a18557258a2a020a1c66f090a048e0028570812b0734018d20b035200140d782ff019e07340e080310016068425b8b468063033c00281af05fe06a42fb865f00622d7403dc2571d8900c60678005039a07040d782ff03521c945a480cf08f6001401881cd0382349c0d782ff035217dc03d80051cfa3aec04a8d2480f7033c23d8005006201ec0e681c1035e0bfc0d485f7079a00046928ad1012a3a2a018c0cf039a07046938779000a06bc17f81a90bee095c0a18219090a197c8108ec500622d7475d881f043a18547cd90bb218640b478d8509031e048a10ec9f315322c3210cc1cd2491050e0e680cf190219940a140cf819e00140d782ff0352055400b800b000a1c6c2448727037627c407092ad16be50ec5a84143802e00140d782ff0352050c00581a1168e12e44f840cf80d200140d782ff035217dc1e6913312d2033c10c8a531a4a000210cc0cf000a06bc17f81a9079a408400040cf8cde12142fb8969288e44cc0348005035e0bfc0d483cd00120f7410c83ed21ca033a10ccbad0001084e3af8b8a835f06bc0e6c42100fd06be0e681af0d561ab4153861303d9083668c8bca83db00146c041cd8f4e06bc35686ab0d32095c002876d0cba360c2ea41c1800a199413c41af8bee00143d3878728ba084c65441a9800a06bc16f82cf035214520d7c5f70dbe01fa0d4c257059e001435586ad03521a640d786f9196506a60e086c703520b547db82491b310706002801705c20704332800505be12242fe9147059e253423d8575026a0b8482c81aa8383001416f9147026a050c4b0846b0bf906be35686ab059e223a0d4c1a91ed9025600284a9136a4f9c3eb8b6312ee02520d4c0051ec609246c2419d8a1613cc78a418b8ffe06c42d241818bd61794860417f806a33fa0bbc6d917a905be1ca879702962434480945e82c704bc0fa805f82ee017a0a5c25f12a100be01783d681ef16ac07b411b8a5a2bb2083d0bd180d03fe1c283890e0903f613a825b07be353a07bc5911b51036e0e6821f03d902fe05f820101ee0a9430e80c901b503de05f80df853a4f9c61440c3818a154205fc1b30186037c15280bf01ee067a07cd0f904521a2412b85490aa204847e281d30c563bba061c0df0456030c06f82a901ef0a3c6c040df877a0a9415682f701bd03d600281d281bf00140e98366817f147c2a494c5055a147c07e814b054a108418f8d8123ee02fc1f181290a963f140e982510e9902fea6282ad054a09f40cb81af017d036e13e81970352067401e8629009a07c401285b90382147c03c8fdd146d030e0d983bd040618a4061838d25ce03c41c18391036e067c0a5851f19c21c5c30f937b1ac2094463a826b053e05fc24b80b501b63fd47328f4c81b74a2c39740c3833e02fe28f854a814f0f7c7ac40978bc23e7204ac3230d6d01c61ae94c50651000600081f90e4e0bdc6a48727253a0c4c393929d00e2001410782f7129a0ef410d804101fe0d9c6138c95036e067c5d18c17016e01442e4860522a60aa44e492010a82124c02d842509de000c60180c31ca22fc414340718e4e4a7417b828f00e20c4c2274071a5521c9a02ec0770439016e7cf90c3048e381a022c5ed04310006393823303f202fc6c6800502c609f494e8f9b05120a447ac8001059e011402e8f9500b605bc1de8107014e0d9c1ae8487073e1c5c3f8834504cd0176167827d032e33cc41888870a4e1c0202dc0051f3a46244188cd71f32031c5d48f8e808b3d6410680051f3a3b247238e65012e0964035885f11ae205c02e8f95079603e4403804500b602540c481191a2a46247b388310efa266c65b405d859e33cc4188645110e1c0438a834480034a741448f59041a3e6c6c680051f3a3b240b1827d00e205bc0c08e4704b201ac42f8827012e00047ca80db00ba03dc3598f6680bb205c413805d100d036e94e8d8d07923e3c682918902a202e47b38d1502a608b202ece4700ba016c08d8ec71a2a05447c74001904e36341e580f9100e017400084eb001602e204bce4704b2444c48c885f102e01ac10685e1195a113489f8097265a183406f805b01b6062c0c78d1508f23e3c1e48d6b194a201c3b080f501f208e42ae41819eb200147ce8f9b0bc20604226847d1f1e24c4889891921de45020c0c0051f3a11641b88f9928063e3a0b7c28f0522) (ReplayFast.packedGroup 6 0xbd40da825d0ae235ac2c1800282ff01141f583df04b103a66c0802d02aa005c58680e902fe102409083df018e4a2a0bfc155005a3604074801719e103a600b8b0d005603646118b75178e151489591f705121264555825911a23df2016c02d1b0101160bf802a805b00ac00b8cdb00120f7c0748b0d02fe002400b8b0d07d62a4c015802d048e3fec8338251059e01144278817125e06ec19980a684b3091c7fd827120cd03a69f3829d04fa336c00483df251605542a583330006108487c851704b2232c0744267858a3dfa053c0a703e9099659b8be484c73dcc171904084bb411434f9046841f03b403540e98056005c521820f01d1096670787d909550936226800b252e055211fc2911b01073e610846d1db1072e79381cb039d05862bf8160807700ec232840c8387011c61b415f853e093405e83bd02be070c3c888f709c1057e023867d077a0e443f9829f049a1e441c2838f0046095c023864f0c42057c3428e5f047d03462df80d118cd09361c7824c84a328fc24e4137808e04da126cdfb053e1bbc1c88047070a008c3f9867d02be1d342a581c3047f1adc730849c8467011ca6740238fe6011c91580470fe6005c61b8ba3046631840118d8084671fcc023922b0ddd089605082070d69086629891a0835f10c470c83ba8303163ca19417f9bc21a7c6ef40a7947a0454580406d8a3a130a01cc02b002e10f2017c2eb1aed00ae01c8727000a00041e6802b06da005c0d4818101b24a746c4802f178a06bc0bf8f58805f0ef4393402b8e4e00ac1de806d005d00ae39383bd054a09f401c800100561d1c0538f971d921404001402b80020f3401c8d89253a1c9c0028f9d04320bdc175802a83d7059c3a7403984660a7401c81eb0e4e4a741449053047e0d5c138802e843b05ac9118191022a164a01cc039253a086607682110e4e0ef43778d4900d6443c148839f09fe0e520f5c727000a49da01cc727000a06a401c81eb048e421a01cc0010e4e001493b80390be606a406c847302fe086494e4039807228f2036c727000a0cac036416f8fe205bc39540399c4e00e2017c02f04a20962017ca3d0a5605541b2830106ce0b3c10e82a5064200bc572853d15bd00be000852b02aa00140c083cd04fa005c5868953127619dc44d8857005e08942098af0844b14ac1e68422805f000429e853f05de3634126802f101a089212cc017161a2c3c51e8de715c1094600b91a71619087600b895b0a56050c211420f897e1a7c46341ed8b421bd20c6c4ed029e09148b44153853a2c7205cc0590c161cca01cc017161a1c9c00281ed04263994107818d01da03bc3778001079a00e494e84670522091c20a8f9d02a602e43a3879f005604242a14153802e14ac0a9842314d9084e92e8e04807300e414e82328073005c586830900da0014004803880db00041e68213165e0d9c17c806d08ce36245a982710439084e10982a480db2cbc54e836722220d94175818d060201b4675406b81460f9201cc017061200e2014c06b08e617ac0148afe819f011c067405d85122f7402e41478ff60e0c0a342398f9202ea116c7f70175087e02382a2842b011c33e41d38b8205c2082c37302090676023915282e313a400340c1808e45c205bc19d116900e60b880078072001c02381ed08cd01b6452887319d23fbc81782711ecd00ae7cf8d8d1d923d9c285802a80b702dc2e0400780b6011c1198689299e074c13e803900da001c109900a800f00e47cd804721821a5c19b89191242248c88988ad10a20004003821501823c1c861406d808e00e486081b5008e00e486080170afa11d4237806d06e207e2073c7f30177005c0238f4a80b7016c393829f0ddd016e152805b010e00e402380172176074c91587e3161e2b844f0834f01ce02ec57e89b9095100e610f8047046648ac3f1805b010e0a7c01c8017048e091457089e10c460eda10fc233042608b410f803904e2011c11981d300b60a7c11d8fbd051e091442692a1165d08b601c821f04e2011c1198689299e016c14f8247045a3d546db422d808e08cc34494cf053e00e461b82450426463459740a785f634da04bc2571e7649046304039800200e46c681a9043e1a5c20a8241128e029c7a2403980723b2402380171c3a00044b08079079a1f642464039845a087c0238097002e1a5c01c872708b207e412c844d09021ecc7c788a90c4a247432887791b1a094411c8f9f0d5e142c01587fb1ece0bac9fb4259802e4f0401cc7271f3200e46c68251808e30dc1208f4504721abca6791530ff60a9414482f921d64eb211cc6890ddd00e6116821f002e1a5c7cf803903f20dc411c8f8e80733e7c0888039210a1afc31382cf106205047ac42398c4a4214000422d9b1a1054000421f808e3e740239238843b1054702421987be08fa04bc5e7012d016e393805b04270a2494e405b808e1a24a6781f31cca2c3c5888b010daa4a5c02d41f3808e074a0f6c3df253906be0d48e6507be368ca8081f2835349c472341a1808e19ba07cc2a5051a0be407c87910e0903e617c82a5051a41b43d79296808f00143938047034206a403f80051b02005c0d780f90b560e343da810f0afa3ce435586ad0df61d5c4ed8a2517fa12bc5f340f9835203e40d09383000a01fc023914b0842360402c87330baa20cc00b81cd0e12))) (q (ReplayFast.packedGroup 6 0x396431e8da8805f037c006801b0012005c37487d1009649943cc831c8037002417c82eb01be0a9400680ed01de001400b80390bf61d243a0879d0dd223843e8804b09ea006c93286cf0a8a1aea00dc009000a00ac00b802f1b120df47dd400d80120ef400682f900360e7a006c0f90072002406582eb0112006c00b800d014e00142fd825701ee124424b86370b4a21fc2b381c70c8103e6a62800901960bac0448fc1077a006c2e380170dde0e6c07c800d0e82052c8c687d121f21ba207cc0f90012006c2e383bd01123a0c8c683df005e0024002802b1db20fdc20c841709aa03f46ca40f98012006c1de85c701123a0c8c683df01ee00243778089077a187400d839b1856171c741918d04c2097c1ef829707ee00240028017020e2ce448b898c811302241ef8009077a006c002926504da155c2d28762814f002406583df04220ef4175801b0b8e00142fd860b0bdd022606580a70012032c18883bd06ca03e421080ff01123ed207fd4c50012032c17583290f9e0ef400d85c707b61bbc1cd908d255d03e600480cb077a0bac4b884228197002400d91e68073108c0d6802e8037002406583df0dde00e41a8801b0622152c066ce7907ed006e01c80cb00120ef461686ef06a20be48e883df095203343ff87970f3e1f0c00d87150f460bdc13e80031116036600480050056005c31c8ed916721a7c88240cd8b8e0024002921f09262dc2065c0090dde00e41a882f905ee0b3c064827d077a30b43bc80050056005c14d80cb06ca0c543ff80d9019a03e41f680ff161a1ec454981150d3e434c3d28f2a822b3cb4757818f21a903fe2e394c50012001473c81dc81f30024002802f15d200bc004800501321f340ae40e98b0a1ca406840d980121bbc17b82f904fa1544a4f80cd8006002400280cd0ec60ff428480d0819b438c00480050056005c06c8b0d19da2c3c51e8a930c2e04543c48ee91e6a38d459e92868197002437780c900720ef4616829b06a20d5c87c40398b8e0024002876b01960e14152861d1eba30aca8680ff07121f5c349828d05221a4434682bf0bba475c00480050056005c64c93d3019a0f6c01c83fd1f750336004800500563fcc0fd40cb8ed6171c00480bd06fe0e1407c40b38dde0022017c017005e2f1a048c27d032e03b405290570e9e0ad47aa886a8113002400281cf005501ae932818500ee254418b874e80a71e2c5ec402f802e00ac0298fbb00120ef4015805309d201ac03880171a520caca0a8fc303fa528c44f883b113620bc4cf8bbf022a08645e0802f010e029404f81910ce607aa017cbbf0056005c7e184e900e234a408a8009077a267c0028c9507fa094c1ef802f00120ef400b873506ca0d742da83890b2d01c63dd800880d7014c004802b077a13a43718053002e00ac00483bd282a1fbc1958fc303fa528c44f8899023622744938bbb0cf21a845df84b113422674492883b113622044178d2903aa0454a358181093e388c85484c50a72021c0488089038a05a45be86db0dba1b4c3db875b298a056c8c88d2511fa0c2c5b3405380120cac1de805329ee2e443f78aa914d6171c5df811500d65204a00858301662f0a035c05329ee2aa45358bbf022a00241de946f06562e44a51889b105e08645e080050e2a2bb4035812f072a0ff41ef837300e102ce2be858d035e2ed2053c00900eb0c442a78fd080d7002402986ef095210941de93cd05ee53dc015801706ae2c2c87c8edb0712097c96c879f00d61a7c5e6829523de0fdc6108c4704ea2a4c56d8af3037e2baa035c009000a3b62029c25700a6021c00483bd06562ed45358b91238a027c0fe8a4d0fde2aa444f8897107622240358bc302da2b1c0c8406b893200ac06c84c1119223ec5768009077a2ed48e28aa9172229ac0fe80cb0aa610c48f78c91164201d42be923316fa4bfc10e4053810e00241de832b005629aca778a4d0fde227c44c883b10ca01ac02980a315da2aa43088ffd04a601d42c68bbe80eb06548dd9261168d01ae226808700120ef403a8079013a54f45768aa90c221f442bc925b0afa012c223816480a700241de802b29de0cac5358a4d112e22242268aed016601ac339805280d7032c100874f195605ec0ba817315de3a1a029c02b17821134059820115da193400483bd29de0cac5358a4d1136220444b80cb03be43f45b3870f259a0abc03584a900a619a45388ee480d71fbc1d18087191a2c8433d828506de26cc5be404f87ea176a022c2cf022634dc0fa402d85423dfa004c1550012080495b802d27de011407880a3013a0812022d3ef03ce255a016c02d01924f9a016c211256e0024100806b01e100260048d81005a054c9f3402d9b0243e46c083df0422055400b802d204e01141cd82a511fa0ae411481df298a53243b9866f001621e2016cd81042200b4022c29d27cd00b638b839f054a390c3c880cc801336040228009002e00b44948120805b01140048c230be200b4022800902aa029c02795150fe238ec0a640a7802e0c0c14e83c1045e3c5c125404f808a06840168211073623ac87c404581d201146c0802b07d6091c833817f009e308c5ba846506720b3c24e404f81d201141f58247005a36041ef8ffb02fe2a4c0aa81b5054a0f04027849d05fa029a0daca93008a0fac1239067005609f459581bb2442) (q (ReplayFast.packedGroup 6 0x2204023838b014e01dc09b857d0b3a002402592d122da259c02782af012202b4438407780720324368827b09fa0ab404f8537012244d402782b127f5000e0018009106a012a001c15f002e00bc09983b5113e20ec0ad857d0b320594001807682b7057c00b80c9005e04cc1da889b10fa1fcc023872b0da2085c17440538dba012a00ec0c9068e0ab4064801d0112014c14f80a5042e0a741c180a71b02095411a8f5280a70034064801725e6226c43e801d01121af436882a5042e360414482e5055e2afa00ec6970112056c00680890c961af406486d1002e0e7c01c834308c6014c3ab875d01be15f4004804b0c3e00741cc8117038a47bc21c888703ea05bc4bd415b8072003435e80c902b60572156c3bd221e1d14154c0bb01dd057634b80ec82b70a7c04483472a5d031e341815a817f024c87c8149226a0cbc02387bf017e09b41ef8e60817f0cbc06c860b00a24a440f84093808e010c0038d81084639bc419860b00a202fc42681b1092e053c10c404380860aa40aa40438552011c52a83ef0846457c1f683f1000e0d9c1b282cf018e39e41fb8e79008e1a5c8bf83df04fa02640ae80930556010c35c42ab81c2392c1238eac818f011c33e86872a7a00fc01280f105760ca40638c788553011c8af949e83a71fcc915873e838b01dc2c5800c8337071457b40f5877a02c400281030dde1a2407a836706ca0e1c33e8085109a0c4c0a4825d0e7647440cd8e5703a502160f3828f20b5000e0018084844b000c11240cf8006033a031c00300c50a9e00184d2812f000c04b420d80060832034c00300d10a8e0018aa68337000c0cd40b5800602d2021c00300850a8600184b48127000c04940fb800603ea14ec003078d095e0018c80815b000c056401584ae005214dc2570b3d0a6612b84a2852f000c96f429580061652146c00306e10a1e001850c850b000c2e5428380060b2213fc003118909ee001849484ef095c1f04275800609fa137c25709bd09ae12b864684d3000c7e2426580060ee2130c00305b1049e12b812684bf000c9b1413984ae04e212ec003146d0966001948e84a3095c7c2424f84ae22ca125c00306c508be0019048821f000c087421d8006158a10cc0030e1102ae00180aa825b000c09642118006102a107c0030e5d081e00188c2840b000c8104201800630720fec0030b8507ae0018a7a83bb000c74441c7800625f20e2c0031bd106fe0018daa836b000c72641af84ae384a04dc257013506960018c88832f000c880406f800601ba0cac003141506460018c60831f000c4e041878006439a0c2c003095906060018bac82ff095c649417b80062aca0bac003186905ce12b842c82df000c70e416d80061f820adc2572095054e0018d32829b000c731414b800626e2099c003168104960018ce48237000c3b8411584ae1802085c0032715041e00193c08207000c48940ff80064c5a07ec00325d503e612b876481ef000c32a40f184ae43f2057c003015d02c600180b081df000c15640ed80060aa206bc00301ad037e00182aa81b3000c10340cb800627d2064c00313e1009612b80248167000c4f040a7800627f2052c00313c9028e0018a14813f000c511409d80062822048c003143902260018a2080ef000c50740718006284a027c00313f1012e0018a188073000c4e3402f8006274a00dc0031421005e0018a00801b000c5124009943e000e00b844d001a080400480df0036028c0d9809d0372068c09280ed054a09f40cb800321fa4ad43348aaf00160a0a015d26b126e0a9200dc24f0019005e006802b002e006c01c8549005e543c27483fb079d00e600483bd001a08042ef801b001a0804015881924d200e200dc01b005f01c4006401b8036003410080f1019202ca00dc01b17aa00341008009014606cc04e80ed04ae00bc3a3800b0a8a116c35d817b0cd100be006820104ae03b404e80a30a42013c22a83f68037037c00b802f00362f8a017c009001a08048ca836504ae083a00dcd8b29d62f5400680090056005c132949906ce1cdc36a839317cd003600480df00360d941b3800d05d600bc02580910549012e006802f013e029400480df00360d9c17c82eb06ca0014152825704fa415c3a7804b034a47747c282271322042c001800905f20bdc14184210aa1012e006801b0012037c1b38365005e095c82b874f054a09f407680ef0712012c17c82f705d601dc3d187970b32240440e8971026501de004800508760d32035c271020625ba017c00901be006c1b3802f0712012c1758365001a005c152806b00ee1d3c18983170dd21cec4a891d113fd01de017800901be006c1b382eb00960e240358769054a09f417c82f706ca00349e3803f00ee0c5448087ff069a11742b692c7106501de0ef800906ce0a9413e804b05f20bdc1758365000a005c82d86e9062247742b2897101b2000a035c00d01de4cec03586b5030d01ae06f82a5001a520c004801b06ca0c4c0a4873b1d0e1144203402f8012037c00d8365001a01ac2d38abd005e00fc9e38da906261d3a035c0df0736005c00d87fd00120d94035800c805f037c00d800906ce0be417b82a504fa0d34265845c8037037c0068009000a03bc07682a504ae006c1ae8717073e149c0b7401b80120d5c87c800d0036488400482f901be0014017807705b6) (ReplayFast.packedGroup 6 0x18fc01a8aab00770f7c6ce4035806a005e00b8d80806b361c6e985bd03ea17ac6ce80351bba11bc28383a107aa22a416782d7123a37141ef8db127121a5c07680ef051e00bc1df8108806b361c6e9803b006a378a01dcd9d1ba6052c6eb8ddf0c7e361c01d83a9155500ee1d487db007500d63aa93fe802f005c6ef869f1bad005e31f8b171aa6493c6e98d87002e0f7c6d84017806a17ac00b8815023e0624167811908c10126001804880db02c404681a880bf017c056806d014a029c54b87f1012a000c04480ad0e5615f4a3780c9167e022c8bd889f076a0cac19640a780da017c5a3806d00be057c10280a5015a14ac54b80c916b6022c032861901ca206c458841e814b01b45684095840a030413a406d814e0e3c073405f80be0e3c04a405f8a8a14ac04a83b30722057c05a806d15a203240528a97043a022c02f8b5714963374071813b074a05ac06e840080db2b4404a80890722057c1de83850fe233843a6806d20fe0a8414e406d81da06a4585819100d9029600180890fe215f43d6876906b22a5a04fcb5116622d6409f8b568113027c0aa83bd0111027e04f88a281130224077409f8dd61bc427a868b01d902563f882a881131bac378868b046501fe023845e80f7011c584407782f2293a038c16118e101a60e1826e80c7011c430404f8fae18c2022c0470d5d00c60eb851a804f000c8d2401d808e400200bc2730239004e54581aa801b1fec0f140098fee3e4a002c0e90131000e00e800507da0734002807f002e00740238545004e000c31f80fd02ea061c0bd81dd0fca51ec711821107020252002c07100fe009c00b801d009e011c00280450012122403485f7090a0fa43e5866b0062004c74f86430aae2f3c0628076801301fc00b8045004e007403d85170012018c55b807f002e011403d801d0a2e0024031800d0095018e0fc8df11f4213cc6fe400d801207e403f801d0a2e01c400b8045008e515c013863f011607dc0d4806303220ccc20180b70952300c728927d164d002603f801d00f6145c00b80451be2013c023800501fe002425e8c0318361b5460c80c50bfe151c06f4009800a011c00e801700fe011403d8df1004e03fc0258089001a1b5404f80c5001101ee0528047178e005c5e587e701fe01fc0388045003a013c002807b23de030c06f40a5804e01c402780a5091606a4554808b01390296013801703aa001482690bb0492380203dc027002e18fc5e58bc3155206f404e407180e20074023807b07da049203dc04f002e01fc038804500f6102400182cf089a07e419c8b012086007403f80710a8a132a03dc047079a01a4000407180fe005c0028071008a09a47df4071808e0984576807f002e01140238b01129e2c3c58886d52185009e0238003071a03ba00bc04f032e0e3c001c01d009e005c0cb804f003a005c32f866700060fe407c83fb004e011c3fa807b049d009e1f68002802f000c1f68016803b011c013801d014a5174a23807100fe011c37a915a80e300740138070814b007401385f500e1007601380a5003a0e342ab85a5024501ee34980ec804f009c2a5807e804f013c333865f000a009c03d40a7871e03ba052c047009e03b48f78005014747dc6c040959702029a03bc62f25da3a52038c01700fe000c1f6854b00fe005c00180470cde108403883ed12d203b48f784a909b611fc55780fa80e3070403f402199c203ba00bc07f008e005c0028d81008e00140108811018a03ba017c3c100b500862a8807e802f17d43a186fc8013013c023863f097a005c017800d026648bc44f8895004200248f780de800701c40238969196601dca2b81cd00fe000c0c3817503ba069c9b28732800701c40238969196601dc0e68005012a061c09281dd01fa0d2c0014095808e07340ba804700e225a46598077039a01fc29580050c7e061c0e381dd01fa069c08b834b1a6e20b44db8e8080ef011c0c081cc80e31e5402387a1009e197c33380050e1a02540768d8102e60a2483a405b85220662029c04712d1013e0d087a7008e03b403f805b009e151400581a100e2202c3e787c7008e31bc07782570f5602d41df838f025e2abc15b80d502f9013e0d0804704ae011caaf807f00160684038880b009e00140778385071e01dc0298287069236041988631035605dc1334077809e034a038c047000a08fc076404f809e068202dc04703fa0732029c29515622be40458070809f02c41c8801c808b011c0ec40278dd61e3c135401d808e03ba001c047011218fc0648003013e1b5c30b80268007011c3bc8969019201140fa8003003a013c38380530562029c1c1829c80a7014c6e840458072032408b804a803b3384001c0ef00060074022800d0072011c064804b034e1b7419e8c7501a2376c8a9910e808b0074001804701920114730805b00ee0e7c1cb81b70b5101de3fd83bf020a483c16f405b808e011473080c90006007402d839f073a0a7c1b98bc9050604d202dc047008a39840648003001a00e49278077002e4bcc44b91831e7e094c10d828919f602948f0828100b6028a03bc383046a3602022c0c9008e000c006801d0072011469b802f03ea0b7c0dc8141159e00b43c082e31ef90076001801d0071000e01c80c902be005c03b802f0226000a03bc15f002e032408783b5112e222444f88951136)))) (q (q (ReplayFast.packedGroup 6 0x3442c28503012a301200cc005008e004400484970b361244021801d0fee067403d80192051007600280090846008c00f80470022124402184970b3638442a58e6f003a4c3439c83c304b9007600280470022002424b84230a96008c0e1801f0b361244021937f003a1fec1b2800d12e20aec0354023800a002410a80470022125c2cd8043084647dc9f382310a3e0a3c0c5401f8012010c6c0815500b244ac14f809323ed00260118009190e011400485510a72007c1fb80090aa214e408d8011008e33ec04c401f8242007c0048074808b007c00480450aa200ce18082cf000a113400880470d2e11a402b8d5d1b22385402e8033023e0ae48e88dba80bb00142268011008e1a5c23480571aba364470a8dcb228600cc596811f109217146dd887307620aca022c0090a7100ae16087831f71007e00f80238012336a00fd10f001308b41de809c800b007c022804300ba00ac034852b0012004402380071d3207ec0d2820707ea008c0e981c9049a0012022c53900d1007e015801f06ae0d6c3fb80690a56070c022870d018d00ae00f83bd0056007a034c0090022011c02e8e9900ba0024008804700160c1a02ec05d14ea09fc00f804700d2365c1b34069803e01a41ab8b9514ea0cac0238be5131e2f7c1888af7039202b2034c0a5003d01761de801e80af004402386971c2a35746fa8d910c4a210a00fc22b04f2007c0048d8100ae44ac95b852500d202fa02cc0432839015e02b8ea3043e297202bc01f0086001c0048011008e23c473a80570016292202bc18f095e194a00fc0091b0231e40b84009803e010c004800703362bb201fc07d010205b2011c011008e073a00fc00903f6001a006c3670fee3d241b34009800e0044023800d0106474467d807f1b02308476c846d00120e1c0da400d8022011c12d8585014e007c02186870182067494582470482036c8c4800d05f201bc0ca836d0016025200fc011008e4a2c02380110b0a096c1de86ef017607cc3f9824101b60a3c00f8731252e001c02380110dde07cc0d283bd0b0a0254068854b04320294888814907fa06c42848762803f011c00886ef04b6161412080db051e0ef405d87f30386110c22285d1231a4f240d880710ec5004600887f7016e02ea008c097077a025c02b803f0022007c0d6842300ba0c4c0e18215000e008c04386ef010a213439880bb231a2ec43f180eb02ce170412f8cbb1551015e04b8011003e108c05b836706223f4201fcc87012d004604b80f5012e004402e81c3003e008c043803f008643e4197805927ce47dc419918901720c4c05d828f067a35bc11287e3015602a40b681671fae323c22d8557174232ec55b403f812e0ef40e182a50d121a3a015c36703e61bba008c097002200ac01183bd073e0e6c37780a5245a07cc2a5402b812e085405480a1004a0ef437780a503e637fa008c097042a004400c83bd0dde02940f980f120b5007e04b803f00e6007c05b80570056002a02bc09701ea030c03980b7012e007c01f80a1042a009405280bb054a2bbc1fa805704a21fdc3b38d9b117639e431c82ca818701cc05b8097003e00fc934802b8142085401280a501760a9411381450fee416a00fc3bd045a007c01f83650056213410a8085054901ce01f80f7012e09640a68073016e02ec12e87f702d902de1de8096814b08b41b24097812e02760f9912a812f02741528d81051e025c95b84e102922132049cb1d0125027604b8023008e0a7c1c68383040606cc991809d002e138436281470dfa0b7c1518b5d016e00b436a8b50813b055410586c50a95025e01181910186025c95b839b073e010c15c8504812f030c15280971b020a240038155066603140fa8017016214ac0118047013a12042b880a50dfe054c5cb840f03a902960ed8bb0813b1134254848d04be0a5c10681530afa258c5cb889b113e2264207839f129220ec4928aa9013a0b3ca8f81e100c205a41e94097804600fc14680a50386025c1a040c38322011c06140c58322011c58e80c38ff60a7c39f8d80816f294403080ca815b096c07a80168093022402440a7830610740058098814b121c058409581a21ca404c4015808e04343669449004a1a2c4228014812311b4803892e811b2c3c5498ae11602131c51e408b8f6223a44c6406b82520fd4012403781fe01ac17d91871eee108c38e85f9008200dc1fb406b80d60bf463a406b9b02061400182fd025e0af403592e722b225ea035d365020200ee28290f8806f05d42958c7503ba0af4298813901e6024201ac2e303e9005e6eb80138076022c6a98013067a07d2009c0171ba6033c5558d871bc236c43138035006e004c2fc8ddf0d3e2cb416b8b0d1b8a07bc0ce82208027361c01b8111002e374c0678de10bda36c400980351bc611dc89e806a8117361c00b8dd3019e37846d88ddf0a5e0b0c619827d27cd004e00b8dd3012a005c6e980130bf217646e2808b03ea335c6a980cf1bc2361c16b82228117318c009c0171ba6023404580171ba6010405282cf1ae2004a052cd871aa6005c6e980cf1bc2088c04acdd508f209e2045c08b002e374c046c48704f1022e6a981f51bc600d400b8dd3019e37846c384770446375423c81511bb213dc5ea4035802e374c0678de108a608241468dd4802f005c0018de0802f0f3400b833d079a) (q (ReplayFast.packedGroup 6 0x68c00a800b005a44ec36080310b76064c03b807b213a01fc1688ef504763b5a03fc00b00f63af411e8d6480f70b4c16e85071ec901de03b82d305ba3daa03bcef305a23b3a016c1b900160632007c1b903460e4400a800b00da00bc16f913b155e003c016807b00ee000c015407ba49a00fc5e8407780da00540dc800b005e0b7c89d8aaf001e0f6403d839102ae3022016c1a100e600aa007c00b037201b4017801505be44ec55781a30722080c007810b0342092c5ea912f0bae115a007c0a1015200bc1018391002a01b416f81b9001644ec55781f5001e03c4426802d00a70a3c006402d802a01b416f802f04060e440dc800b22762abc0fa800f00fa4fbc270400f80f601f400a82c7027a236c0078053005a0f0417186811ea63df4149864b139d01b669b838d066501a626e854b155e01f2017c38300060e041c28029002a02c4017800d23de12a424085711fd631540348217068e0faa017c383070200a40c881bf1b020034017803a80bf00a40aa404980d601fc4c28077058209c474940458702005200dc01b007212ec024804480af0e3400a404b802a2e0c0e54049947a002402487e70c9a00e4047838d002a5414433895f287229f2024c39115110116226806c806f0e34004401595a2005401b804916be011432580031c090126024832b0096013602f8154809701242538a4a809300a400b8045819201845254037808a00dc0258b5d011601140268431009223bc46e805701062e74267809e80af2d6402b854516ae01f4264808480930114026843116b21094045805700962d74024805f0a8a2d7c5ab807d1e1a3892024c04b16ba022c022804d08622d6421283b300923c34022804d08622d64212804b16ba015c04583b300922d7c3ae8559010e2d42024c04919ba15f4928408b8192292c59f804500ae0fb45ab8b9d027630c2043c4c907da2d5a042cb5714962e74288404b8192012c026804523de0032041c04507da015a025c04500ae0fb45ac80450e4a2d5c04183b303fe1c0c5a884c900960a9425484250a1e156c46f8a97114201d433f8b5e80971c9447988a10942012a041cb3f16ae2d6400187eb0e4a2d44264808328762d7c3fa8391070a2a5c59a85830b5e19d434d869d1122433a041cb510e4a1c0c59f8b570e162d643f5808307222d7c289951d0c962b42041cb510e4a1c0c5ab870b16b21fac54b858301062d7c66e89670b5e23bc34e94048107160c38587eb0e4a1de428986fd0b4a54746a084cc810335ec6f6850b1c410076148801c80a3079c0288326808f026c246400b82861084005802308fa00da021c38f071a00fc021858f008d00de254800c800b001401b4021800a008203fc005054d01f600280b480f700146014075800a095a039c00508e101c600281d080df0014586406b800a0982034c0052849018e00281e880bb00141174059800a083a02bc0050409013600281ea809700143ac4047800a061a022c0050301010e002817a807f00140ba4033800a0492014c0050205008e00280fe803f001407e401d800a1a5200dc005150900560028b5a8023001400d400d800a03b2004c00501dd001e1398028800b00143f9815f0175001600283bd0456001600a800d01b2001402380110012001c24b84910b4a15a400e804d084610e410a80430a960d9473781f1010a035a00ec0070012007400f84e1017e360200fc00d043e058a00ec00906562c743df80090086028a00ac005008e00440048007092e12440068043033a169406c85690c05001e002800907b608b400680070b4a11e400a878d03be481410a9297064a10843c94015801a001c00a801d0b4a007c1ef8730803f08b41b289710e6a033200ec00d000a00240038015073e169423c83dd0386056417f4015800a00241ee91d5001a00541758d3f045a001c2be8011008e2c74730808c802b00341cf4007854a001c00280110012011c24983db008607cc99e8d2d001200141ed800703e64cf465f92050d120f740e18043002a351c00e92cb04ed00760f98011008e003400e4015800a0044004804709260f740e1800d0086344414c844a800f002400283dd038600340218015003e008c06c8b1d025a331c1af801705320a2c2ab80070022011c34b90611cf6418c8328ff90bc60242011c015003e003406c8009000a0f7410a800d00860d94688812d29b20d7c1478250803f002400283dd001a010c0f980d9025900561168b1d002a152c0048015008647dc06640158046055400f802300120fd40a483f322520014008804709260f6c1ee81c3001a010c06c80150e6a16b401f827709b20eba011c421001100762ab801c803f001c0088365002e07d40dd857104ce0384284804a803b1d8c1364019822a10dc0bf400d801a05540048421003100361de8019001a0be40e1801e801b070c00e8239001900761168365000a011c0048011003a152c0a483870726085400c83db05ee49bc152828f07be08a40d881af0046096c1fe80d10ec61424819820080470cac5708b0f16022c4460486d51281007600e80470022001c031879300660fdc1ef8099055602ca00fc00d06ba07bc1188378803b0014004852b042a00641ed8043003a452495a82f90bb207cc14d8541110e4f9c747401d8a56002410a80470022018c73c8367222249bc0e4808b07fa) (ReplayFast.packedGroup 5 0xb8c1318e811a0607d41238a5b07be3ffc00c80068003000c0088b051c562124427884b222622b448e8001003e090c0fa8e7f27fe099a00fc017048a10bc00b824501023402000c01f0002090c73f40019aaa37bc2368000803f007c12191931ce640fc1ef82851fe1007e00b8d551bde08dc1428d9f07be36ca00ec54d1f99006e51e80b3068e018400b401980ca019c01c401388922dd2000c00108e606a2008c009077a00146c0400f80563df401a906a800b000c1ef807b001e004402f833d001200bc1de82350006001408580b1020e37341c8838d003600540fa8b97159e072c2838072800b003c0048003077a00bc0088005025606fc0c88dcd001a12a401d40118052002c0aa400f801200341ef806d005e0a44147802907820efc007804f0c42042402d82cd0632328c0d182290d6a09647528115000617ea007c2ff05be0052002c003003e01fc0078009001a120467d82130052004c00881bf02aa0f04148802f08fa001487c8229004617ec00e801900d23efc1f6803e804711f487c8191037e055424086991b9a44d42a4854b011214141ce8879008d007e0118cfb00fe003c0128009090211f4002802902aa07d45cb8acf0a0e007a012c029165d008e124832b02aa0034148800f00fe1204004847d000a33ec2338011037e007c27683c1114d0046195801102a9007e01f826500fa527a00ec8a7155d006e1958011871a00b2002c003000a003c21a80530036067c02a80108037003c0028435067a00241df80530c5210c40978381071e1d4c0128041004d00460db8657024e0bb4098400599f6001400180231cca01e40b74005800600240088005003a003c67d806d092e399400d806d077a0f0403b8015010a04043c2401d8c66181400e401b99f601b41de83c1077e06dc068838f0b4a01742b48567003e1dec4bb8836802300140078cfb0b0e0f7423c847d0ec601dc73291d506561e1400a8043001100160078cfb0022161c23e80051cc900460078009000601b46318496801f017c0188009001e000c67d83bd0106042c058828d00da00bc0a5838d00ea373400a802d00963f3400b8b97159e01c4237801b00c20042018c0091bf60024134800f011200341478291000633ec39e81ed03ca0efc0f88031007a01dc3b18591071a00541a3801a807b1d1c0448003021602c4146806d005e37341c68015005a072c0a78062801f00a4004808300f202bc01e828d0162000c67d838d002a003c5e884230091021603b832b002a06643c24083800601fe67d807ba49601de304800880e3185c038401b803629d2016c00f0722080c036802f0dfa01f437e85410372))) (q (ReplayFast.packedGroup 3 0x540e08000801f091412380168003007400786c3004a0002007c009004a00541de800f004d000600086b101124a22013c477058207d417182c4803f003413e82cf1b0206ec0e4801e804b0b3c00082eb000600340aa827d0016008e61983df0376007e011801f002d008e12282431b7e250c70f401f8376091c83389431ff500660358e02800300a400082f1001f07040aa40018052000417986c327b202f46c08009077e0f0429a8319063607c42a08050800300a40018001001e0034004872700220f0402c803309521a4c0a586810bf6011a007c727002201aa003c03701610006014800108ee0b0400181f5001e) (q (ReplayFast.packedGroup 2 0x8402280570da21bd456c8a9300fa1d5c45b40019ef6000c00082cf0052003c00e8154800300540148001001a09f40038022800300a40aa8009001a11341e083bf0016007c036800f1b02004c000800505220a3c19c90d9056e102446382430031007e014801f02a9002e01481550016007e00f800f003b) (ReplayFast.packedGroup 1 0x1100120ef400d8029002205540378003009a2c3c51e861706a60002001ca3d001201bc58887e70166018400b8d8106760d4c1188ad5161e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37742 : (runProg 6 (evenMask 217) (s37742,get4 s37742 0) p37742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h48 h68 h76 h82 h84 h86 h88 h94 h99 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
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
  have u35 := (R u99 Z1765 99)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s37742 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,(R Z7446 u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R (R Z4855 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u99 (R Z1813 u97 97) 99),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R u49 Z2598 49),(R (R Z6865 u68 68) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3575,Z7754,(R u65 Z238 65)⟩,⟨(R Z1150 u24 24),(R (R (R Z5043 u48 48) u76 76) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1959,(R Z6103 u82 82),Z1959,Z1959⟩,⟨Z2829,Z6981,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z440 65),Z3756,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1341,Z1341⟩,⟨Z2151,Z6487,Z2151,Z2151⟩,⟨(R Z3016 u106 106),Z7114,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z658 79),Z4146,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 Z1527 94),(R (R Z5683 u48 48) u112 112),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2354,(R (R Z6748 u68 68) u82 82),Z2354,Z2354⟩,⟨Z3194,(R Z7249 u82 82),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3399,(R Z7571 u104 104),(R u65 Z29 65)⟩,⟨(R u20 Z926 20),(R (R Z4898 u48 48) u112 112),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u99 Z1846 99),Z5879,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u49 Z2701 49),(R (R Z6882 u68 68) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z282,Z3619,(R (R Z7800 u104 104) u116 116),Z282⟩,⟨(R u88 Z1218 88),Z5148,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2003 u35 35),(R Z6182 u82 82),(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R Z2881 u24 24),(R (R Z7019 u104 104) u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z483,Z3816,Z483,Z483⟩,⟨Z1388,(R (R Z5469 u48 48) u112 112),Z1388,Z1388⟩,⟨Z2225,Z6623,Z2225,Z2225⟩,⟨(R u127 Z3063 127),Z7158,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z704,(R (R Z4575 u48 48) u112 112),Z704,Z704⟩,⟨Z1553,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1553,Z1553⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6771 u68 68),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u94 Z3218 94),(R Z7279 u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,Z7651,(R u65 Z70 65)⟩,⟨(R u20 Z980 20),(R Z4966 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1917,(R (R Z5963 u68 68) u82 82),Z1917,Z1917⟩,⟨Z2757,(R Z6905 u82 82),Z2757,Z2757⟩⟩,⟨⟨(R u15 Z318 15),Z3686,(R (R Z7830 u104 104) u116 116),(R u15 Z318 15)⟩,⟨Z1273,(R (R Z5187 u48 48) u112 112),Z1273,Z1273⟩,⟨(R Z2052 u48 48),(R (R Z6223 u82 82) u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u113 Z2946 113),(R Z7040 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3849,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u20 Z1405 20),Z5540,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2263 u48 48),Z6697,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3107,(R Z7178 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z728 15),(R Z4740 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5775 u48 48) u112 112),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2514 49),(R Z6791 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),Z7305,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3525,(R Z7682 u116 116),(R u20 Z158 20)⟩,⟨Z1064,(R (R (R Z5008 u48 48) u76 76) u112 112),Z1064,Z1064⟩,⟨Z1934,(R Z6025 u68 68),Z1934,Z1934⟩,⟨Z2790,Z6934,Z2790,Z2790⟩⟩,⟨⟨Z366,Z3725,Z366,Z366⟩,⟨Z1304,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1304,Z1304⟩,⟨(R (R Z2134 u97 97) u106 106),Z6335,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z2987,Z7067,Z2987,Z2987⟩⟩,⟨⟨Z589,Z3878,Z589,Z589⟩,⟨(R Z1443 u76 76),(R (R Z5594 u48 48) u112 112),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2326,(R Z6729 u68 68),Z2326,Z2326⟩,⟨(R u63 Z3136 63),(R Z7201 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1757,(R (R Z5807 u48 48) u112 112),Z1757,Z1757⟩,⟨(R u49 Z2542 49),(R Z6827 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),(R (R Z7380 u104 104) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3326,(R Z7470 u104 104),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4864 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1818,(R Z5851 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2635 113),(R Z6870 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z255,Z3589,Z7759,Z255⟩,⟨(R u88 Z1156 88),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1969,Z6131,Z1969,Z1969⟩,⟨(R u127 Z2841 127),Z6997,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3769,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1364,Z1364⟩,⟨Z2155,Z6551,Z2155,Z2155⟩,⟨(R u63 Z3023 63),Z7131,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z671,(R (R Z4354 u48 48) u112 112),Z671,Z671⟩,⟨(R u94 Z1533 94),(R (R Z5694 u48 48) u112 112),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2358,(R (R Z6754 u68 68) u82 82),Z2358,Z2358⟩,⟨(R Z3201 u30 30),(R (R Z7254 u82 82) u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3420,Z7596,(R u1 Z36 1)⟩,⟨Z961,(R Z4910 u76 76),Z961,Z961⟩,⟨Z1893,Z5907,Z1893,Z1893⟩,⟨(R u49 Z2719 49),Z6889,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z291,Z3635,Z7813,Z291⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5153 u48 48) u112 112),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2027 u104 104),(R Z6202 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2885 u24 24),(R Z7024 u116 116),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z502,Z3826,Z502,Z502⟩,⟨Z1393,(R Z5493 u106 106),Z1393,Z1393⟩,⟨Z2238,Z6655,Z2238,Z2238⟩,⟨Z3085,Z7163,Z3085,Z3085⟩⟩,⟨⟨Z708,(R Z4651 u106 106),Z708,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5743 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2399 u106 106),(R Z6775 u68 68),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u94 Z3222 94),(R (R Z7284 u82 82) u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,(R Z7667 u104 104),(R u1 Z90 1)⟩,⟨(R u20 Z990 20),(R Z4973 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1922 u97 97),(R Z5991 u68 68),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2767,(R Z6911 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z334 79),Z3692,Z7836,(R u79 Z334 79)⟩,⟨Z1285,(R Z5329 u86 86),Z1285,Z1285⟩,⟨Z2084,(R Z6227 u82 82),Z2084,Z2084⟩,⟨(R u113 Z2955 113),(R (R Z7046 u82 82) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3860,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u20 Z1409 20),Z5548,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6708 u116 116),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3116,(R Z7184 u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z734 15),(R Z4749 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5784 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),(R (R Z6811 u68 68) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),(R Z7336 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z194,Z3533,(R Z7686 u116 116),Z194⟩,⟨(R Z1072 u86 86),(R (R Z5014 u76 76) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1938,(R Z6035 u82 82),Z1938,Z1938⟩,⟨Z2800,Z6942,Z2800,Z2800⟩⟩,⟨⟨(R Z378 u24 24),Z3730,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1314 u30 30),(R (R Z5375 u86 86) u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2139,Z6411,Z2139,Z2139⟩,⟨Z2991,(R Z7079 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z619 15),Z3882,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1447,(R Z5625 u106 106),Z1447,Z1447⟩,⟨Z2330,(R Z6733 u68 68),Z2330,Z2330⟩,⟨(R u127 Z3153 127),(R Z7222 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4815,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1762 u97 97) u106 106),Z5814,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u49 Z2546 49),(R Z6843 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3268 63),(R Z7392 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R Z7476 u116 116),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4873,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1832,(R (R Z5859 u48 48) u112 112),Z1832,Z1832⟩,⟨(R u20 Z2657 20),(R Z6874 u68 68),(R u20 Z2657 20),(R u20 Z2657 20)⟩⟩,⟨⟨Z264,Z3595,Z7764,Z264⟩,⟨(R u88 Z1162 88),(R (R Z5081 u86 86) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z1973 u104 104),Z6155,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2850 127),(R Z7009 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z459,Z3793,Z459,Z459⟩,⟨Z1371,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1371,Z1371⟩,⟨(R Z2211 u35 35),(R Z6560 u116 116),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u127 Z3045 127),Z7136,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4478,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 Z1542 94),(R (R Z5713 u48 48) u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2368,(R (R Z6759 u68 68) u82 82),Z2368,Z2368⟩,⟨(R u94 Z3210 94),(R (R Z7269 u82 82) u116 116),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,(R Z7617 u104 104),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z4918 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,(R Z5943 u116 116),Z1899,Z1899⟩,⟨(R u113 Z2733 113),Z6896,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3654,(R Z7821 u104 104),(R Z297 u86 86)⟩,⟨Z1236,(R (R Z5161 u48 48) u112 112),Z1236,Z1236⟩,⟨Z2036,(R (R Z6207 u82 82) u104 104),Z2036,Z2036⟩,⟨Z2912,(R Z7031 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3830,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1397,(R (R Z5517 u48 48) u112 112),Z1397,Z1397⟩,⟨Z2246,Z6667,Z2246,Z2246⟩,⟨Z3092,(R Z7167 u116 116),Z3092,Z3092⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4678 u48 48) u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5750,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6781 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7288 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R Z7671 u104 104),(R u65 Z126 65)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4978 u76 76),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1926,(R Z6009 u68 68),Z1926,Z1926⟩,⟨Z2774,(R Z6915 u82 82),Z2774,Z2774⟩⟩,⟨⟨(R u79 Z343 79),Z3699,(R Z7841 u116 116),(R u79 Z343 79)⟩,⟨Z1290,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1290,Z1290⟩,⟨Z2108,Z6255,Z2108,Z2108⟩,⟨Z2965,(R (R Z7050 u82 82) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z579,Z3864,Z579,Z579⟩,⟨Z1413,(R (R (R Z5568 u48 48) u106 106) u112 112),Z1413,Z1413⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6716 u68 68),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R Z3121 u116 116),(R Z7189 u82 82),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4761 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1733,(R Z5796 u106 106),Z1733,Z1733⟩,⟨(R u113 Z2530 113),(R Z6817 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),Z7342,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3542,(R Z7745 u116 116),(R u1 Z213 1)⟩,⟨Z1083,(R Z5020 u76 76),Z1083,Z1083⟩,⟨Z1942,Z6071,Z1942,Z1942⟩,⟨(R Z2804 u86 86),(R Z6968 u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3739,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u94 Z1320 94),(R Z5380 u86 86),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2143,Z6443,Z2143,Z2143⟩,⟨Z3002,(R Z7100 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4034 u48 48) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1471 u30 30),(R (R Z5643 u48 48) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2341,(R Z6740 u68 68),Z2341,Z2341⟩,⟨(R u127 Z3164 127),(R Z7226 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4822 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u99 Z1798 99),(R Z5822 u106 106),(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R u49 Z2550 49),(R Z6847 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3291 127),Z7424,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,Z7485,(R u65 Z24 65)⟩,⟨Z889,(R (R (R Z4885 u48 48) u106 106) u112 112),Z889,Z889⟩,⟨Z1836,(R (R Z5869 u48 48) u112 112),Z1836,Z1836⟩,⟨(R u20 Z2666 20),(R (R Z6878 u68 68) u116 116),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨Z272,Z3615,Z7768,Z272⟩,⟨Z1174,Z5112,Z1174,Z1174⟩,⟨Z1977,(R Z6170 u82 82),Z1977,Z1977⟩,⟨Z2860,Z7014,Z2860,Z2860⟩⟩,⟨⟨Z478,Z3810,Z478,Z478⟩,⟨Z1381,(R (R Z5439 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2218,Z6615,Z2218,Z2218⟩,⟨(R u127 Z3056 127),(R Z7154 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4550,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u94 Z1549 94),Z5724,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2382,(R (R Z6763 u68 68) u82 82),Z2382,Z2382⟩,⟨Z3214,(R (R Z7274 u82 82) u104 104),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,Z7646,(R u1 Z44 1)⟩,⟨(R u20 Z973 20),(R (R Z4943 u76 76) u86 86),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1906,(R Z5958 u68 68),Z1906,Z1906⟩,⟨(R u113 Z2744 113),Z6900,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3666,(R Z7826 u104 104),(R u15 Z308 15)⟩,⟨Z1262,(R Z5175 u106 106),Z1262,Z1262⟩,⟨Z2043,(R Z6215 u82 82),Z2043,Z2043⟩,⟨(R u49 Z2932 49),(R Z7035 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3842,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1401,Z5533,Z1401,Z1401⟩,⟨Z2256,Z6683,Z2256,Z2256⟩,⟨Z3096,Z7172,Z3096,Z3096⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4718 u48 48) u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1629 u30 30),Z5760,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6787 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7292 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3517,Z7676,(R u99 (R u65 Z130 65) 99)⟩,⟨Z1046,(R (R (R Z4998 u48 48) u76 76) u112 112),Z1046,Z1046⟩,⟨Z1930,(R (R Z6018 u68 68) u116 116),Z1930,Z1930⟩,⟨Z2779,Z6922,Z2779,Z2779⟩⟩,⟨⟨Z353,Z3706,(R Z7846 u116 116),Z353⟩,⟨Z1297,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1297,Z1297⟩,⟨Z2125,Z6287,Z2125,Z2125⟩,⟨Z2981,Z7056,Z2981,Z2981⟩⟩,⟨⟨Z585,Z3874,Z585,Z585⟩,⟨Z1427,(R (R Z5577 u48 48) u112 112),Z1427,Z1427⟩,⟨Z2316,(R (R Z6724 u68 68) u104 104),Z2316,Z2316⟩,⟨(R u63 Z3125 63),(R (R Z7195 u82 82) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4788 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1737,(R Z5800 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2536 113),(R Z6823 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3259 127),Z7358,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3563,(R Z7750 u104 104),(R u65 Z227 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R (R Z5032 u48 48) u76 76) u112 112),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z1955,(R Z6091 u116 116),Z1955,Z1955⟩,⟨(R u63 Z2814 63),Z6977,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3745,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1327 94),(R Z5388 u86 86),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2147,Z6475,Z2147,Z2147⟩,⟨(R Z3012 u106 106),Z7108,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4102 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1481 94),(R (R Z5659 u48 48) u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2345,(R Z6744 u68 68),Z2345,Z2345⟩,⟨Z3177,(R Z7234 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4834 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u99 Z1808 99),(R (R Z5832 u48 48) u112 112),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u113 Z2575 113),(R Z6861 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3297 127),Z7430,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,(R Z7450 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z787 79),Z4857,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u99 (R Z1814 u97 97) 99),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨(R u113 (R u99 Z2632 99) 113),(R (R (R Z6866 u68 68) u104 104) u116 116),(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3577,Z7755,(R u65 Z239 65)⟩,⟨(R Z1151 u24 24),(R (R (R Z5047 u48 48) u76 76) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1960,(R Z6104 u82 82),Z1960,Z1960⟩,⟨(R u127 Z2834 127),Z6993,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3763,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5400 u86 86) u106 106),Z1343,Z1343⟩,⟨Z2152,Z6489,Z2152,Z2152⟩,⟨(R Z3017 u106 106),(R Z7115 u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4174 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 Z1529 94),(R Z5688 u106 106),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2355,(R (R Z6749 u68 68) u82 82),Z2355,Z2355⟩,⟨Z3198,(R (R Z7250 u82 82) u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,Z7574,(R u65 Z31 65)⟩,⟨Z936,(R (R Z4899 u48 48) u112 112),Z936,Z936⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5883,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2705 49),(R Z6883 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z284,Z3620,(R Z7801 u104 104),Z284⟩,⟨(R u88 Z1228 88),Z5149,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u99 Z2015 99),(R Z6186 u82 82),(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R Z2882 u24 24),(R Z7020 u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z484,Z3817,Z484,Z484⟩,⟨Z1389,(R (R Z5484 u48 48) u112 112),Z1389,Z1389⟩,⟨(R u99 Z2229 99),(R (R Z6642 u104 104) u116 116),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3068,Z7159,Z3068,Z3068⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4606 u48 48) u112 112),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5736 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z6772 u68 68) u104 104),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u94 Z3219 94),(R (R Z7280 u82 82) u116 116),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3464,Z7663,(R (R Z87 u68 68) u82 82)⟩,⟨(R u20 Z984 20),(R Z4968 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1918 u97 97),(R (R Z5964 u68 68) u82 82),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2761,(R Z6907 u82 82),Z2761,Z2761⟩⟩,⟨⟨(R u15 Z320 15),Z3689,(R (R Z7831 u104 104) u116 116),(R u15 Z320 15)⟩,⟨Z1274,(R (R Z5188 u48 48) u112 112),Z1274,Z1274⟩,⟨Z2053,(R (R Z6224 u82 82) u116 116),Z2053,Z2053⟩,⟨(R u113 Z2947 113),(R Z7041 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3854,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1406,Z5542,Z1406,Z1406⟩,⟨(R Z2267 u48 48),(R Z6703 u116 116),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3109,(R Z7180 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z730 15),(R Z4742 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u88 Z1649 88),(R (R Z5779 u48 48) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2515 49),(R Z6792 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),(R Z7329 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z159,Z3527,Z7683,Z159⟩,⟨Z1065,(R Z5009 u76 76),Z1065,Z1065⟩,⟨Z1935,(R Z6027 u68 68),Z1935,Z1935⟩,⟨Z2791,Z6936,Z2791,Z2791⟩⟩,⟨⟨(R Z374 u24 24),Z3726,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1308,(R Z5370 u86 86),Z1308,Z1308⟩,⟨(R Z2135 u97 97),(R Z6339 u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2988,Z7070,Z2988,Z2988⟩⟩,⟨⟨Z590,Z3879,Z590,Z590⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5604 u48 48) u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2327,(R Z6730 u68 68),Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R Z7215 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4797 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1759 u97 97) u106 106),(R (R Z5811 u48 48) u112 112),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u49 Z2543 49),(R Z6828 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,(R Z7385 u116 116),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3327,(R (R Z7471 u104 104) u116 116),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4866,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1829,(R (R Z5853 u48 48) u112 112),Z1829,Z1829⟩,⟨(R u113 (R u99 Z2636 99) 113),(R (R Z6871 u68 68) u116 116),(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩⟩,⟨⟨Z261,Z3591,(R Z7760 u116 116),Z261⟩,⟨(R u88 Z1158 88),(R Z5054 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1970,Z6139,Z1970,Z1970⟩,⟨(R u127 Z2846 127),(R Z6998 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3771,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1366,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1366,Z1366⟩,⟨Z2156,Z6555,Z2156,Z2156⟩,⟨(R u63 Z3024 63),Z7132,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z676,(R (R Z4406 u48 48) u112 112),Z676,Z676⟩,⟨(R u94 Z1536 94),(R (R Z5698 u48 48) u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2365,(R (R Z6756 u68 68) u82 82),Z2365,Z2365⟩,⟨(R Z3202 u30 30),(R Z7255 u82 82),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,(R Z7613 u104 104),(R u1 Z37 1)⟩,⟨Z962,(R Z4911 u76 76),Z962,Z962⟩,⟨Z1894,Z5915,Z1894,Z1894⟩,⟨(R u113 Z2727 113),Z6891,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3637,(R Z7816 u116 116),(R Z294 u86 86)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5157,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2031,(R Z6203 u82 82),Z2031,Z2031⟩,⟨(R u88 Z2889 88),Z7026,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z506 u76 76),Z3827,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1394,Z5510,Z1394,Z1394⟩,⟨Z2242,Z6659,Z2242,Z2242⟩,⟨Z3086,(R Z7164 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u94 Z709 94),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5747 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z6776 u68 68) u116 116),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u94 Z3223 94),(R Z7285 u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,(R Z7668 u104 104),(R u1 Z91 1)⟩,⟨(R (R u20 Z991 20) u24 24),(R (R (R Z4975 u48 48) u76 76) u112 112),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R Z1923 u97 97),(R Z5999 u68 68),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2768,(R Z6912 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z335 79),Z3694,(R Z7837 u116 116),(R u79 Z335 79)⟩,⟨Z1286,(R Z5330 u86 86),Z1286,Z1286⟩,⟨Z2104,(R Z6230 u82 82),Z2104,Z2104⟩,⟨(R u113 Z2956 113),(R Z7047 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3861,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1410,(R Z5552 u106 106),Z1410,Z1410⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6713 u68 68),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R Z3118 u116 116),(R (R Z7185 u82 82) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z735 15),Z4754,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5785 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),(R Z6813 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),Z7338,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3536,Z7687,(R u1 Z200 1)⟩,⟨(R Z1074 u86 86),(R (R (R Z5017 u48 48) u76 76) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1939,Z6039,Z1939,Z1939⟩,⟨(R Z2801 u86 86),(R Z6943 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z379 u24 24),Z3733,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u94 Z1315 94),(R Z5377 u86 86),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2140,Z6431,Z2140,Z2140⟩,⟨Z2992,Z7080,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z621 15),Z3885,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1464,(R (R Z5628 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2338,(R Z6735 u68 68),Z2338,Z2338⟩,⟨(R u127 Z3154 127),(R Z7223 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4816,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1763 u97 97) u106 106),Z5816,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u49 Z2547 49),(R Z6844 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3269 63),(R Z7395 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z7481,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4874,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1833,(R (R Z5863 u48 48) u112 112),Z1833,Z1833⟩,⟨Z2658,(R (R Z6875 u68 68) u116 116),Z2658,Z2658⟩⟩,⟨⟨Z267,Z3596,Z7765,Z267⟩,⟨(R u88 Z1165 88),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z1974 u104 104),(R Z6159 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2852 127),Z7011,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z471,Z3794,Z471,Z471⟩,⟨Z1375,(R Z5415 u86 86),Z1375,Z1375⟩,⟨Z2212,Z6563,Z2212,Z2212⟩,⟨(R u127 Z3049 127),(R Z7149 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z693,(R (R Z4498 u48 48) u112 112),Z693,Z693⟩,⟨(R u94 Z1545 94),(R Z5718 u106 106),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2369 u48 48),(R (R Z6760 u68 68) u82 82),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3211,(R Z7271 u82 82),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3451,(R Z7631 u116 116),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R (R Z4938 u76 76) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1900,Z5947,Z1900,Z1900⟩,⟨(R u113 Z2738 113),Z6897,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3661,(R Z7822 u104 104),(R Z298 u86 86)⟩,⟨Z1257,(R (R Z5168 u48 48) u112 112),Z1257,Z1257⟩,⟨Z2037,(R Z6210 u82 82),Z2037,Z2037⟩,⟨(R u49 Z2920 49),Z7032,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z510 u106 106),Z3831,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1398,Z5519,Z1398,Z1398⟩,⟨Z2250,Z6675,Z2250,Z2250⟩,⟨Z3093,Z7169,Z3093,Z3093⟩⟩,⟨⟨(R u94 Z714 94),Z4686,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1606,(R Z5754 u106 106),Z1606,Z1606⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6783 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7289 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3500,(R Z7672 u104 104),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1023,(R Z4980 u76 76),Z1023,Z1023⟩,⟨Z1927,(R Z6011 u68 68),Z1927,Z1927⟩,⟨Z2776,(R Z6916 u82 82),Z2776,Z2776⟩⟩,⟨⟨(R u79 Z344 79),Z3701,(R Z7843 u116 116),(R u79 Z344 79)⟩,⟨Z1291,(R (R Z5345 u86 86) u106 106),Z1291,Z1291⟩,⟨Z2109,Z6271,Z2109,Z2109⟩,⟨Z2971,(R Z7051 u82 82),Z2971,Z2971⟩⟩,⟨⟨Z580,Z3866,Z580,Z580⟩,⟨(R u20 Z1414 20),(R Z5569 u106 106),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2295,(R Z6719 u68 68),Z2295,Z2295⟩,⟨(R Z3122 u116 116),(R Z7190 u82 82),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4764 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1734,(R Z5797 u106 106),Z1734,Z1734⟩,⟨(R u113 Z2531 113),(R Z6819 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),Z7354,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3553,Z7746,(R u65 Z221 65)⟩,⟨Z1086,(R (R Z5022 u76 76) u106 106),Z1086,Z1086⟩,⟨Z1943,Z6079,Z1943,Z1943⟩,⟨(R Z2805 u86 86),Z6972,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z406,Z3741,Z406,Z406⟩,⟨(R u94 Z1321 94),(R Z5381 u86 86),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2144,Z6455,Z2144,Z2144⟩,⟨Z3004,Z7103,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z634 15),(R Z4050 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1478 94),(R (R Z5647 u48 48) u112 112),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2342,(R (R Z6741 u68 68) u104 104),Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R Z7228 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z758,Z4823,Z758,Z758⟩,⟨(R u99 Z1799 99),Z5823,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2551 49),(R (R Z6856 u68 68) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3292 127),Z7426,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3394,(R Z7486 u116 116),(R u65 Z25 65)⟩,⟨Z917,(R Z4888 u106 106),Z917,Z917⟩,⟨Z1837,(R (R Z5870 u48 48) u112 112),Z1837,Z1837⟩,⟨(R u20 Z2667 20),(R Z6879 u68 68),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨Z273,Z3616,(R Z7797 u104 104),Z273⟩,⟨Z1181,(R (R Z5134 u48 48) u112 112),Z1181,Z1181⟩,⟨Z1980,(R Z6172 u82 82),Z1980,Z1980⟩,⟨Z2862,(R Z7016 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z480,Z3811,Z480,Z480⟩,⟨Z1382,(R (R Z5450 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2219,(R Z6618 u116 116),Z2219,Z2219⟩,⟨(R u127 Z3057 127),(R (R Z7155 u104 104) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4553,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5728 u48 48) u112 112),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2383,(R Z6764 u68 68),Z2383,Z2383⟩,⟨Z3215,(R (R (R Z7275 u82 82) u104 104) u116 116),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,Z7648,(R u1 Z45 1)⟩,⟨(R u20 Z974 20),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1911,(R Z5959 u68 68),Z1911,Z1911⟩,⟨(R u113 Z2745 113),(R Z6901 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3668,(R (R Z7827 u104 104) u116 116),(R u15 Z309 15)⟩,⟨Z1264,(R (R Z5179 u48 48) u112 112),Z1264,Z1264⟩,⟨Z2046,(R Z6218 u82 82),Z2046,Z2046⟩,⟨Z2935,Z7036,Z2935,Z2935⟩⟩,⟨⟨(R u15 Z519 15),Z3843,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u20 Z1402 20),(R Z5535 u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2257,(R Z6691 u116 116),Z2257,Z2257⟩,⟨Z3097,(R Z7173 u82 82),Z3097,Z3097⟩⟩,⟨⟨Z719,(R Z4733 u76 76),Z719,Z719⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5764 u48 48) u112 112),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2509 49),(R Z6788 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3239 63),Z7295,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3521,Z7677,(R u20 Z147 20)⟩,⟨Z1048,(R Z5002 u76 76),Z1048,Z1048⟩,⟨Z1931,(R (R Z6019 u68 68) u116 116),Z1931,Z1931⟩,⟨Z2781,Z6928,Z2781,Z2781⟩⟩,⟨⟨Z354,Z3716,(R Z7849 u116 116),Z354⟩,⟨Z1298,(R Z5363 u86 86),Z1298,Z1298⟩,⟨(R (R Z2130 u97 97) u106 106),Z6311,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z2982,Z7058,Z2982,Z2982⟩⟩,⟨⟨Z586,Z3875,Z586,Z586⟩,⟨Z1433,(R (R Z5581 u48 48) u112 112),Z1433,Z1433⟩,⟨Z2317,(R Z6725 u68 68),Z2317,Z2317⟩,⟨(R u63 Z3126 63),(R Z7197 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4789 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1750,(R Z5801 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2538 113),(R Z6824 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3260 127),(R Z7359 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3564,(R (R Z7751 u104 104) u116 116),(R u65 Z232 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5034 u76 76),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z1956,(R Z6092 u116 116),Z1956,Z1956⟩,⟨(R u63 Z2815 63),Z6978,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3746,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1330,(R Z5389 u86 86),Z1330,Z1330⟩,⟨Z2148,(R Z6482 u116 116),Z2148,Z2148⟩,⟨Z3013,Z7110,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4106 u48 48) u76 76) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 Z1482 94),Z5663,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2347,(R (R Z6745 u68 68) u116 116),Z2347,Z2347⟩,⟨Z3182,(R (R Z7235 u82 82) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z763 15),(R Z4842 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u99 Z1809 99),(R (R Z5833 u48 48) u112 112),(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6862 u68 68),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨(R u127 Z3299 127),(R Z7431 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,Z7451,(R u1 Z5 1)⟩,⟨(R u79 Z792 79),Z4859,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2633 113),(R (R Z6867 u68 68) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z244,Z3578,(R Z7756 u116 116),Z244⟩,⟨(R Z1153 u24 24),(R (R (R Z5051 u48 48) u76 76) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1967,Z6111,Z1967,Z1967⟩,⟨(R u127 Z2837 127),(R Z6994 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3765,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,(R (R Z5401 u86 86) u106 106),Z1356,Z1356⟩,⟨Z2153,Z6539,Z2153,Z2153⟩,⟨Z3018,Z7116,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 Z1530 94),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2356,(R (R Z6751 u68 68) u82 82),Z2356,Z2356⟩,⟨(R Z3199 u30 30),(R Z7251 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3417,(R Z7575 u116 116),(R (R u65 Z34 65) u97 97)⟩,⟨Z943,(R (R Z4900 u48 48) u112 112),Z943,Z943⟩,⟨Z1871,(R Z5887 u82 82),Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R Z6884 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z286,Z3632,Z7810,Z286⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5150 u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u99 Z2016 99),(R Z6194 u82 82),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R Z2883 u24 24),(R Z7021 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z485,Z3820,Z485,Z485⟩,⟨Z1390,(R Z5489 u106 106),Z1390,Z1390⟩,⟨(R u99 Z2230 99),(R (R Z6643 u104 104) u116 116),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3071,(R Z7160 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z706,(R (R Z4634 u48 48) u112 112),Z706,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5737 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6773 u68 68),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3220,(R Z7281 u82 82),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z88,Z3465,(R Z7664 u116 116),Z88⟩,⟨(R u20 Z985 20),(R Z4969 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1919 u97 97),(R Z5966 u68 68),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2762,(R Z6909 u82 82),Z2762,Z2762⟩⟩,⟨⟨(R u79 Z328 79),Z3690,(R Z7832 u104 104),(R u79 Z328 79)⟩,⟨Z1282,(R (R Z5189 u48 48) u112 112),Z1282,Z1282⟩,⟨(R Z2055 u48 48),(R Z6225 u82 82),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u113 Z2952 113),(R Z7043 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3858,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1407,(R Z5544 u106 106),Z1407,Z1407⟩,⟨Z2276,(R Z6704 u116 116),Z2276,Z2276⟩,⟨Z3110,(R (R Z7181 u82 82) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4744 u76 76) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u88 Z1650 88),Z5780,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2518 49),(R Z6806 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3248 127),Z7333,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3528,Z7684,(R u20 Z160 20)⟩,⟨(R Z1070 u86 86),(R Z5010 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1936,Z6031,Z1936,Z1936⟩,⟨Z2793,(R Z6939 u104 104),Z2793,Z2793⟩⟩,⟨⟨(R Z376 u24 24),Z3727,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1310 u30 30),(R Z5371 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2137,(R Z6340 u116 116),Z2137,Z2137⟩,⟨Z2989,(R Z7075 u104 104),Z2989,Z2989⟩⟩,⟨⟨Z591,Z3880,Z591,Z591⟩,⟨(R (R Z1445 u76 76) u84 84),Z5606,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2328,(R (R Z6731 u68 68) u82 82),Z2328,Z2328⟩,⟨(R u127 Z3151 127),(R Z7217 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4809 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1760 u97 97) u106 106),(R (R Z5812 u48 48) u112 112),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u49 Z2544 49),(R (R Z6841 u68 68) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),Z7387,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3328,(R Z7472 u104 104),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4869 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1830,(R (R Z5857 u48 48) u112 112),Z1830,Z1830⟩,⟨(R u20 Z2654 20),(R Z6872 u68 68),(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨Z262,Z3593,Z7762,Z262⟩,⟨(R u88 Z1159 88),(R Z5074 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z1971 u104 104),Z6147,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2847 127),Z6999,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3773,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1369,Z1369⟩,⟨Z2189,(R Z6558 u116 116),Z2189,Z2189⟩,⟨(R u63 Z3025 63),Z7133,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z682,Z4446,Z682,Z682⟩,⟨(R u94 Z1538 94),(R (R Z5702 u48 48) u112 112),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2366,(R (R (R Z6757 u68 68) u82 82) u104 104),Z2366,Z2366⟩,⟨(R Z3203 u30 30),(R Z7256 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,(R (R Z7615 u104 104) u116 116),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R Z4912 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1896,Z5939,Z1896,Z1896⟩,⟨(R u113 Z2731 113),(R Z6894 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z295,Z3639,(R Z7819 u104 104),Z295⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5158 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2033,(R (R Z6205 u82 82) u104 104),Z2033,Z2033⟩,⟨(R u88 Z2900 88),(R Z7028 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3828,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1395,Z5511,Z1395,Z1395⟩,⟨Z2244,(R Z6663 u116 116),Z2244,Z2244⟩,⟨Z3087,Z7165,Z3087,Z3087⟩⟩,⟨⟨Z710,(R (R (R Z4659 u48 48) u106 106) u112 112),Z710,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5748 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2401,(R Z6777 u68 68),Z2401,Z2401⟩,⟨Z3224,(R Z7286 u82 82),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,(R Z7669 u104 104),(R u1 Z100 1)⟩,⟨(R (R u20 Z992 20) u24 24),(R Z4976 u76 76),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1924,(R (R Z6003 u68 68) u104 104),Z1924,Z1924⟩,⟨Z2769,(R Z6913 u82 82),Z2769,Z2769⟩⟩,⟨⟨(R u79 Z340 79),Z3696,Z7839,(R u79 Z340 79)⟩,⟨Z1287,(R Z5331 u86 86),Z1287,Z1287⟩,⟨Z2105,(R Z6231 u82 82),Z2105,Z2105⟩,⟨(R u113 Z2958 113),(R Z7048 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z567,Z3862,Z567,Z567⟩,⟨(R u20 Z1411 20),(R (R Z5555 u48 48) u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6714 u68 68) u82 82),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3119 u116 116),(R Z7186 u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z737 15),Z4757,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1712,Z5787,Z1712,Z1712⟩,⟨(R u113 Z2527 113),(R Z6814 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),(R Z7340 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3538,(R Z7741 u104 104),(R u1 Z201 1)⟩,⟨Z1075,(R Z5018 u76 76),Z1075,Z1075⟩,⟨Z1940,Z6043,Z1940,Z1940⟩,⟨(R Z2802 u86 86),Z6945,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u88 Z382 88),Z3735,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1317,(R (R (R Z5378 u48 48) u86 86) u112 112),Z1317,Z1317⟩,⟨Z2141,(R Z6439 u116 116),Z2141,Z2141⟩,⟨Z2995,Z7095,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z622 15),Z3886,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1469 u30 30),(R (R (R Z5634 u48 48) u106 106) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2339,(R Z6736 u68 68),Z2339,Z2339⟩,⟨(R u127 Z3162 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4817,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u99 Z1796 99),(R Z5817 u106 106),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u49 Z2548 49),(R (R Z6845 u68 68) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3271 63),(R Z7396 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R Z7483 u116 116),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4879 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1834,(R (R Z5864 u48 48) u112 112),Z1834,Z1834⟩,⟨Z2664,(R Z6876 u68 68),Z2664,Z2664⟩⟩,⟨⟨Z268,Z3613,(R Z7766 u116 116),Z268⟩,⟨Z1167,Z5105,Z1167,Z1167⟩,⟨Z1975,(R Z6160 u116 116),Z1975,Z1975⟩,⟨Z2855,Z7012,Z2855,Z2855⟩⟩,⟨⟨Z472,Z3797,Z472,Z472⟩,⟨Z1376,(R Z5417 u86 86),Z1376,Z1376⟩,⟨(R Z2214 u35 35),Z6607,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u127 Z3050 127),(R Z7152 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4534,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z5721 u48 48) u112 112),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R Z2370 u48 48),(R (R (R Z6761 u68 68) u82 82) u116 116),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u94 Z3212 94),(R (R Z7272 u82 82) u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3452,Z7644,(R u1 Z42 1)⟩,⟨Z969,(R (R Z4941 u76 76) u86 86),Z969,Z969⟩,⟨Z1901,(R Z5955 u68 68),Z1901,Z1901⟩,⟨(R u113 Z2739 113),(R Z6898 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3663,(R (R Z7824 u104 104) u116 116),(R Z299 u86 86)⟩,⟨Z1259,(R Z5172 u106 106),Z1259,Z1259⟩,⟨Z2040,(R Z6211 u82 82),Z2040,Z2040⟩,⟨(R u49 Z2921 49),Z7033,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3832,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u20 Z1399 20),(R (R Z5528 u48 48) u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2251,(R Z6679 u116 116),Z2251,Z2251⟩,⟨Z3094,(R Z7170 u116 116),Z3094,Z3094⟩⟩,⟨⟨Z715,(R (R Z4694 u48 48) u112 112),Z715,Z715⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5757 u48 48) u112 112),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6785 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),(R (R Z7290 u82 82) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,Z7674,(R u65 Z128 65)⟩,⟨Z1025,(R (R (R Z4987 u48 48) u76 76) u112 112),Z1025,Z1025⟩,⟨Z1928,(R Z6013 u68 68),Z1928,Z1928⟩,⟨Z2777,Z6917,Z2777,Z2777⟩⟩,⟨⟨(R u79 Z346 79),Z3703,Z7844,(R u79 Z346 79)⟩,⟨Z1292,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1292,Z1292⟩,⟨Z2121,Z6275,Z2121,Z2121⟩,⟨Z2977,(R Z7052 u82 82),Z2977,Z2977⟩⟩,⟨⟨Z581,Z3868,Z581,Z581⟩,⟨Z1421,(R Z5571 u106 106),Z1421,Z1421⟩,⟨Z2300,(R Z6721 u68 68),Z2300,Z2300⟩,⟨(R Z3123 u116 116),(R Z7192 u82 82),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z742 79),Z4766,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1735,(R (R (R Z5798 u48 48) u106 106) u112 112),Z1735,Z1735⟩,⟨(R u113 Z2533 113),(R Z6821 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3256 127),(R Z7355 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3560,(R Z7748 u104 104),(R u65 Z225 65)⟩,⟨Z1095,(R (R (R Z5025 u48 48) u76 76) u112 112),Z1095,Z1095⟩,⟨Z1944,Z6083,Z1944,Z1944⟩,⟨Z2806,Z6974,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z408 1),Z3742,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1324,(R (R Z5383 u86 86) u106 106),Z1324,Z1324⟩,⟨Z2145,Z6463,Z2145,Z2145⟩,⟨Z3006,(R Z7104 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z645 79),(R Z4074 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1479 94),(R (R Z5648 u48 48) u112 112),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2343,(R Z6742 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R (R Z7231 u82 82) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4825,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u99 Z1800 99),(R (R Z5824 u48 48) u112 112),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2572 113),(R Z6858 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3294 127),(R Z7427 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3395,(R Z7487 u116 116),(R u65 Z26 65)⟩,⟨(R u20 Z922 20),(R (R Z4890 u48 48) u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1838,(R (R Z5871 u48 48) u112 112),Z1838,Z1838⟩,⟨Z2668,(R Z6880 u68 68),Z2668,Z2668⟩⟩,⟨⟨Z275,Z3617,(R Z7798 u104 104),Z275⟩,⟨(R u88 Z1216 88),(R Z5141 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1993,(R Z6174 u82 82),Z1993,Z1993⟩,⟨Z2865,(R Z7017 u104 104),Z2865,Z2865⟩⟩,⟨⟨Z481,Z3813,Z481,Z481⟩,⟨Z1383,(R (R Z5460 u48 48) u112 112),Z1383,Z1383⟩,⟨(R u99 Z2223 99),(R Z6619 u116 116),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u127 Z3061 127),(R Z7156 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z702,(R (R Z4573 u48 48) u112 112),Z702,Z702⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5730,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2384,(R Z6767 u68 68),Z2384,Z2384⟩,⟨(R u94 Z3216 94),(R (R Z7276 u82 82) u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,(R Z7649 u116 116),(R u65 Z66 65)⟩,⟨(R u20 Z978 20),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1912,(R Z5960 u68 68),Z1912,Z1912⟩,⟨Z2750,(R Z6902 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z315 15),Z3670,(R Z7828 u104 104),(R u15 Z315 15)⟩,⟨Z1265,(R (R Z5183 u48 48) u112 112),Z1265,Z1265⟩,⟨Z2049,(R Z6219 u82 82),Z2049,Z2049⟩,⟨(R u113 Z2940 113),(R Z7037 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3847,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u20 Z1403 20),Z5536,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2258,(R Z6692 u116 116),Z2258,Z2258⟩,⟨Z3100,(R Z7175 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4735 u76 76) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5768 u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2510 49),(R Z6789 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),(R Z7300 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3522,(R Z7679 u116 116),(R u20 Z149 20)⟩,⟨Z1049,(R Z5003 u76 76),Z1049,Z1049⟩,⟨Z1932,(R (R Z6020 u68 68) u116 116),Z1932,Z1932⟩,⟨Z2782,(R Z6929 u116 116),Z2782,Z2782⟩⟩,⟨⟨Z360,Z3719,(R Z7850 u116 116),Z360⟩,⟨Z1302,(R Z5364 u86 86),Z1302,Z1302⟩,⟨(R (R Z2131 u97 97) u106 106),Z6327,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z2984,Z7062,Z2984,Z2984⟩⟩,⟨⟨Z587,Z3876,Z587,Z587⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5582 u48 48) u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2318,(R Z6726 u68 68),Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R Z7198 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4792 u86 86) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1751,Z5802,Z1751,Z1751⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6825 u68 68),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u127 Z3261 127),Z7361,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3566,(R Z7752 u104 104),(R u65 Z233 65)⟩,⟨Z1129,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z1129,Z1129⟩,⟨Z1957,Z6095,Z1957,Z1957⟩,⟨(R u63 Z2824 63),(R Z6979 u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3747,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1333 94),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2149,(R Z6483 u116 116),Z2149,Z2149⟩,⟨(R Z3014 u106 106),(R Z7111 u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4118 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 Z1483 94),(R (R Z5668 u48 48) u112 112),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2348,(R Z6746 u68 68),Z2348,Z2348⟩,⟨Z3188,(R Z7236 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4845 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u99 Z1811 99),(R (R Z5834 u48 48) u112 112),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2594,(R (R Z6863 u68 68) u104 104),Z2594,Z2594⟩,⟨(R Z3316 u112 112),Z7432,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,(R Z7465 u116 116),(R u1 Z6 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4861 u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R (R (R Z5849 u48 48) u106 106) u112 112),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R u113 (R u99 Z2634 99) 113),(R (R Z6868 u68 68) u104 104),(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩⟩,⟨⟨Z247,Z3579,Z7758,Z247⟩,⟨(R Z1154 u24 24),(R (R (R Z5052 u48 48) u76 76) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1968,Z6123,Z1968,Z1968⟩,⟨(R u127 Z2840 127),Z6995,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3767,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1363,(R (R Z5402 u86 86) u106 106),Z1363,Z1363⟩,⟨Z2154,Z6547,Z2154,Z2154⟩,⟨(R u63 Z3019 63),Z7117,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z669,(R (R (R Z4299 u48 48) u86 86) u112 112),Z669,Z669⟩,⟨(R u94 Z1532 94),(R Z5692 u106 106),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2357,(R (R Z6752 u68 68) u82 82),Z2357,Z2357⟩,⟨(R Z3200 u30 30),(R Z7253 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨Z35,Z3418,Z7576,Z35⟩,⟨Z960,(R (R Z4905 u76 76) u86 86),Z960,Z960⟩,⟨Z1892,Z5903,Z1892,Z1892⟩,⟨(R u49 Z2707 49),Z6886,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z288,Z3633,(R Z7812 u116 116),Z288⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5152,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u99 Z2022 99),(R Z6195 u82 82),(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨(R Z2884 u24 24),Z7023,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z491,Z3823,Z491,Z491⟩,⟨Z1392,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1392,Z1392⟩,⟨(R u99 Z2235 99),(R (R Z6644 u104 104) u116 116),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3073,Z7162,Z3073,Z3073⟩⟩,⟨⟨(R u94 Z707 94),(R Z4649 u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5739 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2398 u112 112),(R Z6774 u68 68),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u94 Z3221 94),(R Z7282 u82 82),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,Z7665,(R u1 Z89 1)⟩,⟨(R u20 Z986 20),(R Z4970 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1920 u97 97),(R Z5968 u68 68),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2766,(R (R Z6910 u82 82) u104 104),Z2766,Z2766⟩⟩,⟨⟨(R u79 Z331 79),Z3691,Z7833,(R u79 Z331 79)⟩,⟨Z1283,(R (R (R Z5323 u48 48) u86 86) u112 112),Z1283,Z1283⟩,⟨Z2083,(R Z6226 u82 82),Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R Z7045 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3859,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u20 Z1408 20),(R (R Z5547 u48 48) u112 112),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6707 u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3113,(R Z7183 u82 82),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5783 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6810 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),Z7335,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3531,(R Z7685 u116 116),(R u20 Z161 20)⟩,⟨(R Z1071 u86 86),(R Z5012 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1937,(R Z6034 u82 82),Z1937,Z1937⟩,⟨Z2796,Z6941,Z2796,Z2796⟩⟩,⟨⟨(R Z377 u24 24),Z3729,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1311 u30 30),(R Z5373 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2138,Z6343,Z2138,Z2138⟩,⟨Z2990,Z7077,Z2990,Z2990⟩⟩,⟨⟨Z618,Z3881,Z618,Z618⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5613 u48 48) u112 112),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2329,(R Z6732 u68 68),Z2329,Z2329⟩,⟨(R u127 Z3152 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4813,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1761 u97 97),(R (R Z5813 u48 48) u112 112),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2545 49),(R Z6842 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3266 63),(R Z7389 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3345,(R Z7473 u104 104),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4872 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1831,(R (R Z5858 u48 48) u112 112),Z1831,Z1831⟩,⟨(R u20 Z2656 20),(R Z6873 u68 68),(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨Z263,Z3594,(R Z7763 u116 116),Z263⟩,⟨(R u88 Z1161 88),(R Z5078 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1972 u104 104),Z6151,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2849 127),Z7000,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z455,Z3774,Z455,Z455⟩,⟨Z1370,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1370,Z1370⟩,⟨(R Z2210 u35 35),(R Z6559 u116 116),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u63 Z3037 63),(R Z7134 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z689,(R (R Z4454 u48 48) u112 112),Z689,Z689⟩,⟨(R u94 Z1539 94),(R (R Z5704 u48 48) u112 112),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2367,(R (R Z6758 u68 68) u82 82),Z2367,Z2367⟩,⟨Z3208,(R (R Z7265 u82 82) u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,(R Z7616 u104 104),(R u1 Z39 1)⟩,⟨(R Z965 u84 84),(R (R (R Z4917 u48 48) u76 76) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1897,(R Z5942 u116 116),Z1897,Z1897⟩,⟨(R u113 Z2732 113),Z6895,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3641,(R (R Z7820 u104 104) u116 116),(R Z296 u86 86)⟩,⟨Z1235,Z5159,Z1235,Z1235⟩,⟨Z2034,(R (R Z6206 u82 82) u104 104),Z2034,Z2034⟩,⟨(R (R Z2906 u104 104) u116 116),Z7029,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3829,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1396 20),Z5515,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2245,(R Z6664 u116 116),Z2245,Z2245⟩,⟨Z3091,Z7166,Z3091,Z3091⟩⟩,⟨⟨(R u94 Z711 94),(R Z4670 u106 106),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5749 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6778 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),(R (R Z7287 u82 82) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3495,(R (R Z7670 u104 104) u116 116),(R Z113 u35 35)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4977 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1925,(R Z6007 u68 68),Z1925,Z1925⟩,⟨Z2773,(R (R Z6914 u82 82) u116 116),Z2773,Z2773⟩⟩,⟨⟨(R u79 Z341 79),Z3697,(R Z7840 u116 116),(R u79 Z341 79)⟩,⟨Z1288,(R (R Z5333 u86 86) u106 106),Z1288,Z1288⟩,⟨Z2107,(R Z6232 u82 82),Z2107,Z2107⟩,⟨Z2961,(R Z7049 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z574,Z3863,Z574,Z574⟩,⟨(R u20 Z1412 20),(R (R Z5562 u48 48) u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6715 u68 68),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3120,(R Z7187 u82 82),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z738 15),Z4758,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1723,(R (R Z5792 u48 48) u112 112),Z1723,Z1723⟩,⟨(R u113 Z2529 113),(R (R Z6815 u68 68) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),Z7341,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3539,Z7744,(R u1 Z206 1)⟩,⟨Z1082,(R Z5019 u76 76),Z1082,Z1082⟩,⟨Z1941,Z6063,Z1941,Z1941⟩,⟨(R Z2803 u86 86),Z6959,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u88 Z393 88),Z3737,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1318,(R Z5379 u86 86),Z1318,Z1318⟩,⟨Z2142,(R Z6440 u116 116),Z2142,Z2142⟩,⟨Z2998,Z7097,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z3959 u48 48) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1470 u30 30),(R (R Z5639 u48 48) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2340,(R Z6738 u68 68),Z2340,Z2340⟩,⟨(R u127 Z3163 127),(R Z7225 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4819 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u99 Z1797 99),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u49 Z2549 49),(R Z6846 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3273 63),(R Z7416 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,Z7484,(R u65 Z22 65)⟩,⟨(R u20 Z875 20),(R Z4884 u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1835,(R (R Z5865 u48 48) u112 112),Z1835,Z1835⟩,⟨(R u20 Z2665 20),(R Z6877 u68 68),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z270,Z3614,(R Z7767 u116 116),Z270⟩,⟨Z1168,(R (R Z5111 u48 48) u112 112),Z1168,Z1168⟩,⟨(R Z1976 u104 104),Z6163,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2859,(R Z7013 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z475,Z3799,Z475,Z475⟩,⟨Z1377,(R Z5436 u106 106),Z1377,Z1377⟩,⟨(R u99 Z2217 99),Z6611,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u127 Z3051 127),(R Z7153 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4538 u48 48) u112 112),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z5723,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R Z2372 u48 48),(R (R Z6762 u68 68) u82 82),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u94 Z3213 94),(R (R Z7273 u82 82) u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3454,(R Z7645 u104 104),(R u1 Z43 1)⟩,⟨(R u20 Z972 20),(R (R Z4942 u76 76) u86 86),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1905,(R Z5957 u68 68),Z1905,Z1905⟩,⟨(R u113 Z2743 113),Z6899,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z300,Z3665,(R Z7825 u104 104),Z300⟩,⟨Z1260,(R (R (R Z5174 u48 48) u106 106) u112 112),Z1260,Z1260⟩,⟨Z2042,(R Z6214 u82 82),Z2042,Z2042⟩,⟨(R u49 Z2930 49),(R Z7034 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z512,Z3841,Z512,Z512⟩,⟨Z1400,Z5532,Z1400,Z1400⟩,⟨Z2252,(R Z6680 u116 116),Z2252,Z2252⟩,⟨Z3095,(R Z7171 u116 116),Z3095,Z3095⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4710 u48 48) u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5758,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6786 u68 68) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z7291 u82 82) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3510,(R Z7675 u116 116),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1027,(R Z4989 u76 76),Z1027,Z1027⟩,⟨Z1929,(R Z6015 u68 68),Z1929,Z1929⟩,⟨Z2778,Z6920,Z2778,Z2778⟩⟩,⟨⟨Z349,Z3704,Z7845,Z349⟩,⟨Z1296,(R (R Z5356 u86 86) u106 106),Z1296,Z1296⟩,⟨Z2122,(R Z6282 u116 116),Z2122,Z2122⟩,⟨Z2978,Z7055,Z2978,Z2978⟩⟩,⟨⟨Z583,Z3873,Z583,Z583⟩,⟨Z1424,(R (R Z5573 u48 48) u112 112),Z1424,Z1424⟩,⟨Z2312,(R Z6723 u68 68),Z2312,Z2312⟩,⟨Z3124,(R Z7194 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z743 79),(R Z4785 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1736,(R Z5799 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2534 113),(R (R Z6822 u68 68) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),Z7356,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3561,(R Z7749 u104 104),(R u65 Z226 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5027 u76 76),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z1949,Z6087,Z1949,Z1949⟩,⟨(R u63 Z2811 63),(R Z6975 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3743,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1326 94),(R (R (R Z5386 u48 48) u86 86) u112 112),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2146,Z6471,Z2146,Z2146⟩,⟨Z3009,Z7105,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z646 79),(R Z4078 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1480 94),(R (R Z5649 u48 48) u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2344,(R Z6743 u68 68),Z2344,Z2344⟩,⟨Z3175,(R Z7233 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z760 15),(R Z4831 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u99 Z1801 99),(R (R Z5828 u48 48) u112 112),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u113 Z2573 113),(R (R Z6860 u68 68) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3295 127),Z7429,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3397,Z7488,(R u65 Z28 65)⟩,⟨(R u20 Z924 20),(R (R Z4894 u48 48) u112 112),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1843 u35 35),Z5872,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2700,(R (R Z6881 u68 68) u116 116),Z2700,Z2700⟩⟩,⟨⟨Z277,Z3618,(R Z7799 u104 104),Z277⟩,⟨(R u88 Z1217 88),(R (R Z5144 u48 48) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2001,(R Z6175 u82 82),Z2001,Z2001⟩,⟨Z2871,(R Z7018 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z482,Z3814,Z482,Z482⟩,⟨Z1387,Z5464,Z1387,Z1387⟩,⟨(R u99 Z2224 99),(R Z6620 u116 116),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u127 Z3062 127),(R Z7157 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4574 u48 48) u112 112),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5733 u106 106),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2394,(R Z6769 u68 68),Z2394,Z2394⟩,⟨Z3217,(R (R Z7277 u82 82) u104 104),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3460,Z7650,(R u65 Z68 65)⟩,⟨(R u20 Z979 20),(R (R Z4950 u76 76) u86 86),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1913,(R (R Z5962 u68 68) u82 82),Z1913,Z1913⟩,⟨Z2753,(R Z6904 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z317 15),Z3677,(R Z7829 u104 104),(R u15 Z317 15)⟩,⟨Z1268,Z5185,Z1268,Z1268⟩,⟨(R Z2051 u48 48),(R (R Z6222 u82 82) u116 116),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u113 Z2943 113),(R Z7038 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3848,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1404,(R (R Z5538 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2262,Z6695,Z2262,Z2262⟩,⟨Z3101,(R Z7176 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z727 15),(R Z4737 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2511 49),(R (R Z6790 u68 68) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3242 63),(R Z7304 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3524,Z7680,(R u20 Z155 20)⟩,⟨Z1063,(R Z5004 u76 76),Z1063,Z1063⟩,⟨Z1933,(R Z6023 u68 68),Z1933,Z1933⟩,⟨Z2787,Z6930,Z2787,Z2787⟩⟩,⟨⟨Z364,Z3724,(R Z7852 u116 116),Z364⟩,⟨Z1303,(R (R Z5366 u86 86) u106 106),Z1303,Z1303⟩,⟨(R (R Z2133 u97 97) u106 106),Z6331,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2986,(R Z7065 u116 116),Z2986,Z2986⟩⟩,⟨⟨Z588,Z3877,Z588,Z588⟩,⟨(R Z1442 u84 84),(R (R Z5583 u48 48) u112 112),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2319,(R (R Z6728 u68 68) u116 116),Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R (R Z7199 u82 82) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4793 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1754,(R (R Z5803 u48 48) u112 112),Z1754,Z1754⟩,⟨Z2541,(R (R Z6826 u68 68) u116 116),Z2541,Z2541⟩,⟨(R u127 Z3262 127),(R Z7374 u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3572,(R Z7753 u104 104),(R u65 Z237 65)⟩,⟨Z1148,(R (R Z5040 u76 76) u106 106),Z1148,Z1148⟩,⟨Z1958,(R Z6102 u82 82),Z1958,Z1958⟩,⟨(R u63 Z2826 63),Z6980,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3749,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1338 u82 82),(R (R Z5398 u86 86) u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2150,(R Z6484 u116 116),Z2150,Z2150⟩,⟨(R Z3015 u106 106),Z7112,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z657 79),Z4142,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1499,(R (R Z5676 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2353,(R Z6747 u68 68),Z2353,Z2353⟩,⟨Z3189,(R Z7237 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z766 15),(R Z4852 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R u49 Z2595 49),(R (R Z6864 u68 68) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3317,Z7433,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37742 ok37742)
