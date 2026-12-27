import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34715 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 7231925398996240449556) (lf 57349)) (node (lf 1318945) (lf 13087703164) (lf 9003074076237361938520) (lf 1318945)) (node (lf 59929625468997) (lf 98966516170780) (lf 59929625468997) (lf 59929625468997)) (node (lf 1117024664420122824) (lf 1080987064193646688) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 11476770955) (lf 3391829) (lf 945863679390810148) (lf 11476770955)) (node (lf 1466419) (lf 1008923977362178134) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 112162400469046) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913395) (lf 115461539381304) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 3539325) (lf 8707746006181656166450) (lf 10134659219)) (node (lf 103916399648923) (lf 10469212184) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398278219) (lf 7084369475098456277038) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018101) (lf 294920) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550643867) (lf 927848736091652124) (lf 9002956967253887303740) (lf 12550643867)) (node (lf 97926681115943859833552900) (lf 981890277923356696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345474265) (lf 9150512907644345892928) (lf 141302345474265) (lf 141302345474265)) (node (lf 17248952545) (lf 7969660049559096819724) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597575) (lf 3309881) (lf 9002857866071852417044) (lf 1597575)) (node (lf 15101075617) (lf 900827140340645946) (lf 15101075617) (lf 15101075617)) (node (lf 1062970472097464516) (lf 8265060165114212745244) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930667) (lf 134153237331976) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887797112474236461060) (lf 3195229) (lf 1098993765584617508) (lf 9887797112474236461060)) (node (lf 8929061901273753084066) (lf 702640708586242064) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103367511432038939215052822) (lf 112163071557696) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007157) (lf 1062957277017636932) (lf 2007157) (lf 2007157))) (node (node (lf 46730922074117) (lf 878301992559493136) (lf 945859281344233528) (lf 46730922074117)) (node (lf 1423205656265465914) (lf 13422362648) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 9224371956382669815962) (lf 900825490670551104) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558125) (lf 103358120001544) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85835946946058649289785356) (lf 1597620) (lf 134153572876356) (lf 85835946946058649289785356)) (node (lf 113812943986823) (lf 1117004865827602456) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990885) (lf 9150503904843137646664) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 909804095509299212) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 120956211920916) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 109964249694280) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1071978770998050958) (lf 1008892086760243228) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211047) (lf 860290892853379092) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154255887) (lf 3342691) (lf 1062958370958917670) (lf 3154255887)) (node (lf 65424767508531) (lf 95667175669776) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106603593) (lf 13422788680) (lf 48934106603593) (lf 48934106603593)) (node (lf 1117027414004498612) (lf 15839256684) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1677910023) (lf 1597464) (lf 13556596792) (lf 1677910023)) (node (lf 516143) (lf 1116988373152940056) (lf 516143) (lf 516143)) (node (lf 68725987057693) (lf 117659824472148) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 1062957271447273480) (lf 1007727) (lf 1007727))) (node (node (lf 103914386137229) (lf 14631067738) (lf 134153707094086) (lf 103914386137229)) (node (lf 1477229061188665352) (lf 1080983764853276696) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 7315693605) (lf 9150548943038434689100) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 9002893890470824935436) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133315338245) (lf 3244363) (lf 11408850980) (lf 40133315338245)) (node (lf 1433647) (lf 113262784577614) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 12215287862) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8855513644349823500462) (lf 891806191083634730) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143082815497) (lf 3342709) (lf 990885382684344362) (lf 18143082815497)) (node (lf 66524279136281) (lf 98965710864400) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287234073) (lf 16643981396) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577781943) (lf 972854491231649800) (lf 16577781943) (lf 16577781943))) (node (node (lf 48932092846101) (lf 136350381572120) (lf 7453367414664683094076) (lf 48932092846101)) (node (lf 614467) (lf 918834384642424856) (lf 614467) (lf 614467)) (node (lf 121510666272924) (lf 9150485880549023481910) (lf 121510666272924) (lf 121510666272924)) (node (lf 1958079) (lf 972892974139195400) (lf 1958079) (lf 1958079))) (node (node (lf 188431) (lf 918841538044854318) (lf 118761349382226) (lf 188431)) (node (lf 129206509478091) (lf 10469670940) (lf 129206509478091) (lf 129206509478091)) (node (lf 1892551) (lf 1008926169741606996) (lf 1892551) (lf 1892551)) (node (lf 3473695) (lf 8707854071681992327180) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 90119) (lf 3522863) (lf 846758097833099284) (lf 90119)) (node (lf 6509830173) (lf 900827140072210486) (lf 6509830173) (lf 6509830173)) (node (lf 12249052438445024641036) (lf 98966516498460) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7181262891) (lf 6375653384) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3424599) (lf 1098986069003108388) (lf 11476885643)) (node (lf 11289920813158002606098) (lf 1008926174237950042) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327672045589) (lf 136351656640566) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255332403) (lf 882810542942093372) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013723795) (lf 3441023) (lf 7969903264829696196658) (lf 12013723795)) (node (lf 138001260109995) (lf 864776894657298456) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608357357895706) (lf 9150449847353957941294) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284696) (lf 129749620129800) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550627467) (lf 981891931620196380) (lf 9003002003250161090620) (lf 12550627467)) (node (lf 8412634141899923931268) (lf 105561438289944) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005191840) (lf 1080969471202066496) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3187075) (lf 882782497342259212) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3522875) (lf 7969876226739257507860) (lf 1335443)) (node (lf 352291) (lf 107214866645050) (lf 352291) (lf 352291)) (node (lf 8707854107422429315212) (lf 8043708243428550230044) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623630630988) (lf 860290892316508172) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 86321394720901) (lf 3342685) (lf 1062970465587003428) (lf 86321394720901)) (node (lf 103915996995733) (lf 864770297587499024) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415303) (lf 123158187999296) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727597867093) (lf 990900776048754758) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046450943836164) (lf 927848735286345744) (lf 1098981670956531768) (lf 10182981046450943836164)) (node (lf 106115557187741) (lf 14362001432) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057755) (lf 1116998272784728128) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 118753161838600) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663780156267462668) (lf 13087752250) (lf 9002956971651933814852) (lf 85837127663780156267462668)) (node (lf 8486466157489772093634) (lf 1117005965339246616) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990887) (lf 109959484964936) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 7231970430594467725324) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 8117513229723985657876) (lf 13221666949)) (node (lf 58827831894059) (lf 1080973872671359048) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618231379) (lf 102266258800686) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449927759) (lf 9932890132) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301985295) (lf 3342701) (lf 15838576678) (lf 5301985295)) (node (lf 65424633258023) (lf 105562780467216) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526963769431) (lf 123158993305676) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 16375513183) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 105564055535640) (lf 14764703800) (lf 5838921751)) (node (lf 1564847) (lf 109963242962968) (lf 1564847) (lf 1564847)) (node (lf 68725718491165) (lf 12080611412) (lf 68725718491165) (lf 68725718491165)) (node (lf 115457138689183988937637950) (lf 990900775847247880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6936696433977169445004) (lf 15033983072) (lf 9003002008747719229510) (lf 6936696433977169445004)) (node (lf 14564270279) (lf 123153624596504) (lf 14564270279) (lf 14564270279)) (node (lf 1941733) (lf 1008918475039309900) (lf 1941733) (lf 1941733)) (node (lf 3424537) (lf 8117477196528920117260) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740205143286557491204) (lf 3391821) (lf 108856349229092) (lf 9740205143286557491204)) (node (lf 16040452267) (lf 1008919579315667022) (lf 16040452267) (lf 16040452267)) (node (lf 64327403610195) (lf 13691682892) (lf 64327403610195) (lf 64327403610195)) (node (lf 202317723713644) (lf 1098983323848310826) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1224996691971768328) (lf 3424633) (lf 107763548586026) (lf 1224996691971768328)) (node (lf 1405189058262908952) (lf 837748701165731856) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 103971162662587912732344344) (lf 136353804124246) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 66528440393785) (lf 846758097832804360) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 84626873552489231146975240) (lf 10940022812) (lf 8117450201319434911804) (lf 84626873552489231146975240)) (node (lf 1663171) (lf 981884780365135896) (lf 1663171) (lf 1663171)) (node (lf 778327) (lf 1116992771199762486) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 1062968266563715080) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 981891932828155950) (lf 120960775323736) (lf 1319067)) (node (lf 8634058124478226456770) (lf 131951865233436) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175128777) (lf 1117015860944044116) (lf 16175128777) (lf 16175128777)) (node (lf 3195173) (lf 9932406804) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3277107) (lf 972858889278521364) (lf 1106053)) (node (lf 4362346513) (lf 107214598209590) (lf 4362346513) (lf 4362346513)) (node (lf 112713566560397) (lf 864776895999770652) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 107758515421192) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559947) (lf 3277145) (lf 990902974870536228) (lf 15944059559947)) (node (lf 133602945179827) (lf 119859854671962) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762974726248130400632852) (lf 112162668904506) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 945860937725395004) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 1335363) (lf 129754318340146) (lf 14161436819)) (node (lf 9224227824150619963546) (lf 1080949679992307736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003542139083) (lf 837769598329110582) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 115454224154632) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 1116999920441557020) (lf 7969903274725300846660) (lf 1286173)) (node (lf 47834058006599) (lf 981894675969933336) (lf 47834058006599) (lf 47834058006599)) (node (lf 876645) (lf 9150548936441364922432) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 9395552268) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3408193) (lf 108861583835156) (lf 872488965)) (node (lf 160531180961796) (lf 102265521143866) (lf 160531180961796) (lf 160531180961796)) (node (lf 61028197556239) (lf 1080949679992766492) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080994218402152652) (lf 9396019212) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 702640716170477700) (lf 3440993) (lf 107756703383590) (lf 702640716170477700)) (node (lf 103366241173652) (lf 1008885487810838544) (lf 103366241173652) (lf 103366241173652)) (node (lf 135804116066455) (lf 112163608428616) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724918087124272316500) (lf 14094426194) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 810733704834072708) (lf 981891930814890000) (lf 945863679390810168) (lf 810733704834072708)) (node (lf 105565801365684) (lf 16643981336) (lf 105565801365684) (lf 105565801365684)) (node (lf 51133398294557) (lf 109963243389000) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 12616957960) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230805) (lf 13423370312) (lf 8707854102468317904964) (lf 121506572230805)) (node (lf 8486466157489704943750) (lf 123151745450008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925315) (lf 9150593976835685220424) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 8707709956493916209164) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 8707836061681529323540) (lf 4764803079)) (node (lf 102816082649227) (lf 112163272949836) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 113261375242286) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194343) (lf 1062954525352886292) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 3441009) (lf 7231925411090868355114) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 9664364560) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882073) (lf 13825114190) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986667575) (lf 990910678095855704) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 112163272884248) (lf 990907372917112888) (lf 14429642887)) (node (lf 11806492703664705601568) (lf 117659824472088) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 105181121517887267174711324) (lf 7527136373262611120182) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2105567) (lf 945866977925742600) (lf 2105567) (lf 2105567))) (node (node (lf 8117414155484147122316) (lf 16643981379) (lf 129755928952906) (lf 8117414155484147122316)) (node (lf 50033081294923) (lf 95667980976156) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676933) (lf 963883578277150798) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 118756651761676) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1812045835) (lf 3490127) (lf 118753161838628) (lf 1812045835)) (node (lf 1433745) (lf 113262784905294) (lf 1433745) (lf 1433745)) (node (lf 51132995624981) (lf 14631207002) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175194349) (lf 12819251250) (lf 16175194349) (lf 16175194349))) (node (node (lf 1204243) (lf 3187075) (lf 115460130095146) (lf 1204243)) (node (lf 33539064422427) (lf 900799095949033488) (lf 33539064422427) (lf 33539064422427)) (node (lf 136903762043081) (lf 14630748250) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872528070710259515448) (lf 945837291111350280) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 84628054252200188107194376) (lf 107214464581660) (lf 7969885255928744820796) (lf 84628054252200188107194376)) (node (lf 55531042054213) (lf 864793387331960856) (lf 55531042054213) (lf 55531042054213)) (node (lf 1827031) (lf 102262903570490) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 666609713080860684) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269911) (lf 1080971124630487086) (lf 134155183489116) (lf 1269911)) (node (lf 8634058124478159274122) (lf 7600842270470639566876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712081637) (lf 8265123247394833252438) (lf 16712081637) (lf 16712081637)) (node (lf 3326245) (lf 1062930883167944724) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 7231970434992514236436) (lf 1597573)) (node (lf 12953329821) (lf 1080971125167358006) (lf 12953329821) (lf 12953329821)) (node (lf 130306960629957) (lf 8043681221830785957916) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250155) (lf 115461539381256) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887580933094851559428) (lf 3440987) (lf 14764703780) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 123158389555296) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426915254343) (lf 131953878499386) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315731) (lf 945863686705791044) (lf 16846315731) (lf 16846315731))) (node (node (lf 46730922074131) (lf 9664225296) (lf 9003001997752602951730) (lf 46730922074131)) (node (lf 68723839311931) (lf 1474584) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029675210) (lf 1080963978207559734) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 990885382684229640) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 11678277678) (lf 115461874925636) (lf 33537050976269)) (node (lf 98531217821732469624815622) (lf 927853678659469336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942187) (lf 1116998269026631744) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 7231925394598193938444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 8117477200926966628372) (lf 1409392645)) (node (lf 1315106069256880132) (lf 1116998271643877440) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532717255) (lf 8265105201110486532124) (lf 131405532717255) (lf 131405532717255)) (node (lf 130307833233612) (lf 1098983321835044876) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 918820095354028164) (lf 3539297) (lf 945863679390810150) (lf 918820095354028164)) (node (lf 1098981675319574676) (lf 85771570872336) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798002144061472918) (lf 119860189937736) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641205941) (lf 14967046232) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 810733704834072708) (lf 89620666875928) (lf 1098986069003108408) (lf 810733704834072708)) (node (lf 105565801316508) (lf 864786790262095896) (lf 105565801316508) (lf 105565801316508)) (node (lf 68725987057749) (lf 113261777944654) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056887) (lf 13153894408) (lf 1056887) (lf 1056887))) (node (node (lf 103914654638229) (lf 13826023502) (lf 115462009143366) (lf 103914654638229)) (node (lf 48933166964745) (lf 1008923970718318616) (lf 48933166964745) (lf 48933166964745)) (node (lf 8929278100447367282850) (lf 1008918473160163404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 7748515293456293724172) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355901063) (lf 3490121) (lf 9003074038853966594068) (lf 13355901063)) (node (lf 1053944579064422562) (lf 1080976073842098252) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605092909203) (lf 123156980039726) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040943791) (lf 778276) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 3539313) (lf 882798990016839722) (lf 13892968591)) (node (lf 1107989974220161174) (lf 131951059927056) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426865737) (lf 14362001492) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130743) (lf 76969572139016) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945346069) (lf 117660831105048) (lf 1062970465587003448) (lf 48929945346069)) (node (lf 1153027620231151776) (lf 136351522422808) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123709890863261) (lf 8265006136212335362102) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056383) (lf 14496235528) (lf 2056383) (lf 2056383))) (node (node (lf 270351) (lf 107214464729134) (lf 9002983996548232970314) (lf 270351)) (node (lf 99740291179273090748661770) (lf 105563585773596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798631) (lf 981902372551442516) (lf 7986798631) (lf 7986798631)) (node (lf 3490077) (lf 7969939272735994298380) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2885902347) (lf 3227987) (lf 12616957988) (lf 2885902347)) (node (lf 1581201) (lf 131954482479188) (lf 1581201) (lf 1581201)) (node (lf 51133264076869) (lf 1474684) (lf 51133264076869) (lf 51133264076869)) (node (lf 1974509) (lf 107764957872184) (lf 1974509) (lf 1974509))) (node (node (lf 5570207763) (lf 3416479) (lf 9003001993354556440618) (lf 5570207763)) (node (lf 67623924883483) (lf 1008885487811330064) (lf 67623924883483) (lf 67623924883483)) (node (lf 136354006221000) (lf 136355548954736) (lf 136354006221000) (lf 136354006221000)) (node (lf 13872528070710125068344) (lf 2550431752) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 6107127827) (lf 864780749122306076) (lf 120958896275516) (lf 6107127827)) (node (lf 97926681115943860034904130) (lf 918839882200645656) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 12986944728738600517664) (lf 7527172407557188288576) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8657838145) (lf 7305577262904345001996) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237135) (lf 113262785364046) (lf 9002984000946279481426) (lf 1237135)) (node (lf 42336231399437) (lf 837768497206870044) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712081609) (lf 9150666042126304673878) (lf 16712081609) (lf 16712081609)) (node (lf 3309863) (lf 945837291111497748) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 97866467393556) (lf 90117)) (node (lf 2214830105) (lf 878304194132918326) (lf 9003074078436385194076) (lf 2214830105)) (node (lf 51132458639373) (lf 963869286773473308) (lf 51132458639373) (lf 51132458639373)) (node (lf 1925227) (lf 1117024657305698416) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 3424597) (lf 972885277557686308) (lf 13624254603)) (node (lf 32439284424723) (lf 1080981571400237142) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327403610133) (lf 12214501430) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679251) (lf 120959097602104) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403094675) (lf 3359103) (lf 108863597101106) (lf 10403094675)) (node (lf 138001394393267) (lf 98966515712024) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626206978123) (lf 9150404811357684154414) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956283609) (lf 115454224138248) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14698127515) (lf 107212853379100) (lf 8117540273311982485564) (lf 14698127515)) (node (lf 112713432342661) (lf 1008911876090232856) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709890961569) (lf 963875879145603136) (lf 123709890961569) (lf 123709890961569)) (node (lf 17248821441) (lf 8707529812508821061644) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1204363) (lf 3359035) (lf 7453367392674450538516) (lf 1204363)) (node (lf 1335331) (lf 918841538850160698) (lf 1335331) (lf 1335331)) (node (lf 990904631520952460) (lf 918820094212669468) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727060930661) (lf 860268902083624972) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 86321394720907) (lf 3244381) (lf 990910671452045348) (lf 86321394720907)) (node (lf 8929043885775664726162) (lf 9663873040) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748167) (lf 113262583201856) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867123) (lf 1098986074036666436) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182728842672787832836) (lf 878304191582781456) (lf 972880879511109688) (lf 10182728842672787832836)) (node (lf 1423205656064114716) (lf 13690830872) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1810525) (lf 105565196550208) (lf 1810525) (lf 1810525)) (node (lf 70926889558109) (lf 107756703383560) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85837127537679366701088780) (lf 12215148598) (lf 7969939303522319876164) (lf 85837127537679366701088780)) (node (lf 127008023060679) (lf 113255335444504) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 963880277192114248) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 9395699724) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 129752305074196) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 963880284506996808) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1071978770998018190) (lf 1080949680798302236) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211023) (lf 882810540257738772) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 3178861) (lf 14093533222) (lf 5301739535)) (node (lf 31339772698647) (lf 12080775184) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 113263388508236) (lf 66526426882133) (lf 66526426882133)) (node (lf 134706416615604) (lf 15838576735) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 3691192343) (lf 100066497314840) (lf 1062960569982206008) (lf 3691192343)) (node (lf 1581247) (lf 95665833492504) (lf 1581247) (lf 1581247)) (node (lf 68725718556749) (lf 119858847760468) (lf 68725718556749) (lf 68725718556749)) (node (lf 974959) (lf 1098986069003108360) (lf 974959) (lf 974959))) (node (node (lf 121506572181645) (lf 14631329882) (lf 8707809067571555745862) (lf 121506572181645)) (node (lf 1477229061188648968) (lf 1117012562409111576) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 7852564549) (lf 8265123241897275113548) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 108861046964236) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40133852274697) (lf 3260747) (lf 11945787428) (lf 40133852274697)) (node (lf 11142328850567594852366) (lf 963883583041880142) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 12483723322) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1974385) (lf 12819185706) (lf 1974385) (lf 1974385))) (node (node (lf 10035172900632860393480) (lf 3252619) (lf 103365502009386) (lf 10035172900632860393480)) (node (lf 66524816023577) (lf 98965711192080) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526963769369) (lf 1015892) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577650871) (lf 1062926485121237000) (lf 16577650871) (lf 16577650871))) (node (node (lf 31338296188937) (lf 136352529055768) (lf 107764756545596) (lf 31338296188937)) (node (lf 680003) (lf 927841584031383576) (lf 680003) (lf 680003)) (node (lf 123160135041180) (lf 7896125297933001785398) (lf 123160135041180) (lf 123160135041180)) (node (lf 9445859000902036996286) (lf 990907372917112840) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 516119) (lf 927848737299611694) (lf 120960372670546) (lf 516119)) (node (lf 113813212455051) (lf 117658213859356) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911047) (lf 1080983764853276756) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 9003074034455920082956) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155655) (lf 3162419) (lf 882786895388934164) (lf 155655)) (node (lf 2214797329) (lf 918841538581725238) (lf 2214797329) (lf 2214797329)) (node (lf 12249124504285601103884) (lf 7084369465202851627036) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040960235) (lf 97862910623752) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3490135) (lf 13288128548) (lf 13624500363)) (node (lf 11289920815357025861650) (lf 1008926176385433690) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135043605) (lf 12214829110) (lf 64327135043605) (lf 64327135043605)) (node (lf 7718199347) (lf 891816086688284732) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161207443) (lf 3473791) (lf 115460666966066) (lf 14161207443)) (node (lf 7010609527555859234970) (lf 900805692213133336) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733439179) (lf 8265069182209072152622) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 134148203511816) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 1008895937198424092) (lf 108864805060676) (lf 14698111115)) (node (lf 1026930679425286276) (lf 918844280247222296) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153045214564941984) (lf 1116998268757901376) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195139) (lf 9395535884) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3277117) (lf 8117450179329202356244) (lf 1597587)) (node (lf 417827) (lf 963877535123947578) (lf 417827) (lf 417827)) (node (lf 1062970472097415308) (lf 8265069172313467502620) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13429788193594314408036) (lf 882810539720867852) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 112709673787525) (lf 3318163) (lf 882798990016725030) (lf 112709673787525)) (node (lf 134702859460787) (lf 900799095143333904) (lf 134702859460787) (lf 134702859460787)) (node (lf 119311441649815) (lf 131954281152576) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306045013) (lf 13557555274) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10182981046451145187332) (lf 89619862028304) (lf 891820483057057848) (lf 10182981046451145187332)) (node (lf 103916399665309) (lf 14630469656) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332555816989) (lf 105565196877888) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 134148203675656) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736230924) (lf 12886237248) (lf 8117540277710028996676) (lf 85837127663781805736230924)) (node (lf 7896134315035445444742) (lf 113258019799064) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892547) (lf 8265105225299742343240) (lf 1892547) (lf 1892547)) (node (lf 3260685) (lf 7453331359479384997900) (lf 3260685) (lf 3260685)))) (node (node (node (lf 107762072780933) (lf 3211591) (lf 8707809040083765051412) (lf 107762072780933)) (node (lf 10994736881380318601250) (lf 1080973874818842696) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102158438020456222141603906) (lf 105564793733166) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449927727) (lf 945860935041040404) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956875) (lf 3285391) (lf 16375513126) (lf 9731956875)) (node (lf 65424633258007) (lf 109960827043856) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348761) (lf 131955086458956) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147479) (lf 990907379560972370) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 107215269134360) (lf 15838576696) (lf 12282159251)) (node (lf 1581121) (lf 112162266251288) (lf 1581121) (lf 1581121)) (node (lf 105181121531399715726983244) (lf 117659824783446) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105595) (lf 1062958370958917640) (lf 2105595) (lf 2105595))) (node (node (lf 8117288054694580748428) (lf 16107462768) (lf 115462277578826) (lf 8117288054694580748428)) (node (lf 14564270277) (lf 1117024657037197336) (lf 14564270277) (lf 14564270277)) (node (lf 2007269) (lf 981897974504915022) (lf 2007269) (lf 2007269)) (node (lf 3473689) (lf 8707773006888699510796) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9740205143287027277830) (lf 3359055) (lf 111055640920100) (lf 9740205143287027277830)) (node (lf 131403384971407) (lf 1080977173353726030) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972369429) (lf 13825900622) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657395039200723052) (lf 105015306289202) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956877) (lf 3449251) (lf 108863060230186) (lf 9731956877)) (node (lf 1405189058732695576) (lf 837748703850086416) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 103972048137830297584173080) (lf 14362312790) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 70926621122617) (lf 882786895388639240) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 84628054144109948558278664) (lf 10469531676) (lf 8707746011679214305340) (lf 84628054144109948558278664)) (node (lf 1728707) (lf 1008906378532012056) (lf 1728707) (lf 1728707)) (node (lf 778319) (lf 9150593966940080570422) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 1098997064119549960) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 1008913530592428078) (lf 129756868477016) (lf 1319063)) (node (lf 8043708269824413548682) (lf 136349911810076) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974503) (lf 123153624596564) (lf 1974503) (lf 1974503)) (node (lf 3227941) (lf 945837291111481364) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3309875) (lf 990873288056438804) (lf 1138821)) (node (lf 6509830161) (lf 963877534855512118) (lf 6509830161) (lf 6509830161)) (node (lf 130306960629963) (lf 8265006121918684200988) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040943819) (lf 111063492804616) (lf 16040943819) (lf 16040943819))) (node (node (lf 42332338626571) (lf 3293529) (lf 1062960569982205988) (lf 42332338626571)) (node (lf 102816485367955) (lf 1080987068958376032) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400518164) (lf 113262180548666) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662515) (lf 13153894463) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 13086916643) (lf 134152364916786) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 1116978477548142616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733373595) (lf 864791196093382710) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 134148203528200) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944730714125) (lf 89620667662364) (lf 8117477227315245695044) (lf 15944730714125)) (node (lf 98531217821735768226848834) (lf 1008916274136809496) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942181) (lf 9150593972437638709312) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 1062926485121449996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 8117459186528457113620) (lf 1409359877)) (node (lf 160535408844834) (lf 107214866972730) (lf 160535408844834) (lf 160535408844834)) (node (lf 12322848423038629232654) (lf 1116978477548601372) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 131957302051044) (lf 945860934504169484) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 7526974222789667537028) (lf 3473761) (lf 458790) (lf 7526974222789667537028)) (node (lf 134153036538034) (lf 1080943082922508304) (lf 134153036538034) (lf 134153036538034)) (node (lf 9076798002144061571270) (lf 113263120072776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936101522781798484) (lf 14093639762) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 85771907383428) (lf 1008895936393117712) (lf 972885277557686328) (lf 85771907383428)) (node (lf 864795044787683484) (lf 1015832) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 68725718605901) (lf 927853685504589900) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672121417788) (lf 972880879511109640) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386186381) (lf 13691543628) (lf 9003002007648207601732) (lf 103914386186381)) (node (lf 1646665) (lf 131948912214040) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 1008916276016054344) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 7305793435686459179020) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 9002983966861419020308) (lf 4764852231)) (node (lf 129205167055019) (lf 963882483530252364) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222074355730) (lf 11677630510) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194319) (lf 1098983322371915796) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 3457393) (lf 7305712387385840779306) (lf 13892706443)) (node (lf 135801968418967) (lf 117657408552976) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287332425) (lf 131955220676686) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130803) (lf 1098999268176199772) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 113262784528408) (lf 1098993765584617528) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 119858847760408) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 123709890977997) (lf 7600923349557583544374) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105535) (lf 990902974870536200) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615890572) (lf 16644595832) (lf 134153975529546) (lf 8117414157133615890572)) (node (lf 58829174317131) (lf 12080873500) (lf 58829174317131) (lf 58829174317131)) (node (lf 16443547845) (lf 8265123242996786741326) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 120955675049996) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2885787659) (lf 3539279) (lf 120952453529636) (lf 2885787659)) (node (lf 1974447) (lf 117660831105108) (lf 1974447) (lf 1974447)) (node (lf 64327135158341) (lf 15033860192) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194349) (lf 11946156082) (lf 16175194349) (lf 16175194349))) (node (node (lf 1543675923) (lf 3219847) (lf 118758665027626) (lf 1543675923)) (node (lf 67624059232299) (lf 8043708236831480463376) (lf 67624059232299) (lf 67624059232299)) (node (lf 136904298930377) (lf 131956428636256) (lf 136904298930377) (lf 136904298930377)) (node (lf 113643749955258445950812216) (lf 972858889278226440) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3959660571) (lf 878301993364799516) (lf 111063291478076) (lf 3959660571)) (node (lf 46734143692805) (lf 1008908577555300376) (lf 46734143692805) (lf 46734143692805)) (node (lf 1827023) (lf 9150566947541339553850) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 6567707499954620760076) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269903) (lf 1116999921649516590) (lf 134156257230956) (lf 1269903)) (node (lf 1679437) (lf 8264925057125391384604) (lf 1679437) (lf 1679437)) (node (lf 1974501) (lf 8855446079352376918102) (lf 1974501) (lf 1974501)) (node (lf 3162407) (lf 1098959680723779604) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 103364025614356) (lf 1138823)) (node (lf 15100813469) (lf 1116992774085738550) (lf 15100813469) (lf 15100813469)) (node (lf 121509793800333) (lf 8265042150715703230492) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 120952453586952) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000833945388945089052676) (lf 3490139) (lf 15838576676) (lf 81000833945388945089052676)) (node (lf 133602945163411) (lf 1117024662070427760) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426780905495) (lf 136351925076026) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846315699) (lf 972885284470063172) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190509587) (lf 13087408144) (lf 882808885621522488) (lf 46731190509587)) (node (lf 68723570860061) (lf 12214255640) (lf 68723570860061) (lf 68723570860061)) (node (lf 8191345281055680184474) (lf 1116992775226589238) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 882803388063301640) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 11677491246) (lf 118760409858116) (lf 51129237020685)) (node (lf 98531217821735768159698950) (lf 112155823800344) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106994141370981130044981282) (lf 918844280784126024) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 97865930522636) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 8707773011286746021908) (lf 2483134469)) (node (lf 56628540203047) (lf 1116999922857476160) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813078204559) (lf 8265123215508996046876) (lf 113813078204559) (lf 113813078204559)) (node (lf 131957302001868) (lf 860280997248581652) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 918820095555379332) (lf 3162467) (lf 1062957271447273510) (lf 918820095555379332)) (node (lf 134153036538004) (lf 7084252365015470014480) (lf 134153036538004) (lf 134153036538004)) (node (lf 9076798001593970114710) (lf 123158724870216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136355885498596) (lf 14765514844) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 98966516703364) (lf 107212852920344) (lf 13288128568) (lf 98966516703364)) (node (lf 532543) (lf 927837185984806936) (lf 532543) (lf 532543)) (node (lf 53332555767837) (lf 963883582035247182) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056879) (lf 945863679390810120) (lf 1056879) (lf 1056879))) (node (node (lf 121506840682645) (lf 1335380) (lf 118760544075846) (lf 121506840682645)) (node (lf 48933166948361) (lf 1080981565829988376) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 1117004865827668044) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 7969876222341210996748) (lf 3522833) (lf 3522833)))) (node (node (node (lf 108861718642823) (lf 3539273) (lf 3758407716) (lf 108861718642823)) (node (lf 1053937981793255562) (lf 1117004870861127756) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970954113218) (lf 131953073193006) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040911055) (lf 1564710) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 3178869) (lf 891806189405798442) (lf 7600842263877932630150)) (node (lf 135252682399894) (lf 136349106503696) (lf 135252682399894) (lf 135252682399894)) (node (lf 48933972287513) (lf 14630469716) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577880279) (lf 882782497342062600) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759301641) (lf 119859854393368) (lf 1098999263142838328) (lf 31337759301641)) (node (lf 1597507) (lf 12080611352) (lf 1597507) (lf 1597507)) (node (lf 123160135155916) (lf 8855301946572114755638) (lf 123160135155916) (lf 123160135155916)) (node (lf 2023663) (lf 14764703752) (lf 2023663) (lf 2023663))) (node (node (lf 778273) (lf 878301994572759086) (lf 8707854105766852788298) (lf 778273)) (node (lf 99740291233316286277107722) (lf 109961632350236) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 6912794663) (lf 1008923970718318676) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 9002956940865608237068) (lf 3522845) (lf 3522845)))) (node (node (node (lf 5033517067) (lf 3277139) (lf 972880879511109668) (lf 5033517067)) (node (lf 1974465) (lf 136352529055828) (lf 1974465) (lf 1974465)) (node (lf 64327672078421) (lf 102266795671606) (lf 64327672078421) (lf 64327672078421)) (node (lf 17248952557) (lf 111063492804664) (lf 17248952557) (lf 17248952557))) (node (node (lf 3422773267) (lf 3441021) (lf 846774590507515954) (lf 3422773267)) (node (lf 94905178124558541550665754) (lf 1116971880478834704) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867454570696) (lf 16107143280) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130805) (lf 3758391304) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107389979) (lf 900809546141335580) (lf 129754989428796) (lf 6107389979)) (node (lf 97926090784102505085681668) (lf 927847081589604376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106390194929471084095537184) (lf 9150485886046581620800) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018097) (lf 7453151215494289850380) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564823) (lf 117660831875158) (lf 9003002015344788996178) (lf 1564823)) (node (lf 59929625469003) (lf 864790094971142172) (lf 59929625469003) (lf 59929625469003)) (node (lf 2040049) (lf 1080981566635507798) (lf 2040049) (lf 2040049)) (node (lf 3326247) (lf 1098959680723795988) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 7748434233061047418900) (lf 155653)) (node (lf 2214830097) (lf 864791194952532022) (lf 2214830097) (lf 2214830097)) (node (lf 59928551661581) (lf 1008905283047260188) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742795) (lf 105012755791880) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3359063) (lf 990899676335603748) (lf 11476787339)) (node (lf 11289668611578869858322) (lf 1117010368419266646) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327672045637) (lf 123157516910646) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852679219) (lf 129755190755384) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 3383707) (lf 8707755013380910923826) (lf 12013707411)) (node (lf 103916399583387) (lf 819740897712504856) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961290) (lf 8855274920576303972398) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712114393) (lf 118753161674760) (lf 16712114393) (lf 16712114393))) (node (node (lf 12550627475) (lf 963877533110681628) (lf 8707836083671761879100) (lf 12550627475)) (node (lf 1026932878649893058) (lf 1080969471201902616) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1153045214564942040) (lf 981890277923520576) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1157561459784024256) (lf 9002677717688710758412) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1335435) (lf 3473723) (lf 107762072190996) (lf 1335435)) (node (lf 303139) (lf 927843788759089210) (lf 303139) (lf 303139)) (node (lf 1062962225558880396) (lf 927827290783072284) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722662989) (lf 860285394758287372) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 112709673787531) (lf 3277149) (lf 1062968266563715108) (lf 112709673787531)) (node (lf 8929061900174174208146) (lf 98965710372880) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804250415315) (lf 12885590080) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329415253) (lf 909835982755938374) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10182981046451145187346) (lf 864780748316999696) (lf 990895278289027128) (lf 10182981046451145187346)) (node (lf 1423205656265465884) (lf 13825064984) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 53332555817045) (lf 1008911881727639616) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366109) (lf 108856349229064) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280084) (lf 13087719478) (lf 8117513256112264724548) (lf 85837127663781805736280084)) (node (lf 118210990497927) (lf 981897974504865816) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876131) (lf 981894675970031688) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 972854491232010252) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 134150351650836) (lf 10000375941)) (node (lf 1400875) (lf 981894683016511560) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 12081020974) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 909832138022010900) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239499) (lf 3244397) (lf 14496235558) (lf 3154239499)) (node (lf 65424767508519) (lf 100065222246416) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603545) (lf 13690896460) (lf 48934106603545) (lf 48934106603545)) (node (lf 136355885383860) (lf 16375513151) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 5838675991) (lf 107214597963800) (lf 14093533240) (lf 5838675991)) (node (lf 1564859) (lf 100067638165528) (lf 1564859) (lf 1564859)) (node (lf 51132995575837) (lf 123157382692948) (lf 51132995575837) (lf 51132995575837)) (node (lf 909407) (lf 13288128520) (lf 909407) (lf 909407))) (node (node (lf 121508719730837) (lf 15033720928) (lf 9002956972751445442630) (lf 121508719730837)) (node (lf 119310502125765) (lf 1080987063388209176) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564517) (lf 981896877275037772) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 8707754992490189996044) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9739988966106397196292) (lf 3293515) (lf 103358120001572) (lf 9739988966106397196292)) (node (lf 11142328850567594819598) (lf 981897979403911246) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076883) (lf 12886376512) (lf 51133264076883) (lf 51133264076883)) (node (lf 1657395039200723052) (lf 11409285162) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971784716) (lf 3375481) (lf 7969840210036866383914) (lf 1224996691971784716)) (node (lf 1405158271937331224) (lf 7084369458605781860368) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 66526426767385) (lf 123159664394326) (lf 66526426767385) (lf 66526426767385)) (node (lf 9150697582724241866934) (lf 81366276538376) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 48930482233353) (lf 13087244312) (lf 7748515319844572790844) (lf 48930482233353)) (node (lf 1614019) (lf 100061195714584) (lf 1614019) (lf 1614019)) (node (lf 794719) (lf 9150503894947532996662) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 1098993765584617480) (lf 2105473) (lf 2105473))) (node (node (lf 778255) (lf 107214061338670) (lf 129756465823826) (lf 778255)) (node (lf 129207314784459) (lf 119857237147676) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781959) (lf 1117012562409111636) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 81367618846740) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155659) (lf 3195187) (lf 9932570644) (lf 155659)) (node (lf 4362346521) (lf 927848737836482614) (lf 4362346521) (lf 4362346521)) (node (lf 121509793849541) (lf 9150404801462079504412) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846266603) (lf 12818251784) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3178841) (lf 1098987168514752548) (lf 7453250302387237781643)) (node (lf 102816619602099) (lf 1080983770423492698) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762974726248130400632900) (lf 105565599039546) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 12819333180) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 3506559) (lf 118759201898546) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 927827290380009496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139091) (lf 927837189072076846) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 107756703236104) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 1008913529384468508) (lf 8707755023276515573828) (lf 14698373275)) (node (lf 1026932878448541828) (lf 109956800512024) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1153045214564909216) (lf 105561438453824) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3219847) (lf 882782497342275596) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 8707745989688981749780) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1008913531397734458) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 963856087936303132) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144652) (lf 9395757068) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 112710479126669) (lf 3375457) (lf 891806189405683750) (lf 112710479126669)) (node (lf 134702322573461) (lf 927820693310210064) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 136352327729216) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936103172250681444) (lf 13556768842) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 99516339626131) (lf 107212048072720) (lf 909834881834975288) (lf 99516339626131)) (node (lf 106115557138589) (lf 15033171992) (lf 106115557138589) (lf 106115557138589)) (node (lf 51133398294605) (lf 918844287226576968) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658419804) (lf 882808885621522440) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86322065875085) (lf 13087801408) (lf 8707836088069808390212) (lf 86322065875085)) (node (lf 8486430125394151096454) (lf 117653516222488) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892515) (lf 9150548940839411433544) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 103363488743436) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3227975) (lf 9002956945263654748180) (lf 1105927)) (node (lf 10994736874783047434250) (lf 1117002671837872200) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102157552558725185994768402) (lf 109962840309806) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7449731119) (lf 972882532805312532) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 3375473) (lf 1098993765584617510) (lf 9731956871)) (node (lf 65424633159703) (lf 112159850332176) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882121) (lf 136353133035596) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147447) (lf 1062964973599031378) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 109964249595928) (lf 16375513144) (lf 14429642899)) (node (lf 11806492703664705601592) (lf 113261777895448) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 105180088500219139439820828) (lf 131953475944560) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2105591) (lf 1098987168514752520) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615939732) (lf 16107724912) (lf 118760812511306) (lf 8117414157133615939732)) (node (lf 118760746303684) (lf 131949717749784) (lf 118760746303684) (lf 118760746303684)) (node (lf 1876165) (lf 1008919572671791182) (lf 1876165) (lf 1876165)) (node (lf 3490073) (lf 9002920912068589207564) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740205143287027277828) (lf 3440975) (lf 458788) (lf 9740205143287027277828)) (node (lf 1071961176664260750) (lf 1117005970372755534) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995625029) (lf 1474644) (lf 51132995625029) (lf 51132995625029)) (node (lf 202318730371182) (lf 882810542271004722) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 10805715085) (lf 3506553) (lf 111062083518506) (lf 10805715085)) (node (lf 1531963) (lf 8265006115321614434320) (lf 1531963) (lf 1531963)) (node (lf 123709622509769) (lf 123159932829786) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528305946681) (lf 909808493555515400) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84628054252200188107210772) (lf 13087506460) (lf 9002893916859104002108) (lf 84628054252200188107210772)) (node (lf 1613893) (lf 1080963973643681816) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 9150666024534118629430) (lf 1843423) (lf 1843423)) (node (lf 8658067521) (lf 1062970465587003400) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 1080959575597105187) (lf 134154915053656) (lf 1319055)) (node (lf 8634004080183119200394) (lf 10469998620) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2040039) (lf 1117024657037197396) (lf 2040039) (lf 2040039)) (node (lf 3260709) (lf 972858889278357524) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1062930883168108564) (lf 1204357)) (node (lf 6510092321) (lf 981891933365026870) (lf 6510092321) (lf 6510092321)) (node (lf 121509793849485) (lf 9150449837458353291292) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943787) (lf 1564680) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559941) (lf 3359067) (lf 14093533220) (lf 15944059559941)) (node (lf 133603213615283) (lf 1117015865977405536) (lf 133603213615283) (lf 133603213615283)) (node (lf 1761367) (lf 12482936890) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 13154902084) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 878287698908119056) (lf 9002956961756329164850) (lf 1220629)) (node (lf 1548349) (lf 85770228695064) (lf 1548349) (lf 1548349)) (node (lf 138003407855819) (lf 900819993112412214) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 882798990016725000) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537051025421) (lf 107212853706780) (lf 8707773037675025088580) (lf 33537051025421)) (node (lf 98530627489893313900199942) (lf 1117002666804314136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876647) (lf 1008911877969543232) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 7231889365801174908940) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 111060607123476) (lf 2483101701)) (node (lf 1315106069256880132) (lf 900825489529700416) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339945998) (lf 85770229153820) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1080994218402152652) (lf 1062926485121654796) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 918813498284261508) (lf 3490145) (lf 12616957990) (lf 918813498284261508)) (node (lf 1098981675319574676) (lf 1116971880478343184) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8191327264458147414166) (lf 13422461000) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936103172250566740) (lf 14497079384) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 98966516703378) (lf 89619862355984) (lf 990899676335603768) (lf 98966516703378)) (node (lf 105565801365660) (lf 98967723819032) (lf 105565801365660) (lf 105565801365660)) (node (lf 68725718605853) (lf 112162266316876) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 891820483057057800) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719730843) (lf 13691805772) (lf 9003074065242245660740) (lf 121508719730843)) (node (lf 48933166964805) (lf 136347495596056) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990851) (lf 963882476215369804) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 7453367388276404027404) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3375433) (lf 8707854076080038838292) (lf 4765048839)) (node (lf 129204361715851) (lf 981896882039767116) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605361377491) (lf 117659421818926) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194287) (lf 516132) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 3482023) (lf 97867943788586) (lf 11745222791)) (node (lf 104465887019158) (lf 119856431841296) (lf 104465887019158) (lf 104465887019158)) (node (lf 66526963769429) (lf 136353267253326) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 666609712007053320) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870385950048390) (lf 13086916632) (lf 1062968266563715128) (lf 963870385950048390)) (node (lf 12953559201) (lf 123157382692888) (lf 12953559201) (lf 12953559201)) (node (lf 123709890977949) (lf 864791189650931766) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 1062960569982205960) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 1335420) (lf 7969939306820854759498) (lf 270363)) (node (lf 99740291233317385855918146) (lf 100066027552796) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1892455) (lf 8855419053356566134862) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 129751768203276) (lf 3440925) (lf 3440925)))) (node (node (node (lf 5033271307) (lf 3162451) (lf 129749620293668) (lf 5033271307)) (node (lf 12953444497) (lf 119859854393428) (lf 12953444497) (lf 12953444497)) (node (lf 46734814781461) (lf 16107602032) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974511) (lf 990896933328093234) (lf 1974511) (lf 1974511))) (node (node (lf 1812111379) (lf 3375485) (lf 129753781469226) (lf 1812111379)) (node (lf 32439015923739) (lf 8265069165716397735952) (lf 32439015923739) (lf 32439015923739)) (node (lf 123159866687688) (lf 136354475212896) (lf 123159866687688) (lf 123159866687688)) (node (lf 13872496543863466033208) (lf 990873288056143880) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6107144219) (lf 837759151358033948) (lf 8707773033276978577468) (lf 6107144219)) (node (lf 55531042086981) (lf 102262903357464) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 1008908579434659898) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 666609714423037964) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564827) (lf 107214061666350) (lf 8117540285406610391122) (lf 1564827)) (node (lf 51132458688581) (lf 783712105391308828) (lf 51132458688581) (lf 51132458688581)) (node (lf 2040037) (lf 9150593984532266614870) (lf 2040037) (lf 2040037)) (node (lf 3211559) (lf 882786895388786708) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 7969840197942238478356) (lf 1204359)) (node (lf 12953329809) (lf 1116999922186387510) (lf 12953329809) (lf 12953329809)) (node (lf 130305886822541) (lf 918820091528314908) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 120959097602056) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797105876965343236) (lf 3539291) (lf 16375513124) (lf 9887797105876965343236)) (node (lf 133603213598867) (lf 131954482577520) (lf 133603213598867) (lf 133603213598867)) (node (lf 103366625961301253300994070) (lf 12483264570) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16309182643) (lf 972885278027612228) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944596496389) (lf 878297594512916496) (lf 891816085010481208) (lf 15944596496389)) (node (lf 68723839311901) (lf 12482723864) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956933029675162) (lf 100067638738998) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1130536563082215610) (lf 11945787400) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 51131384569877) (lf 13087653934) (lf 120959433146436) (lf 51131384569877)) (node (lf 118211393167559) (lf 963882476215304216) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892581) (lf 7896125307828606435400) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 8707664920497642422284) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 115458653700116) (lf 4630618117)) (node (lf 56628540137479) (lf 105564056027200) (lf 56628540137479) (lf 56628540137479)) (node (lf 1071978770998051014) (lf 981870488995971100) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1957999) (lf 860285395295158292) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3195235) (lf 1098986069003108390) (lf 1171471)) (node (lf 1499191) (lf 8264843985735028801552) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 131954818023496) (lf 1777753) (lf 1777753)) (node (lf 1117027414004498612) (lf 14764728412) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1237015) (lf 1335320) (lf 972886377069330488) (lf 1237015)) (node (lf 516155) (lf 1008901980485435416) (lf 516155) (lf 516155)) (node (lf 68725987057741) (lf 1080977172347093070) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056863) (lf 972885277557686280) (lf 1056863) (lf 1056863))) (node (node (lf 103914654638221) (lf 1597524) (lf 120959567364166) (lf 103914654638221)) (node (lf 1477229061188665412) (lf 1117010363385823256) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7852630117) (lf 112158508220492) (lf 7852630117) (lf 7852630117)) (node (lf 3178773) (lf 8117450174931155845132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13745036271623) (lf 3162443) (lf 311332) (lf 13745036271623)) (node (lf 1053944578863022218) (lf 112163273277516) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 981902380672499858) (lf 136351119769646) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040911023) (lf 105014769418282) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 3277173) (lf 909820588183715882) (lf 1187857)) (node (lf 35737953558553) (lf 9664692240) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426865689) (lf 15033172052) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577880247) (lf 909804095508938760) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 123158389325848) (lf 1099008059235991608) (lf 31337759285257)) (node (lf 565315) (lf 864791188308672536) (lf 565315) (lf 565315)) (node (lf 123160135155868) (lf 864791192335286326) (lf 123160135155868) (lf 123160135155868)) (node (lf 2023647) (lf 15838576648) (lf 2023647) (lf 2023647))) (node (node (lf 221207) (lf 878304193596047406) (lf 9003002010946742485066) (lf 221207)) (node (lf 99740291233317385788735498) (lf 112160655638556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958119) (lf 1117010363385823316) (lf 1958119) (lf 1958119)) (node (lf 3359007) (lf 8117540246923703418892) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597722763) (lf 3293523) (lf 909834881834975268) (lf 9597722763)) (node (lf 1974417) (lf 13087244372) (lf 1974417) (lf 1974417)) (node (lf 51133264076821) (lf 105565330604086) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105585) (lf 1564728) (lf 2105585) (lf 2105585))) (node (node (lf 5570256915) (lf 3473789) (lf 11945836594) (lf 5570256915)) (node (lf 94905178124558541550600218) (lf 79173159387152) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136354476007624) (lf 16644014200) (lf 136354476007624) (lf 136354476007624)) (node (lf 136905775554777) (lf 107756703219720) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537361555) (lf 900827138327379996) (lf 134153036005436) (lf 10537361555)) (node (lf 97926681079912863791333380) (lf 105558753935384) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12987084341976450695200) (lf 9150503900445091135552) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018081) (lf 81373255860236) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564815) (lf 119859855130714) (lf 9003074072938827055186) (lf 1564815)) (node (lf 51132458688525) (lf 900818891990171676) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974473) (lf 1008926171620704346) (lf 1974473) (lf 1974473)) (node (lf 3162411) (lf 765693304271880212) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3506479) (lf 9002812830075578630164) (lf 286725)) (node (lf 4362346525) (lf 878307492667850806) (lf 4362346525) (lf 4362346525)) (node (lf 59929625468941) (lf 1080962877085319196) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315742763) (lf 81370235961352) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 3408215) (lf 1062957271447273508) (lf 13624270987)) (node (lf 11289920815357227327522) (lf 117660831416406) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51132995510293) (lf 131953610063926) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896947) (lf 134153237332024) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161191059) (lf 3408255) (lf 111062620389426) (lf 14161191059)) (node (lf 138001394393259) (lf 837755296490422296) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357961242) (lf 837765196524503086) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018073) (lf 120952453365768) (lf 17249018073) (lf 17249018073))) (node (node (lf 14698111123) (lf 981874339434151964) (lf 9002983988851651575868) (lf 14698111123)) (node (lf 918844288368394372) (lf 1116998268757737496) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976714764448) (lf 1008911876090396736) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162371) (lf 76969572335628) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3506491) (lf 7748515297854340235284) (lf 1597579)) (node (lf 319523) (lf 927848738104918074) (lf 319523) (lf 319523)) (node (lf 1062970472097464460) (lf 7896134290838605381660) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930637) (lf 105012756152332) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112710479093899) (lf 3293533) (lf 1098997064119549988) (lf 112710479093899)) (node (lf 8929061901273685835922) (lf 819734300642705424) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748119) (lf 119859653066816) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727597867109) (lf 13288333382) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182981044251920580612) (lf 900827137522073616) (lf 1062952873400696888) (lf 10182981044251920580612)) (node (lf 106115557187765) (lf 688152) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332555817037) (lf 1080969475765698624) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366077) (lf 458760) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280076) (lf 12483584058) (lf 8707809066472044118084) (lf 85837127663781805736280076)) (node (lf 118211393151111) (lf 1008919572671741976) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925351) (lf 1117002666804412488) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 1062926485121597452) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 7969939277134040809492) (lf 13221601413)) (node (lf 32438747488267) (lf 1008916280780783688) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728595) (lf 100067235512366) (lf 1728595) (lf 1728595)) (node (lf 7449960527) (lf 12819005460) (lf 7449960527) (lf 7449960527))) (node (node (lf 3154239495) (lf 3260781) (lf 14764703782) (lf 3154239495)) (node (lf 30239992635415) (lf 102264245534736) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 117661435084876) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 16376127604) (lf 2023543) (lf 2023543))) (node (node (lf 5838659591) (lf 107214866432024) (lf 14496235576) (lf 5838659591)) (node (lf 1564855) (lf 105565196386328) (lf 1564855) (lf 1564855)) (node (lf 68725718556701) (lf 131953475846228) (lf 68725718556701) (lf 68725718556701)) (node (lf 909375) (lf 945864778902454280) (lf 909375) (lf 909375))) (node (node (lf 121508719730829) (lf 15033172035) (lf 8707854103567829532742) (lf 121508719730829)) (node (lf 13490512069) (lf 1117015860944044056) (lf 13490512069) (lf 13490512069)) (node (lf 6778560549) (lf 9150593979034708475980) (lf 6778560549) (lf 6778560549)) (node (lf 3375385) (lf 111060070252556) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740205138888510980100) (lf 3342667) (lf 107756703383588) (lf 9740205138888510980100)) (node (lf 11745452175) (lf 981897981551394894) (lf 11745452175) (lf 11745452175)) (node (lf 48933972369477) (lf 13423247432) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657395039200723052) (lf 945860936517435434) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971784712) (lf 3408249) (lf 7305793452179133595690) (lf 1224996691971784712)) (node (lf 1405189058732695606) (lf 9150404794865009737744) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 103972048137830297584173128) (lf 131955757547606) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2039929) (lf 81367618715656) (lf 2039929) (lf 2039929))) (node (node (lf 48932092846089) (lf 10469269532) (lf 7969876248729490063420) (lf 48932092846089)) (node (lf 1630403) (lf 963870381587218456) (lf 1630403) (lf 1630403)) (node (lf 778331) (lf 9150512902146787754038) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 990910671452045320) (lf 8658067577) (lf 8658067577))) (node (node (lf 86441664369572614215221262) (lf 963877534318641198) (lf 134154512400466) (lf 86441664369572614215221262)) (node (lf 120410416439435) (lf 123155772080156) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712081639) (lf 1080987063388209236) (lf 16712081639) (lf 16712081639)) (node (lf 3178789) (lf 882786895388770324) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227955) (lf 945837291111645204) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 100066497560630) (lf 6509830169) (lf 6509830169)) (node (lf 130305886871749) (lf 8264979100320919928860) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 107764957872136) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3211609) (lf 13556596772) (lf 1155085)) (node (lf 100617462112403) (lf 1117012567442522202) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762089264516544363790356) (lf 109963645616186) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846332147) (lf 12617244732) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 3539327) (lf 120958225186866) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 1008892084880637976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439131) (lf 963865986091106350) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 311304) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 1080971123422527516) (lf 111063828348996) (lf 8043618171440365453450)) (node (lf 1630279) (lf 963880277192015896) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 8265105220901695832128) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 891789696731234316) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3375425) (lf 9002893894868871446548) (lf 1089541)) (node (lf 1466531) (lf 1080971125435793466) (lf 1466531) (lf 1466531)) (node (lf 61028197556295) (lf 1008892084881096732) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788191944845590604) (lf 12818939916) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 112710479093893) (lf 3408225) (lf 103358120001574) (lf 112710479093893)) (node (lf 134702859460757) (lf 79170474541072) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 12885917760) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936103172250681428) (lf 990902981514461258) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 99516339626117) (lf 963877532305375248) (lf 13153894456) (lf 99516339626117)) (node (lf 864795044787683484) (lf 16107044888) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 68725718605909) (lf 109963243061320) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419772) (lf 891816085010481160) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386186389) (lf 13423108168) (lf 9002983993249698086980) (lf 103914386186389)) (node (lf 8486466154191170060422) (lf 119852807913496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 8265123239698251857992) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 7969840193544191967244) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 8117540251321749930004) (lf 2617319431)) (node (lf 10994736881380117200906) (lf 927853686511222860) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438002440724053245970) (lf 112161863598126) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194347) (lf 990896931314827284) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892722831) (lf 3408241) (lf 1098999263142838310) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 113259361976336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106505241) (lf 13691224140) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986798647) (lf 1098993770618060882) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159239) (lf 112161125400600) (lf 972892974139195448) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 12080283672) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 105181121531399715726917660) (lf 7379562420672666271798) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2105583) (lf 13556596744) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939724) (lf 16644333688) (lf 120959835799626) (lf 8117414157133615939724)) (node (lf 1663051) (lf 136347764326424) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 1117005965339295822) (lf 16443613413) (lf 16443613413)) (node (lf 3522841) (lf 115458116829196) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1138699) (lf 3457359) (lf 115454224302116) (lf 1138699)) (node (lf 1581231) (lf 113260637421646) (lf 1581231) (lf 1581231)) (node (lf 64327672045651) (lf 14362771542) (lf 64327672045651) (lf 64327672045651)) (node (lf 202318730371180) (lf 891810589130145842) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 87970662170764) (lf 3539321) (lf 8117477213021594533930) (lf 87970662170764)) (node (lf 33539064487979) (lf 9150449830861283524624) (lf 33539064487979) (lf 33539064487979)) (node (lf 136904298930391) (lf 131956025983066) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872528070710259515480) (lf 9932275720) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 84628054252200188107210760) (lf 878297595318222876) (lf 108864268189756) (lf 84628054252200188107210760)) (node (lf 46734412161093) (lf 1116992771199516696) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827035) (lf 8265006138411358617658) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 1098999263142838280) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 1080959575597277230) (lf 129757136912476) (lf 1564833)) (node (lf 8634058123378647646346) (lf 810743600907665436) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1892553) (lf 131949717749844) (lf 1892553) (lf 1892553)) (node (lf 3309861) (lf 990873288056274964) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1098959680723943444) (lf 1335429)) (node (lf 10805813393) (lf 1008913531129298998) (lf 10805813393) (lf 10805813393)) (node (lf 130305886871693) (lf 7600959364060951412764) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250187) (lf 778248) (lf 16846250187) (lf 16846250187))) (node (node (lf 42333143965709) (lf 3391835) (lf 14496235556) (lf 42333143965709)) (node (lf 102816619585683) (lf 123156242071648) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106587207) (lf 123157785346106) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880243) (lf 13154115652) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944596496403) (lf 10939924496) (lf 8117540267814424346674) (lf 15944596496403)) (node (lf 35738222026781) (lf 11677319192) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003407855771) (lf 1008906384169500726) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 11408850952) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143888187405) (lf 11677319203) (lf 9002920942854914785348) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 109959484866584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942183) (lf 9150666030031676768320) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 93467883945996) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 7969903248337021779988) (lf 4630585349)) (node (lf 1315106069256880132) (lf 918841539252813888) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339913230) (lf 8043744272225569259548) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 131957302051020) (lf 1062954524816015372) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 918820095555379338) (lf 3514795) (lf 13153894438) (lf 918820095555379338)) (node (lf 134152566751380) (lf 79173158895632) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061571222) (lf 117661166649416) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641320629) (lf 14496292952) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 98966046916740) (lf 107212048400400) (lf 1062957271447273528) (lf 98966046916740)) (node (lf 103916332548252) (lf 819750793317302296) (lf 103916332548252) (lf 103916332548252)) (node (lf 53332555767885) (lf 112162266644556) (lf 53332555767885) (lf 53332555767885)) (node (lf 1056891) (lf 909834881834975240) (lf 1056891) (lf 1056891))) (node (node (lf 88521223348365) (lf 13825761358) (lf 8707773038774536716358) (lf 88521223348365)) (node (lf 40136939708425) (lf 8322187288) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 981896874993287244) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 107761535320076) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 9003001981259928535060) (lf 13355835527)) (node (lf 837765199679471754) (lf 1008918479804039244) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410953375891) (lf 119858445107246) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040943823) (lf 1564708) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 3506545) (lf 846770192461004842) (lf 13892706439)) (node (lf 135252682399922) (lf 123154966773776) (lf 135252682399922) (lf 135252682399922)) (node (lf 53332287332377) (lf 13825441870) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130775) (lf 76968229961736) (lf 16712130775) (lf 16712130775))) (node (node (lf 13745439023113) (lf 117658683621400) (lf 1098997064119550008) (lf 13745439023113)) (node (lf 17248559293) (lf 131953475846168) (lf 17248559293) (lf 17248559293)) (node (lf 121510733389981) (lf 8043645207327418089526) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056431) (lf 14093533192) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 1597564) (lf 9002956974950468698186) (lf 270359)) (node (lf 99739700883462732043010058) (lf 102265050841116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927719) (lf 8855446074954330406990) (lf 7449927719) (lf 7449927719)) (node (lf 3473693) (lf 134149814779916) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2885804043) (lf 3195219) (lf 134148203675684) (lf 2885804043)) (node (lf 16174817455) (lf 123158389325908) (lf 16174817455) (lf 16174817455)) (node (lf 64327135158293) (lf 16644472952) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248952557) (lf 1062954527366152242) (lf 17248952557) (lf 17248952557))) (node (node (lf 3422724115) (lf 3391869) (lf 134151828045866) (lf 3422724115)) (node (lf 67623924949035) (lf 981863889644453904) (lf 67623924949035) (lf 67623924949035)) (node (lf 136354476007638) (lf 15033401440) (lf 136354476007638) (lf 136354476007638)) (node (lf 13872528070710259286072) (lf 1098959680723648520) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 3959644179) (lf 878304192388087836) (lf 118759872987196) (lf 3959644179)) (node (lf 46734412128261) (lf 900825483422728216) (lf 46734412128261) (lf 46734412128261)) (node (lf 12987084341976450695256) (lf 1080966173472718906) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8657969217) (lf 7231790286609372577804) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826971) (lf 107214598996022) (lf 8707836095766389784658) (lf 1826971)) (node (lf 59928551710789) (lf 819754098697355292) (lf 59928551710789) (lf 59928551710789)) (node (lf 1876169) (lf 1008923972597448790) (lf 1876169) (lf 1876169)) (node (lf 3260711) (lf 9932423188) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 8117414150532183326740) (lf 1335431)) (node (lf 15100813457) (lf 864793393975787578) (lf 15100813457) (lf 15100813457)) (node (lf 130306960629901) (lf 7896125283639350624284) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 120952655151112) (lf 1941613) (lf 1941613))) (node (node (lf 9887797112474035109892) (lf 3178845) (lf 972892974139195428) (lf 9887797112474035109892)) (node (lf 6863008549520194945170) (lf 136352529088632) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151126) (lf 109964048269376) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 990899682979577924) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190542357) (lf 107214464483344) (lf 12616958008) (lf 46731190542357)) (node (lf 1423172670715281436) (lf 12885426200) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 9224371956933029609626) (lf 102266661994554) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 1062947375842476040) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569869) (lf 1474723) (lf 129755526299716) (lf 51131384569869)) (node (lf 127007486189767) (lf 1008918473160097816) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925349) (lf 8265060189303468556360) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 882782497342423052) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 118757188632596) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 927851487487967304) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 999912930287337614) (lf 8855446047466539712540) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211051) (lf 105013293023252) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140973575) (lf 3309923) (lf 13288128550) (lf 1140973575)) (node (lf 31339772796967) (lf 702640715028725776) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348821) (lf 136352864600136) (lf 53332287348821) (lf 53332287348821)) (node (lf 136355885498548) (lf 15838576703) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 1677910035) (lf 548888) (lf 1098987168514752568) (lf 1677910035)) (node (lf 516151) (lf 1080959575597105176) (lf 516151) (lf 516151)) (node (lf 53332555702301) (lf 113261778272334) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007735) (lf 990899676335603720) (lf 1007735) (lf 1007735))) (node (node (lf 121508719763613) (lf 14362894422) (lf 129755660517446) (lf 121508719763613)) (node (lf 12101460469257547055112) (lf 117656066375704) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315693637) (lf 8265105227498765598796) (lf 7315693637) (lf 7315693637)) (node (lf 3227925) (lf 8707745985290935238668) (lf 3227925) (lf 3227925)))) (node (node (node (lf 40133315338247) (lf 3195211) (lf 93462246801444) (lf 40133315338247)) (node (lf 8633913991695749628042) (lf 113260637093966) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 11677958190) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16040714415) (lf 882810541734133802) (lf 16040714415) (lf 16040714415))) (node (node (lf 9346855575561) (lf 3309941) (lf 11408965674) (lf 9346855575561)) (node (lf 66524816023607) (lf 819754097892048912) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769417) (lf 16107044948) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 9395339272) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945329673) (lf 131954482479128) (lf 7305793462074738245692) (lf 48929945329673)) (node (lf 581699) (lf 900819985864507416) (lf 581699) (lf 581699)) (node (lf 1008927827197264028) (lf 7896107283534492270646) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2023615) (lf 16375513096) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 900827139535339566) (lf 9003074068540780544074) (lf 221199)) (node (lf 120410416455883) (lf 113260167282716) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023655) (lf 117656066375764) (lf 2023655) (lf 2023655)) (node (lf 3440927) (lf 9002983962463372509196) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10403029131) (lf 3342675) (lf 13153894436) (lf 10403029131)) (node (lf 131954281660560) (lf 981902379597906006) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327403610181) (lf 109963377180726) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 778296) (lf 1990771) (lf 1990771))) (node (node (lf 5570453523) (lf 3506557) (lf 107764085456946) (lf 5570453523)) (node (lf 103916399648939) (lf 963849493416689680) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 819754099905314862) (lf 1794139) (lf 1794139)) (node (lf 16712130777) (lf 108856349065224) (lf 16712130777) (lf 16712130777))) (node (node (lf 10537361547) (lf 918841536836894748) (lf 7969939299124273365052) (lf 10537361547)) (node (lf 97926681115941660810297348) (lf 963875879145439256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12987084341976450662432) (lf 927847081992372288) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249018049) (lf 7748299120674179547148) (lf 17249018049) (lf 17249018049))) (node (node (lf 8191210140627507527822) (lf 123158390014048) (lf 9003002018643323879512) (lf 8191210140627507527822)) (node (lf 59928551710733) (lf 927840489754443804) (lf 59928551710733) (lf 59928551710733)) (node (lf 2040009) (lf 9150666047623862812768) (lf 2040009) (lf 2040009)) (node (lf 3195179) (lf 93468420816916) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p34715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fe6823848b2345117e1b5845e9feb3fd47fc848b21713fd623b84731fe94cc60b981a4a65f11dc8d241d78ee215a49948449112a225c48288f9115a221c97d81d7093d4cb63b884d50a764c8c995c209117206943edc83b0fb54c7610a931ca65305ec38884490a0d15fe2b2857ea64f137426a84c317711946328864f0b714c9645888e991d623a2991c565041214ec2bd4fcd87ee10147e65321a05e46bc23591a8a633415c8d9847523f543361ae8041024e4bfc1bf445f8d3a117a85ed31917d53fee7fd90cd08ea42f298fd021230211d48b6445f8222117a98ec5650ef215ec94b8350a6370da430d85b8a63332b418b8c9aa62f01149295265808e4992187c345061d0e36206838ca62b041c23053138ae215b427b428984560a2291cc46b08ea3cf27f0c36b020e117a7e5c36b08bd1e8e45587a2900b48e44024fc981820992343c5d90d0e0b242cd82430f322302188c34506213ed60c081ce9f4b186c045825c9eeb197432c85b886f70d741bd4db1845201cc127458d8f0216326d5c4e51b5534a626884cb099e36c268dcd1b02ce057c7ba4d1b9f4a05747c04b5996b2346c7de83f71fc1346e5ac8d1b07ea3efa68dc3fb16b33f2c7e484011f692d165a28b591a260b8c68d4b5985ba0b846944b4596b22d1416f8b46a6231da4398486586c21824432930aa61f0ff41fc91b0a61b00f4984530b845201ec12753098b7e0e02422c8ab10894c1e07c803f08ee4984982d25b024d1f0e45587c2a60719f433a8762a603173c35e52ff908e1f1641687c4a5fb169c2d4871ca5f713542bd44418ada033c22052f986861e0c1108358a5ef1e0c2c552f58eea1914979c8b325e32354469866ca5df19141a080c104c54bb647b88f9119d4bae3b6834ea5d315943ba857ca5cf16f4393862ea5cb1704303822900e608e412692e38ffa1f9a96cc78325b14b860b3815f20154b7e136808701b20fb296ec07b0499202e478880aa5b733243138cf6a5b315b4110858ca5af033c07752d5a5aa467c2e191f2a5ab16f42df91a0a5a7044423142cf867e0b3a968c79d107d4b3e01b80311f6d4a5619d9294a59b00dc1be52cb86ce015c06c83b0a1ab08a411590d4a59312fc2658bb6a58f466c20091e8853700b4910829b05b14b168cd84051fa14b0e04183eaa583060c0bf83eaa57f115c6e552bd8ae218ec016817d03fd4aee4828804a57307bc0fe80eea56f15942be81a3115e1f4e47c87d2a56b1dd42b28643086e4ace33692b1a47221aa05dc6130cc102de05b801301754abe04183eca54f4ab48cf92a7231d4ab695683f907ee3f52956d1d1080a3f1a1f4c61707da0fa401287130b714aae79c8f5d07ee3d3a954c1df01c94a9e1ff83f71f6d490e2b980d924854a9604183eea5473ce47ae84051dbd4a86950919f08063f52950c401080e3eda94fcfd323de10148ce529d8b924a6e3078634a533159410a92950afa4a5e41b88b5916e22d294ac21506a54a4e388817b05f54a461a287190c9e1d8a947c56f068a1c6c3b141d38d3a044415141d183a207a40e9528d891603dc094528b8bb601541cc5289846a019c943c7e90f3b23cc3ce4131820a04c2942c19109fe1582098c045038204c211bc2250fce08da941c8c50fd54a0639284070c5d49fe3c4883ca4fb1c9424486b28473089401d8238a4f7181431652798c0e18b293bc0b1035a06dc0ff527586fa18bc42088c591c62312939c7270d6549c60c881328f2b21143ca926f8fde08d23c8c79111ba1aca936c6e302a60b6242ec85d11e220f2935c85d11e21f9a1c5c02700260e2a934c1c30265499e2e1804109160e02932c41b0719498e23b80f9025149862e28238a4bf1b8c0a984b6a4bb08240f3857b0fba2414456525b8fda1f0646587c0a4b31bec38087628143066c20380a0a4af05bc92ac6f705a31f3445b88ec82770cfc0a186cd05a21bdc40a890511c904d609d80150269494e04080b0a4a315b42c6524f8dfe1c1c3b1524b86d2492a926d2450261492e30d808b07d949261b283cb071548fe38c830c800f001c002923ea48f04c4011924501da02c2922c103020207fa921c65f088149062b9865f08890e1e1b28386a43708bc156921aa47f1a1414447fb8ae611023ccc7990ff548f63fc88519156214291dc7490cda240c91cc905119948de478885c90930d941c647898f122122916c36524591ff647887fc90f71e3442f484b8f2221ea408c79110211e363c6884aa46b0d941c5486587b2219440152338c5e48c642e88f1118548be3b4866c8feb23cc3fa522d8ba60e32915c03500623e2a914c105027121963ca88648fff1fd447987fe8fe723c43f9480f901e20064718800a44f041c09c522581d2488e45987b791aa1eda31dc14d02a200b231bc63b0b3e18da910c14f029600b2362c0c101cd0d4619d83508d7f1b142d086bea43f135c26a84bf177948762008f5aa437041434982a2a43307ac0f881ce9b8f2e846e384cb1b81485e0bf818307dd450e90b9143080a44b290bc3ff07f244da8b0c40522c148560f681f3039d484e242846d22a508d61128234a42329542248a52a41f1d4c3a58181061d481e0239206a41b011409c520b88ce11e48244f71a412482c01880351ee1482e9048ee500763b52904c033007200fc76b520788220e32902c215069d) (ReplayFast.packedGroup 6 0x1ccc398929900e6181c34280f7012e18b446187fd101622ec12682890d9e192c45e53ad81824ea29d5c04501654ea61a8937901c90a7638a8185053a0c4a9d3c733274b1f6c48053a382f614229d0c25b06254e7e9a6857ca73b4aa40d3539b8eda0d429ccc21b0ab2162a9cbc1830a3d4e563218434a72711dc8cc539183e603ba9c7c1750a6a4e363868508a71717049579389a50618ba9c3c21f0b154e161ef9242a7074aec1255381831a1c6c28f537f873a10fa3e7c11f034919be0b587cf113919a6337873b0cd14df6103937b8eee0d429bcc7b9106d4dde3bc8350a6eb1de41a892970af94dce00d825ca6e31edc073536f810602e29b6c643072210da9b5c83911b14da69b0857ea6cf1f3441b536582ea1c349b1c4490a0d4d8645a88d6a6bf4bdc073535d90d61ec29adc64d04c94d660739357a5ee19b29aac84b10854d4e3868506a6a30fe483f534f8af64d36399934b91ba22ba9a4d341268f488c0735329908a1f8a990c42b084a0f7c2ae530f917a22b2986c79711594c263c987e2a44b48949a0530783ce230297dc0e50cd64bde3dd88d8a5d70f1c25c52df873a12e296ec0c301cd4b363b585410af520a641488b8a56f091417e52a182221a74152529f8022007409c52998e6216f43995247808a491a93bc04524ed0a6e1a3829aa4bb159492e527586ba49d20ebc6cb03ad1a1e1138686a51b082495b528986d24b7a940c035251149f67fc9320a4e71dc497d40a18072028209dc2e1027549862de927ca40b17149394fc98b7a4a02487c33b25312436950929e9217159c994490987fe4c3a482c4052619219603d8864871b0da41c648f986823f2247bc56d25ed23ce19d92ea91e3089498348eb86ba4c22471c35d2599235630492dc916f00fc93048ab8b8a08d21f4c36907d10d4e020928c850b08ac1424231844a08c2131c33b06a5092e1a08262845308a4125424f8452093a126c22904990f761b083dc91370844362457d8aca15f21c9c35f07250e661af83988487089c1214241844e090211fc227047d09961a0826487b30d841ec4233844a08ca145c22b05150a1e115828690770cec902434f86760d3a1a6c33b06990df61ae837c86f30d741bc438186ba0e02227c363089d0e561af8394872f0d7c1cb439b86be0e6a225c3630895114e1b18452889b0d8c22645098ace142221ac56b086914162b385048fbf20ec3ef4839907620e2414c83b1051206641d8818901320ec40447cf90761f3a3ddc83b0f75079e45b81e68fb322dc3ec4871916e21c242cc8b711351ee645b87b8905b22dc42c47cd916e1f32007c82d001d1fc641687f08f5f20b43d747a5905a1e923c9c8ab0f25229e45588a6912722ac44947ad91561eb243ec8ab10f9234e46a88d290df2354437488391d6220a444c8eb1111215e475885691bb23e447b489791f2225a440c8f9110121a647c8868917b241445e4797920a1e5a44ac90511292216482888490d724144354823920a208a40ac9051029232e46588dc914b232c452489191962242415c8cb1055207e465881e9147238c451486191c621823d4c8e30f51223e479888e903b23cc40e48bb91e222ea3c3c8f10f0d21d647888748e93242c3a44907921e1d22481c9070e9123064868748917f24243a448bd92061d222cdc8bd0b3522ee45d859a8fcb23042cd47e3917e166a0f3c7e303cd1f863f081e68fbf1f940f347dd8fbe079a3cbc7dd03cd003e3cb800e8f271e4c007478f8f1e003a3c5c78b001d1e1e3c3800ea68b10ac1f753438092212217dc33d05f50bf619e82fc8a0f159c283449f8ad2127a24ec569093912862b484a0886715ac21944378ad610da1ebc36107ad0f6e1b083da87ab0d841ea445186c611422bdc5650af515de2b285768af315942bc520b8902482a99ac22d266942e610a90b88b1b15b42c6526586ca499298dc22d26354c561b59314a683084c97452958ef24a52985c60926154b061b492c0a5870da496152d38d3a4b4a952c3692549499e1ae9266a55f170411c5293867a4a4a945c369255d48fe1af928aa40f17349244573868a48fa136c34904d911162b9844484af08b412b425b845a096a12cc22d04b115be1b4920687130d941c445198ade14621c2c36507090fc61b483f087d70da41f5443f8ae610fa21ec5730879110e2b9844285af0d1c16b42db868e0b6a22dc36b08b50c4e1a28312861b0d14186430b868a0c2a12ec22d04b90a7e117829e854708bc151446386d6118a22ec36b08b90ebe1b383ae897715c425d44b98ae212e225bc571096d0b561a382d485b30d1c16c42a7845e0a9a150c22f05410a9611782a484bf08b412f43b186ce0ec21d6c36707590ea61b383a887570d9c1d543ed86d20fb21f7c36907dd11861b58460896715c425944b58ae212d21acc34306b116262b685888a4315bc290451d8ade147228dc56f0a35147e2b7851ea42f0da490b45878ada161a2c2c56d0b09162e2b6858a9f4b08b47d2525f8ae2497a0e9c22f03a549b61a3926ca67f0124916533d8b961af299dc1c502694ce60b6933791621f2647587c89ff701041bf488b916e222a40bc8eb102d3fd67fa8ffaa66b099c042825a91bf1f0c46f533381aa0344016437f86ba0dfa85cc5650ef215ea7fccff908d2120c23f90269ff33fe423b84732051)) (q (ReplayFast.packedGroup 6 0x1a4c7675547a5a20dfaaa2c2e105c631f2aa1c8170fb9550615d953b056554fe07f8786aa7b173c35d85af0c6154d62ce9534aa770d141a39539820a0a9aa9bc2d102d954d62d38630aa6716bc31c55318b9e1aeaa97c50b08b554b61db9498aa5701440345529807e0574a4b55278022007409b552580a2057403454d5868a0d1c75194d51cd9548e040825eaa4301cc04e551f868a0d24a8ec61b0116097aa57c88b118151aea5792609b8f371c6df946b1739546e30483d8a88b2e846becd7d1ac9371e24a8dc7099213445cf4815902a511275dcebb0336391a6bec2dd05c235f2a8cd28700d1545e2b580c903cd2a9e55382df1551545643e87eeaa271e4c3f755118f2a0e02a87c7f10469543631688c90fe208caa85d3f5034954260b38068aa0f17349a1550580ea540e3f787ad013d540628592a4a9ff01ec30483daa9fb01d404f4d71862e0c746b854fb838e0d141a18334a9f3174c93254f786363232680c7ed11961ab259ccd0105c22ce2a7ac41d109153ce1e58384a9e31a4435d54ef879653b62e68384a9d70d141a394e982221a7415354e7808e2122903c049240d53961708b88a9c7231431554e18462537ea66809ca9bb10741c4480f80060014127880f0515536e28585609b2f365c1708d5aa9b3233433654c9868a0d24a644c89995a0b7464454d7824e237c35854d58d260a8268fc3171a3d534e039809ea9a30bbca67c6071b6153363d487eaa997070c9064c098d221b0a5fccbfb17f20c6460454c98102095aa63c5d108320e121ccc0510731531601f812724b7496c11a54c386920d0c13f54c189463f82a5fc4a3079252f62f083aea9771bb463b54b98d1603fc22754b7820e04daa5acb530a522d6a68acd1516920b7469054b3846a52c635894af91961fb2a56c6850d6152ae3489314a9531914335547d89a251f2a53c33d0e1e22f29d4c77704224ea2a52c45909751a5e34d8696a9471c3c39954a1807e08c2a4fc781270d5276322866ca7c303249f054338426030ca19857ea93702b410b81cea93300d42e2949780d252569438234a927063438d851ca6971dac9a554918efa1c220b8c20f00c605c2a47c0cb019a00b2a46c77d29094de69bc8262a91705cca44c70f05f5521e11088f6a90b086c2c45483843e4942a40c77928fd4fce10993f2a8ff084c2bf547d828a1b2c24f53a78a924e9aa3dc2810d420ae2a3cc5c706fd4e9e18d93a69033206445c5477a44200b414782d8a5b7190c3354ddb91a61f5a6d5d2db19e534a626884dd1bb52e4e6948bc7172613345dc4d299a5236ac6fa546f99ea32ec2728b2ca8c351845da84d3172951b6a36946ea8eb06740cf8f80a8e751cc678852b17d951ce294854117c951b6270946ca8e3054c25d546fa8de36b42718b8ea8df13242658b94a8db137c2638bbca3b71b2c379519396b224248c9840523b551ae2718dc6a8d3043c08581fea8cf189c67e54659666189c597546389c2135c6d3546189be13545c64c358a7a14fc29b8c349ac7050c0a28d62a8bf1c342979310a8bb0d140c081fea8b715542c5545983020c42a2bc18307ca147aa2ac06327dd514e29c84d72639514616e8bc6a81b096c32b940ca89f197c06c8442a8570524a15544d809204daa25c0812893184412d5377842a4dda9d1c7112745511e34986c0a88b20bc1315443840a1da404b93d4a7d322f49f4539d840a1ee43ec939ca883488c072543fa7d603920acc2130aca039c3d887b70f2e22cc0ac857ea61b15942658145261a15faa1ec04f048550ee031816ea873186412e54378e1a1ccaa0fd41f034950d60a582d4a86710d4437c86f116550c6082829ea85f054c25c534b8af64d2c398539f8ed64e7aa16c36b06d2146aa15c6d1059d4d5e3219356a84f0f7ca1354298fbe21ca9aed35d01cd509e3a5874f0a3e07cc3fd54258e1e1c346b9542391ea4c42a10d3a5034d507e3ec8826a74f05cc38793a7034d507602280b0a83705d4283541983e6147aa0bc7af108d200e3c98802a82b485407753cf84364f3aa09d187203a122c8b35411a69615eaa07c7c91066098aa06c61b0ff5502e2f283aea813060c2aa81cea80f0634187540584fa18daa01c8891161500620b8636a7ff07a41ac53fd823e068a9fdc897115d4fe610d8559279d4fde1a881a727eb1f6441b53f3818603929dad3b506fd4f5631393d4a7e32214456857ea57b02a495e478f828204fc14488110f1d4f460b993d082ff05f40bf802ca7a30c6c9e853ef828605ba42dc183039d1eee3dd885aa7db1a447f053eb8f6e1f829f4c8cd0cd505c62bf933702e14f9e31787af11914f9636d8762a7c70f449f0c64d08691a5e34b8762a7bf193412553dd84323ed29edc837116a15fa9ecc03d013d4f5e38c8310846f1e1c11b53d58182191497d539b863a4e6a367c31b0d9d4f4e2a0876b0af94f4638782fca79f1e042c553cd86de463a9e5c5d324694f263b693c786a21ccc9e2c8dd10614f0e03180e6a78308549ba5369a6d219aa9dfc21300c613842bf933702dd4d363ba934d26814ef61e78434a777011c1c353b98f921ed29dbc1df27514ed63f88846a767488c2bf45098e220f4428453b1a4420b6a9d7c0c9086d230e38d85208d9f1c3c0b9833d0a821dac1048565115a22bc41187d311ba0bf417d81a5034e) (q (ReplayFast.packedGroup 6 0xfc07b8b651d36388c7138ea31c1e1f9c11a85c11d421c1433c8d4f066a02b4a9e4e0f9cb61fcc40582890b2e090c0278e0e9c4f171434282350512389640587e69c4708ec7368e5b057e39e25b2ce2b047639b45b28e43068a0d0c23e8e3f1d3d2d967218e5b068e39e415f8b649c0b344472b823b1cb6010c2e38e3d1c4a388c07b8e051c4d2d960b08b649c974e6c3cb882e9c0b0afc11a87e70fe6202c14485970486013c7024e3d9c7a399c243848508da11e47298e4b1cea3932733ce3d1cce11d4240848b29f63b4c7658ed11ceb172c71bc6911c6d399ea7d8e4e9ca3081c9fb4e3f838e0cd271ed4c91cc639c472383151c7e38f472d8e75057e3a1a71fc5c70086396c11a868501ee1f9c3f787ed10161f0c42288cb05120a2c1a9812706fe0e0435986b1057e0b2417a820309ca15243b381a70dee23a43ea4e3d9ca2399c71e8e5b1cea0afc71f4e678b8e010c72d83450686399c07b8e75057e0cd40c881c702523a0c3e083f510860e0273ac3471905399e2e38043068a0d0c19a81c71cea0fd4a884e519d5654cc7338e511cee03dc2e38043068a0d0c19a819124b7496c09455338b8e010ca998e3d2a921f9c3f78875108a0e041f984011c9e071c2b084ff0a16392ca8bc0ff2a2d55262e3953b808608d2a99c5c7008608d43f387ef10ea21141c083f3080254cc72d83471cea3a0c15f8c82aa67071c2b084ff0a163ac407c8e712a2f1a2c2284d119a223a32a80d517118138ee2e786c29a2308ec0f781f51c7638940e482b11a21397e1fb86050c5d344672d8d11057e389a71dce57047638ec158823b1cda0d14a6495011cbd548e15f82e8aa3f057c0344e3b856238ea742c00d0515399e2e784171cbb183c31c4e3b98da39c472d83472a4638ec23a848b1cba0afc6304e5d9cce171c021834506863974742860507ee08d43f588c50c5e318c734c31918c9399eab38e691cce173c6044e5d9cba547c73d4e3ba99238eaa91c3452a030bbc63154d5907223ba463c8cb118d528620a9500a4d31dcc37988ef1072098a766c77304c53a6618e8c9c9c83142c72084609d2310044754e89808a38e608381329c67167c689c5af0d7534461a2834706863444689831717ed38863cc88469c33165c144423b8476395a2ddc7f3048108eea758281047616ec2e385c51d32535475182ad0d2639e4721803f1d2252843f787c31c3211ac71b8e9a9c33049c0ae8e0e847753ac11d8e950086388470c8e331c4603e423a8e27046a1fbc3e1812702ba381270cce191c713a0600a802301693866a758e1908ea3ac270cc04329d63b3411a87ef0f8621149338e890322498c0958e8102ba3862767c01b01693b360218e91046a1fbc3e1884502520e040c88e8987e602da720c015004602ca71cd4eb1c96010c71c8e41046a1fb44658e891ca611cc34192051a9e3942744c345068e1a4c1538d4f1ca2008c00a83490686532413f80b51c76198c1f986072a1938e6a758345068e38e434982ab054138e672580431ca611cc11a87ef108a0e041f98d4f1ca202dc20081c71c9d388611d8e471cb639f406e8e95008653ac11a87ef0fda1f0c3d188cb1ab638e47448e2108ea3862710ce5b0086037411a87ef0f46356c42287c31c420e02748c0f12a9138861f9804329d60d141a38e191c4203e43498129054e064400a802301713a26a75848b1c3203e434181270d620d1c1a18d5585c20b8c6aa4e399cb6010c06e82350fde1e8c6ad8e049c6f1c1435d4d5b809e05740324d4f86920d0c33c827e98f712841c78442847753ac1a28347243654eca18867f0b5e0aa46a78e2b1d323a8c73c8e891ab60d8c72f82330fce1fbc3f687eb0f46232c4628e0f006a08ec7448ea306920d0c13f86630cf238dc750423b9cb6013c3f98345068e03740328e3904760b741718c7b06321ab211dce5b044e0d141a3834318fa323411d8249117538e672d8349068608fc16e8c4a9c6f1c9c303862a9a9f010c6a78e29aa1e23826a7c043068e0d14a1882a92a7616842d7867f243653ac6a78e331c7238a42399205046a38dc3f7884507020fcc31c4b3785be0b8c59b4e6b8b4254ca6adc3450692548a6a7c347068a50c4154953b0b4216bc33f8105243653ac6a78d5b1cd611cc24286ad1d223b2c3938ecd083e18e2735cd5b008a3b3c23692691da5356e3588ec69a9f1b9c0218347068a50c4154953b0b4219fc2d4921b29d6396c1a182350fce1fbc3f987a3108a55a42eb956d06fe0df4735956b009e019c034820b05c20b8c11f8d4f018217f46ad8d5d0ede189c97d556daada0eccab85569868e0d14a188043046a1fbc42287a30fce1fcc154953b0b4219fc2d4921b2ad255bc1d986e72ae3180433c8ec71d1a4814760556f868e486ca75956d9d6211cc7635569820a0d1c90d94eb1cb60dfc73595692ad6013c034556b9c3211cc7105569808a396c17081330486070c0278e1d08da3862735d4eb050239ac2398e80aacf0d141a486112a4555963038fc8aac714041ed4ebb9d76534a941d2830c595586316955faa1e2322aaec5c12ab700d411a480f85de203aaacc0112469555e3d694d2aaab1a447e5555381f2049aaa8c1672931553e16e8ac49cd70d1c743921b1cd555360e080b89af7353c1708d7aaa971c14300554981f20d141a394eb054e) (ReplayFast.packedGroup 6 0x20405a51dfa36a477c1fc8fe2abd3085c0e4428b8d0a03dc14555e78252003404f55e581ee568aaebc08904b5574e55c8ac706362b72a4ac035292954362e0950c9c4b1a2c7124e538076394a986c20f261957163099344853716d414d52758b7e49d2ad9c6db2ba556260399588a4e713349394f4b8ece3d2a0b8c4e102e151561059454a75b08449d641d78992075a944c349251155a623f95d6a64f1774ae24bc7a64e2f1aa99c2132b6554462e39510a7e313249f854a5807a55a2a45c03d2a65397e2df8e5ea8c7138ca3153e381924f8a284c17b0a114dd61099374a6cb14c49b249798b8e25e2a2dc14f05b538f60218e3ca8af1b6ca5254098636522a9e9c21b28b54e6e2ab94569463081c9cd4a1f843650224c9c20927a524161ae890491ef087447b48b7844a22da41dc779107525e6021837c92eb25e44ba8a31062e264a4bac319063a25d24bcca1f147a0c6c4bc55e38662578619c81810625577e2e384872a21577603995db8c0e0932aecc3bb09020dfaaebc5c307760dfaaeac50b07dd574e2db85b50c7600b41d284b8a82b085ca0a542f8dc650baae8c5dd0bbe1d8a9a6c54126993d2e26a8f4a859f1b3416755cf8aaa4f3aae6c1830a39572e10d8586ab8f1c4cae355c980b20eaaae3c18308aa155c28e55c58c1617242dc55c38aae1182ae0c5e3075956fe3b0875b0ae2054425c8af180ae07fa555caab09a613845574aab9556135c5784db3976e36cc6f584db17912ede5db8da909ae2e5a5dbc4d309c22edaadec217019a07fa92dc0f724b55256a4a8064ab771a5c1524959841a05b24abc95712b216e2adcc20704220834550521f914621e26facbfb1a46047c5a34bc7a43e2f1c90f84c51be956de32192f0ab6b195c2dc54278aa60f7ca13858b03d207b428f87570ff556ce06094412681243e3bc890eab63030c3218436ab5f08843c18588ab5b1a4c35d55ab81020972ad4c217015a4b5aad3c21906b1569632193f6a8a30b7ca2855a38d0a0a229f8c771041e4fc4a3e55a1862a0722acfc0f92989496e01f925aa62f070498b4ea38b9e55ca750c5011d423a8aacec01524694b8e000837e91ab089445b92e311a954960199524ab370704a0e559988ee1ac2acbc1c10269049e01f81268c53231431455958fe61e6aac9c045026d5646040825a828f11b41fa8146a92f00d40279496a9bb174402394dcab1f011c91a522584264892ac6c2a30625562e0118013026556260cf809eab0f1a0c3585585809e4a02ac1c8470f5e5482ac0c5cf2a2955fe0c8855caafb184412e557b8d260ab471d5579842a1de413192972171505ea0b837ca7d74fac0734c339bca37a42958c32a95f52bca3e5429a85210d2abbc0c304264ecc0735575820a0a92ab9c6110c6522fe37788e9117d0e5e02a85db072d53d602385d129e955c699286f69a53138c694556f8c0a0fec28083d48f231e44421556d883255ae2e89342aad30fe41c05567803602c2ab1c2ff066154f600d83f0aa23010ca88553388060e0246fc8df0d65545634986c2a7bf03249ef550f87fa066c60f54fba5e615f241fc4e9111e20faa38d2f104c54fde3ba92f326814f1e3bb834ca5e34bc441a53b7a78a1cc29c8d49500d94c16083845ca5a70dac96947358ed61cd2942c549012e08143b4831d276e4fda939c6cb0ee60b8c131926f906623a437b52338e3606341884b71863a0c6c5b84f698eda1c349e34f4b8aca14e43549273264a1bca7a4c1e927213c663be93869da71f0c43e812709a2113a765c05504813a8e03a83fd2ac53a862cc84509cf317841d64e4d82521f043d5402f805e3d7a70dc7ad24dd014e17f8fa4805f386c0298383005e393420c8f01044a3b2c2e284770d0603e473c887f11c2113c35888f10dce125426884f91ecd39e61128ed29c9b386c0298383005e393478485c51cf21fb411a4e7988ee1a0c07c88cb0f82212c3588127089e1b9c268849509f23da2726ce1b08ee1a0c07c8053070600bc2de8f011cea4abc72987e70fda21d4465844f0d6213447ac481390fa204a70fcea10759014e02480531ddd386e0248eee80a739347af80531e01051e2808db680a700bc1128ea31cf2171411284770d06187c07c85cd070a00bc1b18199032e064c0cd8e1f1c363b4478c807311e222dc3f387ed10ea1e1c465844f08a2051c35986b10e1a1d9c26887331ece23fc1e281e700a63d22768c6110c7139e601788ab08ee1a0c07c8ed09c9b17341c2802f07960f1c7af80f90d0611dc78082251cf23da47a584971c993b4e3f888b69cf3171423b868301f24abc72987e70fde1fb443a87c31196113c228926324c21ac427f819109a239e2768c7e70fde21d43e18451250a498a765c19b1d47498c3e087ed116d3a8621683d89d3f01d41ff809c80e30d8c07e80710f0d3a6e2ad81830ac53a1e27e86d709e90f6603a860507b139e62b08f668f331e643f243d987fe0f6273bd50f10fd39d634180f9044a22dc3f387ed10ea232c736c44f0d62125437384f89ccf181c11a92e31b61394e98292ae9c9b113ca8a88b69c871b8ca384e3f80ea18141ff923307b138f601d80351db5389607f828b1c4a08d2715c2ad288d389e11a82431c471fd43f44e0f8d22381628593149a2302b431b4b659cae08ec1a283431a2238147368e2b1c86)))) (q (q (ReplayFast.packedGroup 6 0x4a025b6cb6d05be2e126b6cd6d1b2d582e3b9960aae2b0854104820f16115c4ea2d94769b4713742688da2971b2e345c784c317295c4630a825eae1f3d648cd83b723755c360ae903eae17178c1d45709803e006c008922100b551b681a904307ee40925c9d46d1725357e0a281431abd0a6ea2d829aad1f5514b4757079706080c609570585c62d220a3d1cd233647840a391e89ae705d40b98d72ae07184c1f6570180fe01f40ff56ff808e02c2b7ec0110026036ab7dc0570759592e36583912c961282b7cc61504b55bde04481feac9b4d84b2640b9835a02e2b7ac4c917595bce0f882d8ade3004400d80b8addf011405c802302655bb627184dd1b0d5b7617096dcadd71d9c271853d0af55ba617184dd2c555b9e00d83acadcb04f416c56e38a5605d492e4cff85c233fab70c61504b15b7e4458836adbb1d9c10184dd023e57be3549536a65b0cac14a95ee940f047c996494b92960b8450343bf8416018c1df56db89ae134c59056d990e220da1dfc391028a136c9d7886d0f92215c444816b077e11d424e56d7803e0eb2a65c105299523ce103831d11e65354b5a56d58b5216bc330567f8ad614243888902ac57047c106831d0a8e23cc41988370f921f64b15553782861b34a9b564383d612dab14c36b06ce390c4df5407852a501aaebc30d2bae0c3a3eed6290fb94ce62a3967e8df31be4598964319e91be637c933919b95b4e277942eada313cca4156cf873a12cab66c20f1e955b2e3058632ad9308bc16b562bac5605b2b63c4dd28fa12444408886ad8b529c387831b11ea1cc2b61c56926ca1c34481c89712055b062a3941fa8120c6c0b9941ead7f177430056bd8c1618d2adac65b2b695aee780815d1fd15ae614a830ead6f2fa418e8cfaad6b1d9c35486f2ad6714ec08f85792bdb4cdc0b55175964e1304594516ba2ea57b48b556b1a096119c81656af8032009c05c56ad85ba322ab55c559270d5aa635b9490ad4f0b444ac56a5ad4a32fc59884db19c15a96b5284e509ba32d2b52cb2109b22c9ab51c36b06ce26fc72189a4ad430114099569f85220b5ab4ec4b7096605441d6569b993e0b7463f554586d60d9c2594c89aa8a3222b4cc22f06d61a742dc53398df2590c5934941927a25042dc49d3939e274c2dc49c9938a27242dc532389ae083c08f933926455a5e388817b0a0d5a56b4a84cd09823382b4accd909b233a2b49c4e119b95a46b338b18ad1f18ec25c46f989ba135459646f58df21ce437a568d889246e2b43c76b2d0d5a2e18c870f2d131aa439856878a7a15dab42c08504b559be1078537091659bab41c6a9169d5a0638681752cff1cc49d2d3a503495046a0894a2acfb31941718b188353047c0d4567b8306155c28f5537aa6e1bcab3cc2ff04b159de3b8857eaceb025c5ed56738046007406d567189da1632b37d3390af159b6146926c8e6b504439a566b8292127ab34cc07023e351ab33cbd3023e31b2b32ccf505c23212995d32b0af9598e3658ce4acc30c9c15382b690df21bcad8565f8ed614e42bd565d8892127a6b6c2e305ba35b2b2dc4ed285d595627281452ca90b3e0a182ceacb3019c3c5c79d0f15595e28f8519030e3f2ab2ac3912ca71b2c25056518eea15fab27c14302d959363ba8576ac97078421b564980860e02b1ad6351eb9591e15b82930669591636682e10ded590e26b84e319c14e4601a9390a4af1b340a19256a2870b746304fa1a2863e9c7cf83f71f415906395872722b558fe62582e3162d58f62ed839aac77118425b563982a60b6a2ddc5bb0fcd20b641688d6a1e311cc878563789c251fa3cac0430f29538ea7187eaac6b467c1db91be81c7084c26f857f2446038a765c5db1d9558ce0f584b8ac6307ac928562fa25e3c9c1db913aa1d743a487583b71e2d04ee272813aa8c70434a31562d86de46b2352c6a511751e563ca8978ac3700ec70d9520a86f05d4a109436a18342ec1db90c0a4d7586c28f41d5a4d60f6a0d5c2ff056d06a60d481d5035558ae0ee81a4ac53205c167562789165442b12c00106f937fe290855c9bf337fc5e584cb1bf135e65c58d7905c63682b11c2ff066958860e3833895bf31dc55282e115bd584663b8d1905c22d5a9f8c07f2c2142463b89090a15311249f84deda12e41fc1dd8f0097672ecc5e58ded09ae37fa849cb871b26135c6c55087831a0c4a83ed07d2126421c1fa90a8ac3f53541a752558d9a4954a2a52d1809e4b42b05c20d24df49bc1a74de79e02582c83f4bb39bce2f1426a8bb29bcf138c26e8de6ac3b3f2c28e561b831a060c19b561980b212ac1d7546386020a92a30d46328c1585e3668143260d58563b8820f09c615faab3c0112acd581683396051df5584e59684c9165158460d980b0ac1f0fdc47142418ffe090221ac3ff0869583603f81b30171423678583b72119582e1db908aac1332fc1718c9eac0f134491f5605876e41a2b01cce105c6329258dc2df163558060198efcabff31e43138c68abfb082484855fba67215faafcc391094157de08282a2abeb071c05b55f3a1724a5c41d5571804602c2848c4df210b55c42bf4e9f8f5a3a7a83ed091210a0fec83e509187ee100484852d1806e4b42af8d27f11c54b4603392d111c557be0c0830e9f5722cc332c8d30cc93ea67d583f71f5157b61fc8fb0abd7) (ReplayFast.packedGroup 6 0x1b4c2dc57bb8eee226cbdcd2f729395ede13181e110661f24a1d545584220b74a079454af6b1844ad557b38efe5eb29bcc21126f1455e8a7915708e644ca9acc21101861ddc3219358af631b2c26886f6a5bf0e7496f81f908854de69bc80e6af5f0514365877304c620cc3e4888911d22564a3e84770de5594e0a284d12ca55e6e13f80d90cbe5e6abd6c32d2b4d50ee105943aa6cf4d9cba057ab8eea51fabd4c39d289d5e9e3b7947f116222cc47488d30dde4a563a1866c80db0b8c94a406b8dae12e2000c06d000201aa46fc5c306a61a1446f57a58efa13cc2c257a3808e5e862e69234af3f04bc05781d0af3b183c1f856f38bca1d8ab25c5d1246944feb79913e899b1334b25579ba4865e667d2826c8757015c1d557978c8a5e3abcac55927f2521c13f579384220d42bc8c2110eee56dc1a848058c8a0994402978f8ede19b2b25c6430ede19b446888d7111221c4b254d138b9e344c319578d86d20d942d885a30c661082bc5c5a90c015e2632288bcaf0f1aa465757858ab2572ab6bc5ad2dad5e0e3219736af031b2c26695f8a753030c9d449af935e26c4016577f8b3a169c319577d875e015c3fd4e6998c639a463c4e2785ba389abbdc049070d5de630686329b471dbc6d1559f8efa4942095c5c708ea567a092c12b000a0492bbbc225009e544ea8982309adf1774aa54c0f981e35babbac48b2769576601995d89ab700cc6ad41d78a4a075a744c1c31d112aee1058abaad3f1b74b4f42cf85c20b3aa03c71b280d4ebe32693aeaad300dcab456d18efa5b42996c71526595dce3719638a8af0534a2b539b8e2e4e6a73ac4771ce950a62b594289da703e4769478f82861e3ab76d6ed2ca15dc68a58fa3080a44bab7ac7710af5560eac1837cabdb083caf654e1807653826eec4031f4534a60e196ee978f2f1c6948ddd1bd134a669496f4ad272c9cb498cb4aedf2c9c66e84cb19b15db625f84d716514dbe20a936e95072a0c546844914f15dae8b3941120f519862ee8660aed30e74a175767a4fa3fe4240846720995d9623d847923415d8e7d284229083152c4518840ae970fd47e34ff388ee3ee27f5cfeb2e963fca7f5c47309163faabb0c19b0252003404d575f843e4b5abacd7592e813eae3ba8fab0af94376302860721b945d68ba84cf09b63362487cc9f121e32eabaec133056d5d6e2428380a4e708349395759a6d619aaa8dc07b2a355d5e235847d23f55d56241847b08d241226b8cca51ae22f82984c05526114a1e9438230a76b55242e3804327695d4e23390a0aea3402c80b8473201d5d3e15d973f05655d36ba6848b08ea454aba6d13908ee44c27b2c055044e01ec9844ef79eca3bac77884731ded3d96ba6848b08ea3d92ba6cf4308ee3ceaba5c47521415d2634286b2ae8f1a0c3595745a1023f9c23b9088ae87112408f903ca9f7013ca4a52a58eea53ea940c657254a5c6268dcd1b1dbd2d8e16f8b62a0e317049404fed9fda057483840bb887202ea8fed1fd235a46d423491a6a3fb5d0c233847f23f95d0e900847323ed3e3e028804f1f1d5c8634186acae2b1a74b9054e180e65382b83d4cd04615a5601f8eeaa8a3170411a53e78c0e01cc9f3809c9b43014402790be9b37366c5c584dd1b41354e6a98c9e971b5a545c64d759aea5142644cc89163d5bb63ba92f2a5e31ddc978937c9aa72f6c18b8c8e96370b846a94b1399122c6c5984b05960a2c4a503c173140d424e10682e32e812df684996ed16f95146b8a97069b5b11248f24da7a8d21172582c2e31609368e97996509ad7087c0774b8d971a368c6d384c51b592daea288d6b05c62daab04d609164128ee4a58a3aa8df4124239902aa8c35184a3757418eee098aa08c5c70f292df65be8b8296c30b7c1718b6092975044171894aa6c34d8433453dba7b64a52b9fc10502652df626a8b7ca6d31dd49b4573d978e362cb768b7ca7fb080c9fe573b85c60b7c4a15297842a1de42bf929726ed5ce620f80eea013057c8044ddd9bba132c5da57378eee199cb9ad36b26f5584e6949612adeb5bd45d85733814a02ac910544783d607e4077466b8eee19aa9d2c36706ca0f326bad715041a081c5874c0f9aea0c6418e8c0e9aeb35d418b8c408e671c3c0b98732981b1c340ba85350a0d1cce9d287329627303416e8b12932708341038b129053264c41493d09ad751446b54a3b9476258a8cac5cf288d464e1fc9140891b0fdc2464b598d52135429c934a92132d648c98909080e100c8ca573191ba528ab97c4e528a95cb602a82428f9f151c3e7572b8aaa4e5ab94c3a50975342e06180c11a155c9ea6a91da957708341018aba892314dc248572582660ac2986c17326195c8e46e872ca10b1dc436584c921095c860888460ade73cac1db9138ac7b46848e083b71ebd58ce45e871f0ddd2bbe14696f3061d2b9eb19925095cb1b3416f926e956b0154b1e4aa7956a2a9c17182e115c92ad65778ab505ba2b9aafec7712bf90e9e1d3805aae3b086c928570d9eb25c348a34b0596120b7c582541192960b7c4a24a3b94760b7450e4df98a8250426cac4fd228d0d3e3b9834e9adf304c6b7831b1b2937ce6fc8df32e3a2f12b8fc627240537ce27184d11be55c762648bbaae370fe48165719819e10fa432c2ef10c949be3b9926eae2f033402d4d9780a2)) (q (ReplayFast.packedGroup 6 0x542224bc405092e43fa88bd6751595442e30b851107dd4426045861b04b5441e34a8460a00716a42d08600892f125c1f995072005125e1f98497002a2eb62e68848892f0fcca778bad1e3a125c831910d2216057c729c0f91ca5125e884849707fe441a884c407221d2eb624b83ff080e53cc88483f3175a174c8898477221544261f994ef2212622c88b54f3892e0ffc203846b2216443c883d88b220d125e1f983ff080e16bc2d08849002653cc24b846b221e441caea910aa9e70fcc5d6d4f32219125e1f985a11092004c2d78f1d07fe101c25e815f221e441cc1795d507da440c885982d092e2eb2c46c6913117142c2305169a312122c8b455438286550c167537d862e4df20d3c1730636069aa1bc535286d62262cf85af0d8562162e680473109621e20d9342b10b17fc91a548b890a522aa68d4d10ffa1f9c957423d9016089c34280f711761e1c11e95a2a77b20dc438864301864ef40618837106a1ee446980e525b6023c30f8426a7cb15c49f258838d2e0a9aa6bc68301f2535a1bdc3f906f5620618082a6b0ff35b45e552958ede20cc41a88e911a64a5437b587d867e050c3ef488183e20c3a249c57b09262204457587b8eda05d429a8e50a6bb0844061935d2b6161e627992d8ad731c54b5c5877a6c24d02c3ac77f2b4d07660ec938311995bde12b80852ded15fe270857eb0e71914c38c77525e74bccbd557518a1a116aba6d74d2ea157beaf78fd6b0df34d4be28d3692a35c54721494f92a2253c016540f841a503ac36c3f306ca618495357d381fe5f4a9a8d351211d57be8d0840523e528ee2f685f50b7128de51d8a3714b6294452e8a0b12a208343b395eeb0d716cc2d28638a3273e8c8c9912eb0d3108cbce842ab0cf16b42d28600b0cb5c54a5582b299135dc4589cb131911618e202909aa99b119c23f8fdaa29f00ec11a94cd01314046899914f08ea4042a33d1eb239a0ffc7e84dc1a8ce33e26dacdb530c637042628ba0b0c7130c26e8b9c9b6b2e6c6da84d11b7561862d885a30c61617e6508ccd05c62c8ac2ec22d04d9616e36c82d8b0b30a3c16a56a78ee60514b5397b0b0af00e40cc809ea507170494192ae9d3f3a7c3f756b185ba2cba589c34b162547deb589051235a11d48fb56b1ad62120423591a6b0ab08341088ab0a8ff138c3b8947e8c5f181c3174c1d983a36f42a08db8a613089c9845115855e04d2714c5c51c525d1a803c5c90cf218ca39ac76b0e69114607c84770d061142802d115200e11cc8025115891611d488a47958ba24a6a126c5c707761e52120d8550b22163c120824cb0ab08d42dd87e70b2a1ff412645bb8b7608d29a5c54104124d2ac29c72f0e82199ac28c183043615540e6584f8a5e242aa0dc531283550fe060943e912f1b5c2594887912e221ac26c3490cba1d8ac25c32d25f161262f083a88317174c2c3858503d21df4a78818ab08f1554ae5418b8a3a1d2c2c241878316061aa10d4210e614f16b8a925e9aaf087c2c34b699aae0b8c16f8b689aaf2e041708d56869f1cc49e2834eb08b0f14c1a5843873a60b2c20c8e92d6923ce16f88f2b07f1a3c34895ccb0770634461845f307560f642492a6b0771c6c1874901920220e41a85839a9aa1bc2c1bc5a50b6e1aeac1ac5d3070960ce2e586bab0635f0c348868d03f612dac17c3c707094b7e3a7874d25bd061e0c3802c88ab115436d969cb05b12d425981f90eb6110ac15c21725ad17c617085f0ac87567c36b9642b0530e7c32d8442b04f17ec27e5825887a10fc3ad81f90975506621e843f0eae5062461c18d11855afe33a96beb0471c4c38b85b8b043194c3fd581f8b8a11bc3949746b03b033c221581b809248d29aac5c326a960662b585671b95605e00b8029026560562ef86db0b71604e251850b2baa16bc22d40038ad6159c0015811914a1532c07c77d0b09603601e97e310ba0df2339c6730ec50f762b5856700f618241ee580b8ad6159c2b485651be20e746e957dbafca5f6cbfa5809803a04cac03c54f300b22a4c01c7f1255d36be2b385650aae15646d7580181e204cabffc1c5055204d2bfec0830169000e426878910c220f41eb800306f95fee27692d8afc715ac2b397e2aff3070ca0e57f78d0a0a1abfac5670aca5fbabf9c1911c714d56239837f26aa487e2b385690d06112a2a5c5670ad21a0c237854b243e112a2a5c5670aca1c94237854aafe300747e557ed8ace15a423986832fda23aabf7c7250a955fb69aa844aafd71e241ca57e98ad215940af846b09d25f7c43a888cafcf01f404187faafcb15ac2b3860507a95f8e03a83d6afc3066c2a657df8ace15a407c844cafbb0f5cbedd237113d5f6620e80b6afaf1e042c257d580a20e529b7c04503864dbabe9c68b05115f4630283daa8071fcca1e44a1aca2500c25057cf8e4e16f431547dd81ba198c1a5827e81e703d407980f70fb949561a386d90ec517c627292548bcf17c42f385b8af9b1e04329858b03da110abe5c017004a02d2be4c6df097150e61839438af8f1a5c1504d319a625f1469754b38b8a52ca82ad055205a0fd481d57c58d5231da34ac6990d2a1d8abe1c68f0d1a1d8ab93c2110ee65c9c13157c18e1a14bc39657bf825a04bc999535b81924d6a9edc77927b551fe41b88b528fd5ef62e48600a7b708549ed46d58daa) (q (ReplayFast.packedGroup 6 0x4cc08f920b20561194813455fb24e13042af494d863a61ea26fc36706d612d40f595450e9a0d9492883cd09be12f4c718a471299157e54f855f135a12f496c455f9536157cc998a728abf2a1c2af8a9f951e2a022afc985063a1db454d85b10b56168c2da8957041a157c29184bd0056009c1b2801906d629cc099811f1ff2136cb408a4314fe5b442a980b2953716c42d585a30b6a255c542ca8509ba29ca54ad20108fe119c8a94a8f8aea16d42d185b10b5664c453984d712ad29ee3b6937894b70cec1a098ef13d529361c893ae94832a2c4618a2c943b1ddc33649f38c8619144b1ca6931b627aa2afc4c10abd25161b4986c898325144b1894d098225524b1c4c5099e29024a2c9450bfe29ea4a2c4c309a225522afc4bd326a638cb18855f128a648c52d4945928a258cc94895c92c71374c634945952a64ac4b1455f86ce12f4aa2875b06d20dac25a81f9088a07c43aa8521128a0cfc36398e30a460644c90855f327264ecc7a8a1d152a2a3c54f8a9b13e6159438688c1116a623a50ec20306ce0da4222833f09c60b845458a6915262a642b381750c861c34b0b88bd019220bc50e89ea948f291c2718a4cb2770d941b48679084964e61b2836912ba254c10484250c3e64e433c895eb273190c7d559378e9a4942c63d8c714ed58c6c9a83f32c6212f41b3836b096a07c41b495450eaa14842ad5631897a58c4c9a44df897a638c26f84e109ca2a5226fc4bd31c6257426f8962b26716d42d185b10b5664cc4ab593594e616d42d185b10b56255c26e84db150a17fc5215181a302119c8b65933897a135c6938a80b26364c453b84cb12a964c625f84c512b964be2da85a30b6216ac4e44a5b9322156452d592d897a349a53dc963098a29eaa85d50b2f25649ec9384bd31c60d9c1b584b52a8a258c0f5874d3256494454a592b89ae631ac93d92709c664a626a8954b24f64844ae84dd14ed648e25e95450e9a648cc92c02b0042009c00c893b0ab2253ac91c4dd14a24e644c15921897a58c6aa2874d06ce0dacb1884b4b23f19145354a1d9d9a63ba4a2c4bd06ce0dacc718e43128a287426e8a10b23b1b64384591b840e05d40d259198e1a1db439850378c6610927b1c4b50e9a58c20fbc1f70ec5347e1b2836b1a3e3d8c238848723453eee7ec8fba9a3f0d941b4836b205240dc823904f0a0211b468f59178db20b5a406c2bf101a5f4ac8ad8ef13c9203640687f52e59644e0c0830ab1cb15a42b38452a85b63ac3184237844a00ec03a82369a3f0da41b58a75285a634c28c8a7d03d21d2c2c498e494db0d941b48a6d235d2fe65fc8d1eb2234b642ae590f8ed65b8ab07d8ff13f1558601a85c12ac14e961b283672e1e4e92440c28d05ae0b543aa8880a74b4e944d851d58b7e583a536cfdf07f247624f0c6450c862784c6d8a4e93e719143218a6d31b627ca8c8c36506d20dac8c8847323a949fe93f837eb21b1d543a58708ae5b176cb96590b86ca0dac7fc91af20a7414c23a91f8b2134b7453849158a4615042948914b20f26e4064899cb20b0cfc1a089dab20709ec4d6590184f226b2c7fc36706d25c62bb3c4bd2ecd63f606098fb84260392a20c213288215f2c65c55931954fee2a082090ed612fc9b293fb0af55abeb5792a6b1d70d9c1b498ccb1cf639cc7589949d0f13d474384ba92b7084c7d5494792b6230c4a358f9942e390c54058f79c86282a497c9211c8624ba498c4f32b5d245648a98d3126163d6c7a8a950eea2a6ac7ac76f0ee22a4ac79d1ef233a63c61fb91ceb1df09bc4d658ebb1d62a62c76c9731c862612c75c52b152163a63219368b1cf639c29a85411515639e4c6852913116396c7285470a8229dac72c9830a72263279fc9831e7e25f2c71c6d72a89638614682b2a5b71554c6952b181860fe4202939525624b6a6d1c4df1b45637e36b84ef2a89637618d94a2b1b7197c1b3836901b21112c6cc36506d644d48a8847322b5635e0f881eb039963568fa91ab08e647fa7b1c36506d647d48d58475209d3cfe49d8365122a018c7b198d51e7e11d477a58d588e211b47754f6386ca0dac7788f63090e3cea99ec7052679634e0c1942cb1a3150c2968a90b19f1d5c22258cd8ca610f2c65d3f92f19631e27184cb318e29ec36b8a72b1930d9c1b58143028a6312c63c4bd09965514539524181b24902c2dc28d30b563165088e4314e5630e139825ab18305f409681ccb17f1aa426e9536b17b086419681ccb177189c7d541ab83560aea5fcc31d17f1347e68f8bf89843151c61058b986322d62c5bcb1909c2319ac5ac7630a2a441ac59d19b23da122c81f58b1a34262be822847523cd62b618c94a2b1571504104939eb153087cacf58a78c1618343b158a5acd22d5ac51c3f72281349e3be971c9a3334645ab82dd1a4d62860a6989ab13f1a442305413a826627c80c847f2041627e240848322d962760a684b6a40344c42349138a0b340bc23d902aa0a34804828847f20b14806240848b24013f66a668fd908e63f7ac4dc6d7096d626603a809cb12f56b41585895819e032c1f6445986ce0e8c0a684b708b216e2769c46b1da53a161778e85049d624e209929ab1232b5c96c8ac8b11f0824295857cb05f1df42779482acef084cb3b4667a5da199ac16c50b2e2959d638c8312aa13059ca9554f3809e) (ReplayFast.packedGroup 6 0x26f41f989d30b6a168c35d9861129e1cb44eb494f87e663dc2a198d11329239e1b3836b1456390c501472d8d525c7a0ebc1d713790dde3a595a686eb14f41fb84df2d0d075e0eb89d70b6a168c35d82ed13a600ac01385b106b60d941b3836906d61aa42a1872d054e0ddc47398ef04be0dd44e989d703ae150c396837711ce26b41f9855b0ac65e043a5893baf5a2682473ca7f2a021d9c2608a7f2d16285c47d82df3081157e8ef8fcd232e0ffc7e0437793a6275c0eb872d26624b6c2da85a30d76157c47389a086eb47748fd91b32392446487c90cf0d1603fc1ba83770bb618247b2455f8d520d9436586cd0abd239e473984b1359239e2a1876709820d2cb4588fb11d2252cb5a472d83ae275c2a189d30d5216d42d186bb00560d9400c836b0e5a239cc6981332631239e49d872d06ce0dac72181d713ae150c4e986a90ece1c3cc7685b50b461aec19e894f25b626142b488e7117a0d94c63898f23420dbc2fe897c929f0d9c1b58e4303ae275c4e986a907e616d42d186bb0ac613dc2608a6d0386642a49dc72d06ce0dac72189d331da130452392db261d1cb615e81d713ae274c35485b50b461aec1b2872d0d96157e2af91a106d2474c1f985a30b620f441fb8a9f285a47ca396c1d713ae150c4e986a907e616d42d186bb0b620d941b4872d23ba46cc1fb863924051cb61b3836b1c86275c4e986a903ae0fcc2da85a30d7613041b285610ab61cb44a281c70386642c98f85810632569c4d6472db1d61cb44e148e78d521d9c38788f52d161cc44d68899862a4be2396c5430d521d9c19e872d14c61424b3f864d112a279c47a968b31dd1cb62a1870f06ca0da41b58449309e46a48eb889507ee23d439641d793a6275c3b384c106ce0dac0eb893b25b625fc5288a550d52239c7218a530d96613c44c88e90ddd239e4bf8a5113ae075c49d92db14aa14bc2da98ed0b461aec4e9802b0042009c00c8a0b11ce253c17098d891cf130496d8a5514161b3429785670ece1c3c19e992505c25ad447288e7117a23744f0968b320629624bfc1d7319624ee0eb89d313ae1d9cc7684c112fe260c5238991135a0c6449d82e3041a587cb5a49918056006409998ed130616d42d186bb13a60d941b5893b132225cc170974c932363b44c1834b31de275c4e986a90ece1c3c1b3836b1c86261497c8569062a521c291855304f61cc44c888f483af075cc76896c83af64bc0eb89b5137a634c4e989d70b6a168c35d82ed0056009c2d8836506d20dac354853914fe4c644f998ef054e097c88c90f905de46248e2c1c10845075e4eb89d306ce0dac0eb8a5114ae5b34721978923895b36260930f89ee4e928e2c02b0042009c00c836706d6390c505894f10770b84b6641d78a46274c4eb87670e1e0cf4260855713e6075cc3d8a771422159441d41d78a46155c0eb89f313a6275cc9791c50d9a26928e2c523238a15943b3870f067a130498788c0a38b29fcc77836706d20dac8e2982513e2647c4f151c5b20629fe38782153171075e4f989d713a6130453f81d7150254045458a17311e221cc2741d793e6075c53fca7f13a6275c3b3870f067a1304c3d8a77142220ee8e28a61261e20dc460864d13ca63bc18c883a93e7274c4eb87670e1e0cf4260836706d6390c53f89f330f629dc8e28a61261e230432689e531de0c6498e530f916a15da8e2c4c131b663fcc7589e5125a29e4bd58645261d27ce1b3836b1c8629fc4e989d70ece1c3c2da85a30d760cf41b486a932422a04a808a8b309e112442c91d7238a230421789f314d263ac549592186ce0dac72181d7937e274c0eb89c2b1a3148cc6998d090770b7c41d58edb1da275ac7cc4c106ce0da41b5925d14ee509cc12843d14fe18f498358ed937a0c6c4e998ed032216d42d186bb05da00ac1b2801906d61aa4099931f066a168c01385b106ca00641b498f8a06f02c481b58f984f618cc13c80b1084963dec7b85490a8a29f2c7bca5d0a8e2942c76c9b503224cc23c5c78b00d1240e3658903121517c63b785f0b1c70834ba0587b93a60d9c1b5987ab18f0d9c1b4863d0c8610f44c056319f6e58c47e758c5b1ee294a728c76f1ca1623e224966ab0f71b2c36698c4b0db190c3228a9f31b62a12bc4c6cd141527c6321864d13e1157e1b3836b0d961b342af578186d20dac2908e9b0a31274e2da85a30b6216ac4e957238a4a4fdab51c133023e5a8cb75d0252d5f11cc82256a386d640f2b40c133208958c62398fd6ac2f28240318920abf7083cafd4433915a21ac45888892f020e440f08432a66f4cdcb7a49dd867a0d044ee496f818603044c098db12dd29061b4836b117a529c3868a40aa8b083cb75550186ce0dac36586cd31f129fe2b4856714fd258e06180c112c5251e1b4836b128d4cc61f985a30b620d941b486392d5d482e14682b4a4030c6c9984a9f86ce0dac5068e4314c524be1b3836b125d2a6e26082090af622e42b2899d0682030492e987d028a5a8a547c27b0c652a161b3836b13b6390c4f34991932225bc4c4898f148e0d04386978894e707a41884a4786ce0dac36586cd31d9255e32695008abf29fc7218a1489bf5c8c45744c1897a137c2af84bd0b6a168c2d885ab151e13044ab8a81148e52345424a47898226142d885ab0b4616d44ab855f00560d9400c836b14e6))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4292853b131103f64c685311515038e015801902663cfa059c0fd0166265407185b50b461aec015836500325a8c4b240b3886203f454c80b33196297207ec0e303ae1a9c07e854708660dd41e886a701fa038c2a398cb13110dd622780e313a61aa43b383790ad616d42d186bb01660d9c1b5870d2f820dd43248ec511ea10bc45e86cb0d9a63144e985b50b461aec07186a90a5e47c44e985b50b461aec07186a90d4e00ac1b2801906d61a8a353c44f01c6274c354876708620de42b585b50b461aec0eb836706d20dac5168a5b2a02230c54597c1238223d4520842f23a5113e1b4836501fa148c30f80e30a5e10841e8443386d20dac46192db12ed03f607189d30d5210cc22780fd0e1a0f4407185b50b461aec015836500320dac35340fd8b6a168c35d80e313a61aa42278ec506ea0de4324842f0ece15ac059802b06ca00641b3836b0e6223d445e86cd01fa390c50586a7a3e21a8e8d091e70ab211d409996ae8c930d9c8e0444f81c6274c354876708620de42b581d709820da41b58a2d14b654044618a8b0e1a1cc447d88f511d22904b5a864d13d663bc171895c8867038c4e986a90ece10c41bc856b0b6a168c35d84c106ce0da4219844f14b6540450b895d05c25ad447291d3238210bc520444f862a113c97c89ac889f10cc18e834b13a6252c07186a90ece16d42d186bb016613041b2836b23e246848f3992508ea083451b95370ab225ca219c43306ce0dac72180fc88670d9c1b58e4301c6274c35484310b6a168c35d81d706d228b454088c3131e2a2a218c57508620d9c1b58e432d9910c60eb89a90982274c07189d70a721cb445888e9116a1dc41bc856b06d20dac46189a5067e1b34b5a82df31de26b421888c10e1a270a218c27b13e10f4605981d706d20dac51188c314a90de61bc80e30b6a168c35d81d713a613041b2836906d610c41e891a123ce47b4236847523e25bac2198767089e289c53488c30e5a299c2ae88af03862374212861f2f81113e1b3836906d6609427b443386ce0da41b58a3314e2230cc128a9108922a1a1e8c37901c6075c4e9836706d20dac35486ab07a228cc5388a991186636cc7f98eb087a2a444fa8937153a18f42929533042638fc7d5443181c616d42d186bb0166075c4e9836906d6288c52e8a5711861aa429c855b23e10de607180b313a60d9c1b4836b01fa60944a38a4f27f215644a740fd81c602cc0eb89d3005600641b4836b01fa1aa45198a5d150e259446198cb152204ccba1899481fb038c2da85a30d7602cc015836500320dac8d091e708ea11b4b7591f1026625142ac921081c7075c4e9836906d661ec5148a7d11861d9c53a85670e1a255c0718a6131b663ac4f28a790c8a48ea071ca7d06d60da40eb8a29118629d42b380b314a2038c4a9895481c70da41b280e3231e038c26089d314fa0dac1b481d71452230c53a8a770a521cb44568895271a1c3428280fd0ace1d9cc3d8957117a1924323891301660d6c21886a70d4622ec3f1883d10fa0de4219844e886316d42d186bb06e9038e53b84c113a629f41b5836903ae28a44618a750a521cb42b38767115a1c34c3d8957117a19344f286490c8e16d42d186bb06ce10bc218897f2382274c3b380b312260d6c35386a3117620f41bc8381294a00dc0718271125925fe1b283672315255e19d834132292556c65898292a70dac1b481d71452230c53a81750a6a1c344e9876730f602cc52884c112aa6324101895314c2255c4f298ef063a0b8c93749578682255a4a9c20331920d9c1b498db087e279405e834131f1253e059978d149d251605981d706d20dac4a2494786ce0da41b58495304a2a7c53889812dba254a4a2c5571186288a41dc6cd10751cb63b88576816702cc4de85b50b460da41e886bb23a50f461b2836906d6463c23991ca86eb0da48e940b3937a075c4e985b50056168c1b2801906d20dac1ba80b311864b6c35d8a330d5246848f384752d0102ce1ba872d31d626f41f989d30b6a168c35d83d10d5225140138019128e527c9e780b2928f0d941b58561038662c24a2c36512fe25121e8ca9107a229c21bac9bd129e274c0eb836b06d2251c4618a2d0ee213044de83f30b6a168c1b286bb2f0228cc38586a906ea46824c7c44923cd251e39681d731d6263c4a983d1128d263e4e9872d31d626444de898f136a0f448548a9e936b13041b3836b142a390c987499195160f44534498f93a613043b885771162257e47496448e5b26f40eb89d306d20dac3968a2f11862a344c798f515262644541852d09820d941b3836906d6609453583d1231e15dc992836706d6390c50c86cd0982257c0a182e12cde1bca4c8c9d3137a1cb44da85b50b461aec4c849b58d522a724c8c36b23cd263e1b5836903ae1cb451788c3137a274c2da85a3131e2a0c35d8a9d0d52479a4c7c72d1322263c53549918e5a0dac1b481d7145e230c54689bd098216d42d183d113222a0c4da91910d7647624dac3d106ca0da427693cd149526461b583692395263e1b3836906d660924bfc3f9234125161b2836b2c611cb64de83f313a616d42d186bb30c21cb4354862723e51cb62da85a30d761cb44de83f303ae009c00c836706d20dac51988c30ac22a444a281c312fe29c4b8c80b492ff0da41b583d123a640d423b91ca8e5b) (ReplayFast.packedGroup 6 0x11a48d242f188f611e423291a882df3eb48bc819b2035038e117822d0e360c4a02acd49063a3002015c4fd285d009e3bb94708043172431840198c9200ac0108027003201544d740b39e92072202ac0e306ce0154059820d2e8220d446988330f9213043bb82f102de0d6c0a2986d0cd90daeadb9740816764044d6864900aa02cc01580191342038c4d8891b2f66018c4b689bd0266047c7734369841a4d9c4ac43658b860dfa178c05506ca0bc41db912e86cf02cc2fd89cc86b7015426093ee85e301541b3913a84bf1b44c4740e9817a111202ac05501c716d42d185b10b56250202ac05501c609f44e640e380aa02cc07496d1005600840138019135e0154138805531fe26e402a80e931fe038c0598279135a637c2b5820d067626a44ce9907137e05149b68873101220e43ef82f127bd03a602a80e904f226b416e89a481d3192426093a506ce0dac72184f480ab1924071805531de0b7424e98ef041a0cecc6d836706d603a4497825f11ce2a7c721835a84bf58a450940e984be63bcc6d80e91246289c139839126ba28ba074c25f31de083419d98db01d22834490835b818610bc07340e9b1b602cc13983d1322e07c40f5828101d20d9c49483911e8903a60a298ef041a636c260835b10d6221407487b7106a0da41b9835126f61ce4afc8a6a86e70c64538936d15390da6061837314d503a61ad882331de0834c6d84c101ce03a40618a6b06d205ac3e4883306e74dec18c8a7086d3023c06181df31de0834c6d811506d225bc08f8a6086d3072418a82fb0e1e64221add8ef041a636c26087c70f6220bc0b580e701d20454061808f14d64df49bd95a112dd097ec77820d0676636c26093a506ce0dac5108a09124e28fc721856b0186290c351825e80ab13049d280e306ce0dac4ee83751c86127402a8a21124e277c52186a3041603042b4825f828a4faa02ac49d06ce0dac1ba8e43057a009c07185b104be13049d280b306b60d941b48705322e0dcc7868f3b1e6a3cdc78a8efd1e86089c02a85db04861a0c30485c50f310dce1b383731e9a3c2c789872d2e590dce05986e706ce0dac2e186ab06e61ac42cb86831e223d1c781805504861cb6711954886e7170c2da80e300560a9426093a506ca0d9c1b58ef708e60dcc27a82a91e223d1c78192f900aa176c71389ac8d57236c47087f30fe254ec77c972d1dfd1a9e40e87e88d4705ec0b98a4512fa4b6c27a449d804e008400c802b1236018c4d7444f8efe1dec13f42f185e24dea218c68308e652ca1bac91b133a082c0718375135a26940a1802b0b6a0a9c2188063136110c6059877f13ba24ec4d480c112da05cc2188e0927d510c606082bf1c164faa1bac0e313ba0b7450196171242276c1ba889b085f083405984c10f621edc4599481142e637c5098569028a1e5c0bd8173142a4b6c4b940e386d20dac46180e305ba10c450a842f124212744ed844f142e1de43249617141258dc911889a8c9317fc059444f8862038c16e836b06d2230c50a842f093a0d2c22785fd04fd113e07182dd086202ccc6f8a13085e113c1b58369118628541b28367141228442248f111e8e3cec02a85db06e60dc47138f02893b636c506849d04e6286224ec9210c86127450b97231421127649080b331be284c227935d072217fc504444f81661304b0b84f3274910be07182dd08620dac1b488c3142a0bb4217827113b6113c13e8a18889f63fc506820d016613043248a1731be5b445098a09028a0e449b6886d1112113c24e4649aca222b495d886b26b64f7c9d793e12e5a1ffc985443188622682219c33b02ea392a217c0e305ba02cc21998db085e030c3248a0c885f038c16e8433085e09c4490444f88922842217c0b3085e038c16e843304e2247a219c375086602f405980270b620d9c1b480c1018627644f1985b051a1aaa219c375089e0dd405e80b3004e16c41b3836908661a9c48e891f30b60a3435186ab83e211143ab93a08d4f02cc1ba836b06d2230c1b398ff0d46278c4f589e9150a5b444ef89e507225a32351c0b30192192621789f8889f02cc2178a0088670dd421980b30db202f4260836706d2247448f8915263a032418a8929319e2bba219c37503be0dac1b488c3098210cc4f48a850a5242e4456889526a611244f244338192583c218c0b3085f0a34c8b437586ce0da44ed80c101922484b8c8a0c81c70dac1b488c3016663bc4d6877f01fa038c1ba92f906b2639c10e8983086210bc48d81df25f203044b189f50ed62a6a218c0b30efe0d640f583d0885f63bc4d680b30efe03f4071837525f2260c2da85a30b6216acc828a11028627241b58369118613042178a912dc609ec3ba8a9c885f1304c8789c287a31b6416d41a18f2e1f440d043798ed615ea1bac9ad064e268207ec3292b4d038e05989ad06d60da446184c100560d9400c813306ea0c9c97c80fd0aba347c071811f209240ac23987052631038e260802b003204cc1b58369118626b419392f90aba347c059877f06b20874100899513122634071965f09e222c44c288890892051424f86d1110225ca1bac9ad06d60da4461836706ea390c500897113fa27ec101817526ca4fec44e89ff0fb64be418a87ce86eb16d42d186c300560064099836506d60a8c7fa89f7057e25c4802811f2001075e10e835881fb)) (q (ReplayFast.packedGroup 6 0x26ac94b937727824eb441b882f0a7a14e429487b910e24aec44d803114be26d69f093af27be4d6c1dc94ff10ce217c3d2878d2a56132c91f49379396245c49b827b134705a419a80e305ee03041a089c112d227544db89ab0ace1c340ba8205146219343b68433105e04f445e86c7059a0b6c4d14937936a26f448b89b3136e26ac4ea82f702d20c543b693ad2f2620dc418887111ba4f8c9f089c107fe0ff40718937134d26f60b489b9865a267a4dac2f704c25e524d8c783273126be2e586c2935b172431949a9aede5db459684c519c9269602c8af09343063438d949308be0c3a4ced6d92125266645c883900d9265606b802c93230cac905498f84264d224c6c0432a32552205cc07f017126261129512930f029407749858a7a62ea4c1c20b00c626069af978e92ff0124a5b497d8066547a4bdc5e32de525de91e8eca8c13182412f4019803228ea4bac019304525ce00c9814830f00640c3497180324af20bfc01902fd1b5600c86d492df0064bdf496d80324ec24b2c0192e65258e00c970892bb0064b894957803256d24aac019264d254e00c948e929f0064a3b48c980323dd2328c0190ca11eae00c92208c77006431d402d803200b22dcc0190b71028605087250f561ebc46588c90d6616647e4494b807e251e34294b291ef154c47b49458a824fda4a0c51d30d107de0fa81f6916b082445a488789ae221a49dc76927a9191e3b6864686b711ec1ad49378eda62b2497c645143924b61a58bf886f700f41bd457f841e15fa495c3f9301911562d48454925315c4c1849278b9635ba14dc5b70535248e157933a8d331a64ba84921821a620248fc03b115524762e1948a92370854c2a414b8296616248ac4ef2c851e5620787949227107cafa4911810250e2485c01904c20bdc99948e780725d82470c5c51ce91cce18d873291b7082499548b58ed637e2443c2032d651e3e115878e90fb4a04c0e487386962c123e7c2030f9d21b6171960a85371b7414d485b89065d5a428c2e12e5d1b4e36996a8903b26ac9e089c4902309f44e54739819e1fea17dd73b05f6286a31ac56505ee0d04117877926ee20dc41781e7102222f22f3c2f70617098413f42fd8616150417e430b930e14a44c542fd8a6a2a22166c82f257620dc1a080c1042223e416681e685f70b7416f89608507086c2ac824684930bec12482fc848f1df42c541698c6a08bc4d589d50eda0c2c0b48969040e28c441888dd133e0ac415981150d42179c4e080e3134e1c3c0b99339137505a64cf8739134e18d44ea830b13561db448882f7045e08b415882b3022a24f4c1b820d322e0d444d1883305ba050c3e490fb20ca42bc86b81690506091c01a97768e7308bc1169912861726ac117822d0e720c74185818112d11ce639c89aa90231b1cb72480f807a534a3ffc68b101e38923fcc22f322d18d6117899f056618d4c1b47f78e9a1fd60f583588f8f086442d46878aa6521a124c2490d0d18d6bd9822f302e0ac217bc2f7133209bc4d542f785ee26643e386350ef218c49bb95b7136d0b1e117813d058e1f8e16a89a28c6b18d418c89d48fb700a400b81368c6b266417b86350f8f09cc4e546358ef218c431a93c126ee56dc51280e314ca14a453746fd91a6190c3364635862a1bf44d342f78c6a2712164c2f7058e0b2498347998a7224aa335c66b26d64f1a39cc319134d18d64cc82710c690dae108877706d51cb63bb95b714611aae10897408c6b1cb411786ab045a26643a7826d03e607b43be86350052005cc1b87390ab2073415981368e731ce4012801701611ce6396822f0d561d2c11689990e9e09b40f983130efa1e0c31a873912ea60dc4ea89cf13761aa48be47398ab24852396c22f0d561d2c11689990e9e09b40f983130efa1e0c31a82730b4a16cc00b872d0ab2572c3198739249210aa39cc331306e08bc0e082b68e5b08bc355874b045a26643a7826d03e60c4c3c183348dfb08bc116830b061a07cc3ab985c8d5718d44cc86fd273208bc11686ab07964b6492881e903da61743ab8313045e17fc19a98370566267a355d39904e618c42d280250b66005c05886ab0c6610aa355c0250b661aaa37ed39904e618c42d280250b6616b400b860104de48d437e858b0d571aac381c55307e11bf600b8025016218c4b6b822f045a07a40f6985d0c7a1d5c18987031aa61bf2381c1e90b6e00a401283730b0613bcb0e98688dfb25ec52492f114691aae2d280250b66005c81b4635933226cc13986348d4707e4136464984225e0a31ac2710c6218d2323c3192f2518d62d985a50c6a5f2c01283ed002e60f2318c0d90cbe6172304c8871215126e0b9833d040a15ac387876931ba23fc47a887103ce22f424d95b08bcf14d4c8c40e3831a038a2dac65904d916c60c0833103a1166e3aa874d064e4ffc1874391872221ac44284370e8657e21e9c11528f50a1e32f97028487090c2cb828682ef1a141db85db0b8600dc1ae804f044e0afcb9687f90fee1fd442887a3108a20442cd83972a56019c1be95a3050e191c1e980c302c6056c0bb942886ef06041bb83108b571bf438187628b47020c9d544c19ff249f4bb3905286eb1db49db834c86e75c3c1ba8373076a3d1224ec0190e2a1c642f3442f8bb64c221bacf3906e70ee41dd918a86cf00dc93a435b88fe) (q (ReplayFast.packedGroup 6 0x147a5b3c6cd16cd33fe2d782a69813185c3b14bf989ba5ad25b8d5ed0afd2db682891ac9683008c0aa4b078ec60c4c34b86e4960b1a6c38e4a8f85c22e0a546ca8f02ce2a32578cf2122360edc88e4a4780b2291a54fcf2122360eec8914a9d941618ca54dcd0305ba2d0254cc12d12a52a5e92592a6952701fc0584a91a9ca3572547cee902c23cca546c15d20392a2e790900922452a1e2e78638950b27d405a4a8381da03ac0ff4a818ba6302253fcf8b20c200e4a904a7d83e607e40894a798c864bc228bc9750a2d29de63b8cff166929d619c9623056d28e653887ee940b061c28e42fb85f628e44a482e1140929c601c87c30f5a579a537d503046129b66b68b6d30fd29ae6c082dd1acd29a61e882db0bbe1802533c72b0e5247ca530c03b1c362982532c63b0969298e308967894c300ecc4c4a5f80763a7c9574a5d8ebe1d4c3844a5b8dae5a720eac60503a9296681f91e11fa247ac729909694af1a5c1514a5586322f5a28bc61707e107de28b81f694a7432485a872b218d29468a4911f0e56452a4d1d09b21321cac83c47bd92ea147a24ec345093a1d8a094c0f9033600e44d187bd0251293e950938125a5292e7c3907303363f920c2c189030a00b2524c51d07e1291e258940a948b3ccc1db917094871724c494a4185ba0b8c6b24a3fa21248ca51ec4e127b528ee4a980ee946f578418649999332585251ac0c9256928ce13c8ac2945f0e44a6c459b851a0c9c2cd4a2da63618442124a2b8b8e5922514c8c9144f242c1364a2583e64b0490b86570885288ebb9845e9443170c7fd435389160d4c97f8364943b06b40ff4a1b943628748268485204d2876236846f205d286ea379056943317fc73c4089811207fa50bc70f06364d2a50ac3ed07d6185c28e45ad8b9e38ecc44868d0d1e16b43194a119422284e509816702be3f92509cefb02c23b92508cfed1e09283ebc586ba934b1704119456d8ada26924bdc56d12f516b62b685ac8b5715b42d54a0d8ada5f1a505c56d314d28262b698b4940715b48834a018ada493a4ffc56d2ded27f62b6988293f715b4c2649f98ada369a4fbc56d2b7527d62b697008d2b15b434a49f38ada5f0a4f8c56d24a927ae2b6924c93d315b4ade49e78ada57424f2c56d26051a5e2b6869693c715b4a2e49e18ada51a24efc56d24ed27762b6925893b715b494849d98ada49124ebc56d248d1d8e2b6876283ff15b40ff49d58ece5a224e9c1730e1e50824e6cb83097e2dfa4e5c00d02451b5636a8708937f490ca0649178ada26941d648eb801a001404e475d8332453a3a8d2af0076537a2b8c5db117515b62b688eb0ea21d744df93128adb1d743a888eb0e1215b42b8891691d7272c4758eb8939715b42b889a893933194af98c72938b106c9dd49c38b8643324e0c5ef0b7126fe384856d0ae226f62ff84f4937717fc5e349b9880a50424dbc467136b0eec9da49b380460972098c2a90261269e15f972c934748dc43a8ea0933f00d47144937857e5f4a49ac5e107611ffe17787fe926731c4639852918f124962e297488d6708cc3f687eb11962314359859925cd245e5e38eb891d71c1498948538c22401a412c013004604da40ecce30a52336a292c5390a4a33c23fac8b30f6e63ea3f1c70509ed1e663cc8dc31b9214bc6dc47998f3214e42928dc48f3336f42948db68ef31e8c4be46fd80223b3a1c3c387070a00442ce83ac8d731564a46465b8eb61d3c32d86570a061c2233dc76b277d19ce5b88b0706322c222f3c6d12cd514262848895115a5a1a2cdc59b15de0b643a587f48b5b19ec33945038d721adc2dc4389841a1dcc92b42fd820a0ab409b42c78b86121420087250f2223aa111c4152be904f63f3945081c7275448b8169071226e413d80e3027a05a417e899f064e088c4e0942705ee16dc2d285b30b5a272c4e4864527ed088e17b80c102d20c541a085670e1a272c4b489a70c8a08140ba85032526088c95d8797058e23e2111c169062a08bc3e882228a0705a418a822f104e208c3ec822391ea0694988811504450bf60128017016204f42d285b30a46521c17e83df151e109a1c4c5e70712140c4e285391375140e2f3838902d20c5440e43898cc6038c1f9813d085a05a418a93f9284e26ac4b489c104221db41a8894d0a6a1c3441b88312792216446e938f2532140a111c6a1056d038ebe589b304461bf42f3986b02d2169401285b3002e17f41c492a707de038cae78334844709ec0b482f71396510c11146fd935605a418a89c50a7a4f0231ac7b901c9140e1ec923124f512663b4862729510c2e36b8708859b1dd433642cb8c4e5d620bcc77d0ff610f40f6925109e613bc1d7413d82f204f40b48223937225a20bcc2f702f2198c185413d922e05e411189b713aa1da42b589a70e1e05cc10282f7018219141a0822f0dfa20943f08749281204f416587e28447245c0c88169133e0c9c4d1417982f209ec4e54179926e05a418a8179126624949e08799126905e64de8a3d152e29bc17b8169062a1de49d69377106e1ee444d8031105e4aec43893c1252e19349f093af27be4d6c1fe807502f2140c4da4179877201441b08169062a4ddc41c87790426159417b80c10682088c4838499247e214c426800f10c253fc0bc85250c6a0b3450749bd938a0bdc0b483150ed6) (ReplayFast.packedGroup 6 0x282a960c74127914af68bc8fd30332410295ac3e90ec53f767ee8199209d4a4e8cc846f23414a467e584c0a5035c0c93ed10b0ec528b62d3859f0b5e28b261ac4f724da60b47214b9f898e30d45cf527b8a063c52799c2bb1e660ada93bc72727cd49be5978ce7098a337a92ccccd164632844cc8cc8a4af1d6c3ab869f12ad1c0e381842aa4ab11b48fc524f8b4218ca926d1ab2822428a924d19b2822425a923c9570885491636596c28e67080c08f85470e6548f66a9896c8dbb0b5c36e86baa41707ac0e4449d8ef61272326c3b92a110e261718388877f19341df4433840e10ca8eec7672415367610691dc8a7f14fc6ce435380820d4a8ecc5c10c5d261e065898691bf0b8c8ec47158916237a186c715061938063b78e00a46308249665223808651e2910c27d01c5485e285840d0b3e0fbc01185a108c1126e061849aa4230814a85423786c208da219c5670865482e17098bea40711dca6b51df867e550a8eec4c32f5d03ce19f80f286ef0ca41bb51d989a25a9a4a7d6c9129d25062098517128131062a18c40985f273c6ce8c2e952f0fcc54b5059a58a47aa814d8a322953d3623c8f4c9acf40a46b39058a05346ac8d784892051403e807900b08d644c2381c70308493d3623f8f4ca01f119c240900ea3af44bc806848b2299473ea88919aa3930adc49082ba8f570b64b6487aaa353473c7e983f9233938262388e09235144ae83693b5225d0d3e3b3834e92db5b244b64f6f877244aa7aad14b225e10048a44ee3a36647241db8f6e96d71a5425b4a8f96d62a3a68bcd2516aa0b7468b4edd821a07fa186c295061937e6820848b23e136fe0b489528313008c0c4958c9b3b15142a48dea986b133c6df42b996ca0ae2611c4d3164d2e765ce8edd07ee3b8a5cec40507f23d525c5d3191bf24cbc50d49cf8aea30d460e85390a76308a26fc76b09be15f2263c9cf098e13845ce49cf9b3a2e2a4d5c93d139e0b8c4d551cbacfa31da8d2cb2d19ea0b8c65451979eb6057482046df8dbe1d8a88ecc79223a319287dd0fb163d22d618d88b4a3230114aa6518999764f6c64f513f8e4e3d7a051c0a3015200b283dd07b2a22459a86bd0d7163d2bc65788727227d441e25e942f2173421c85c910716592a660b48a99057545c6b4996db165a136c65d516197d60c7467e4e99862e3a6288ec31d17a544669ed8cf4a20f42e42678ce4a20b2ccc29e8b22a1f72ccc18c8b1ca1f30c6464b50e1825a04bc01650d796660c7458050cf842e02b407750cda93602b47a450b9a10e131c2708b288a4f14942938cdaa15f45ec7d6840522c542a63b9834c90db2c9c670886d19493be63aa8ef8a10f2c8465d84cb196d415eb8a8312a0a71d9c667504da9c608d2824c97b1c9539766608c9f17b6253465c4d1f881e3972297c52f19d92a660978a9887470e8c1d28d1e825311c4094503b83e202343d55033814602a4819503788be1302819c3470f5600b40ff810d05b1409e813985aa05f1dac9a74e279e92389a75ccf4925724b5c75c502792ca511a7fed0e103363ff2809d3511f1537766ee9148a01302340bf8189066940161a281fe9d3f070474f8338a003169c1d84ffb866a0ce41468312805700ac27d4ff993b25a8274fc2a91d3d16762ce85a90d753fd6845909707723c020c3c63b0f5635ea02dc05b030d3fb6aac8e789b3b132c6ce4fa98c320962217c35f085d35f66be8fa89fcb095c5a089fe9afb0ffc8b04b95860e2e541a2897b172a0c1448b4d7b8bbe1b926b0c67316292e5612c82570b4e5b9a5bccb79172a2d7c16f8b76857327cc34b82b88d371a6c15946398c1a18e25c8c29706612de66bd82dd05c635825b0cb9716ee2c2c4a68b90948351145208b6116f129065208d7c9fbf0f2c2114abd84162af27edd58b2b353f360e284229f930124b254f85a3424e4c8124f838c1a1c727bdc4e31a893dde011825688b356cc22c94569eeb172454e46f78ede1bda700c7710ece380278fcf1f220a0edc8804dc386261c546e146bd8b9627cc35e4f6589822c9a7a6cd6720ad3d1ebbf97bc8173011405c412b82ba04aa79fc15d20853cce14683349e2b1d6c3a787089e271b8c4ae4f118e2a1c6400c4eff8bc25f226c9c3450ec6276e4ed8d929df318744b94ef5a3d63d741dd919e9027204ca5c4ee99e4e0eec8974ec58eaa3b12773c60f01193b3e2e78a9c92e3028c4b843078c320c1a762c61d1aa516ce38d90868b4b16cc2d286329683006c5a04eb98ada0ec2183c30704b13a8634a8fca9d3f0c4c19a4e5387c61fea21dca47087607fa725c56d075d38fe01180da9c4f085c0e548f38d9a23ca712d65708b5386e7c593b51f6d38262438a1a9bf3286c24593188227044c0164d998c1a364e38a85b88dbf4f9436f85b89b1f2d541708d169ab3122c7ef49cd939a2c9c6c184cb1b0d2a465488d98939b273426b84c51b1d2a3e6ac8a8f1b2537161078aa88a1314f42844dc38e3216e214ec29d06261c6c22d4db9869225ec9654da788ea122c7ed4d519eee3e142398f7e948329046a84d81ae3640ea6b7cf771f060fdc7bd4d5185c235426b6cd6d090e122489c4d6da26a122c8ad4afb890a404a57ccafb09c62be26b3c481090611f48d94d65a06640ac1db8ef49abb404c8ad847722a1354e37086dd0b71347e4ba8d03830e)))) (q (q (ReplayFast.packedGroup 6 0x38f42e0945105b61fac6a988c50c0618b21f2cd950bd617cc2fe822304f61e0413e80e30cea2c4cbb984f916265dcc92881eb05b6354cb0493fb06e50ae62fe822304f636543c0827d0572290405b9773043613e492842b99b2a17f4111827b057213e4bb98b12871335a416e8d8a857319d413e93f92ace17ac2f985fd0f0249442c281ed03de10543fd93a11cf22d841b98d20844709ec6ca82b90bd617cc1f9878104fa19d413997711ac23d542d18b9f016e088c884911f288645fc15d8e6885730ae413d827d0bfa0f948a384f92ee632c46508acd16463334640806307110f967748d9a85730ae4212866304e644248a590df0c0e41b494195611db10ae66ca93f904f61e0413e808f07ca194ca1397e727ca02c45b2801514060ae435e974d18d90ae62f585f30bfa023c3c093f927ca194c13e80e316c210842c297cd07c213e425485b91b260cd415c4b61811e2d949fc8781082a2d84509d17f05750f9613986751b2a4fe413e95670bfa39e42f585f3011e09ec3c080e30cc6284c27c8f290842162c04181ef0a2e1b7c30183e51cba452ca8696049e53023c9fc8663082a154c72e914b2c0a5434301959121b92d86047827d01c63f6c19a8b651b2645fc9f34a13811e36549fc878124a216141b981ef0aa62d849d08a13228d3c8e2528a0898173c8c7948c0b2265520600e80db1c1151e60a1867aa8ef2cccb568caea68f018c10993470afd51c658082dd17a93e067c08aa2a757328416e8c80a2bb32bc9ed8cf6a27b59048ae872922b1405ea2c8f24a017402c596471d86121c72805cca905ba32127c0d54f15913daeb4d8b20874f05441d34d958bf636524e4ce691266272234dc69b1e493486690970518ed35b6779848b1ed535666ac8f80982b070c9d54c0b876e44f21d3c0d7074d25de4bb839680b707c40f9805a95f735b48058afb202d21ce4398c0b16120b8460a546f8a7a137aa34c74f2fcd4b8656493db15ad021e04383ee9b2b36542fe92e104fa038c331867928d209ec2f985eb16265dcc27d90592c120dcc6f68ef5075e004400d923d0c063b8694195611dc151a633a8d950bfa09f413d85f30bd651bcbb9946909f60dccb04546f9b2a09ec5895469aee6038c1d483af2fce004405a93fb247936562fe92e11b2940ee0fc903aa8bb2b2456d82e315455116b018b26a88709f40718d930eaa5162a16c20515612a861098209154150a647286eea84300dc0218efaa83b44bca06d41120d9502e89a941120e54b862fd85fd28c1284e97094111425455e15394e931392a5654a915696d73bfc2dc897316d54ffe34a845aa2ff27ccc194f6fa30e459c239917e9e4b0acca9c82ba9e473c947b78f22948b29148b345a387e6168cbb881c31ea9168e6b085a32ee14fee1d7984900ae0f843fd53efaefa6122814d1eb1fa2101c8f444d598ee135426e8b549ac340a48974b75a23650448324673981e0c5c27190bc862f19cc6b08b89062e2dd29f5cf2702be40329f3cf33056e06ac14a8ef91af51a9e17586a704691c7630c871c948f107c05b4445948e11129f2c65304fa5f9ca0e53e3845a4eb4281934884ab095413652418cbe490406c97988d9f1b3c9184db99b7216d29f0c1c1016d0ea6bb983a92b92179416d53cd8cbe4f329eac2d7148e0b529e6c0d904d94f2602293a1025a029c01653c7b03610923fbc4b30fee12d29dfc01130114eee91982a6a76f354c16b4a738c221dfc1ac92c514e627f29d8c5cb0df61c0454e53afa7025c529d6c6150c322772511ca2329d14e960e2958aa7435a84ac5810302022a0ca0e539383e609b29c7ce09054d4e360c7856ca6fb0124bd046b5870602ac02546af8d6a164c35752e1a5c23c8a9b6c137020a44324ebc0eb13ad4d7e040935b84d25be29a4c70126913c961dd83b51e494d264f989aea61319149b4410d821a0c42927ce09054946a615181d331412e6610e877f06b128fe51f8a4e898f2e642634ddd9bba44ba876c95708793fae02a8d229e9b01d48764b9f9d2a2d942028ec097330ecc5cf4b0d9732025c5864d679e9a359a6fbc5af249d25ee4bd83ae9b233facba24d83a3524d249844d818b0236042b049cd804e27325dfd19d2822426225fc4bf09ae2efa5e4cdf7098a2f225bfcb7f1b06130c2688b269b072e1c2628d8a96ff36445bf84dd1b054d4e5f38173192d4d46278806aa69f50449a5d09508e642725f8c6450c862fc2840d081211143e667b90f91951420e2348fb8a103420c2349080a2cb11fc2349164a593338c652831d17c1377e6f592c91bbd25ee97e897aa693100cba5439f873e0f842dc520b83e2482a999c1bf036a07fa998c77d138a162a997c1690382605a0dec51f08c106ce0de81b303fd4cae1a38e0928693b163ad8ec49dbb0a94b6a89f69c13042476e4a49854e53a42d78a489b0325d43b14b8b87ca063a50dcb8b143612247044d6f9ade36041ff840520454c9eaea85af311540160868109200a0a8298fd07f30c63e2a98dd6eb20793c662a98f18a6331b0c604d6d513e5184e3098c0888af115cc4d52b5ae064ad2050c48901414c4e6a295791a454c46285845ca61f474c1fc8fd6a6133edc1fe918ea6074684a08909ca5ff41b4897914d2c4e403296dc55908454b361718c76898f131c6cf52cb8efe0c2a962c3470db2) (ReplayFast.packedGroup 6 0x34241f983b3083226cc97c892c93672204981817d283a35c485e89b32f0d342610d855927325e7cc60874f10a6289a58dc2e316352a6e54d8d0887430e848c04d2b8a82337261ecaa12de930161c1974e837704dc0dd8c0505760d0c9d0813705760acc08281bb0c6e37dc2e490072ae6183c7ef84f70aba5dcc9dd408d83e207e40464c05980a06ec09b8d692d420aea514c2951451301631b8c05037604dcba7838317dd2dd661e8b74980b18dc27b841907e60eccbb9892c96eb386c80f941d2366067c43941bb89ee06ec09b8a6faf5a1d2c6fb85c92ae65dcc80b49df807629ba0ddc1370c6e06ec27b8b7501c65e7c053863b04fe0aec1a480e312de277a5bac1bb0c6e13dcbb98fdf0c6e0fcc1d98795125b2c4ca0e41bb8c6e37dc20f841309ee04dc07182bb0566550413f81bb025a5dcc4b782a72346094471f417da2c6504483c413782fa4be41e5813688c705fc0e7413782fa13b4080c63707e60ecc6fb8463026a3f8410d855927321d344968045026e041408082d9168a502c6958c6c925b48647958fb505b22d147348b7488c718dc6fb8463076637dc1f9861f180a46bc7f5892d1436268422d51af98ee59f45ba4c0598ee148c2a9805508b659f4ba64463843615642318a1b18d905f625e86370c3e05f460283c5081e25fc27b9825185d1a8e35182da980f4d6c3b14c0582fa04d40be863707e60ecc6038045082e029c0db84f7026e041493691af003a0d0c60289d904de036a603cc070c6e0fcc1d9941d177e472c3e38932980f05f431b83b30826070c60351af968a5072603cc7918da5f148d74bef8846060e30789ac82fb18dc0be840f078a174430f80e31bee43b40c1410d854604341504183897a30ba0bec6372626301c27b84bd0c3e09bc0be8417180a30ba0bec0e302fa12f430f816f17dd05f60e880af31ae0864ad38df7039a1d340be818302fe1184b94416f82de4af2231c1cd02fa060c2314c07a62618dc20984f7180a12f430f8c2e980b4dfc1ce81ed087a1d3c1ac4bef980a301c9b48beea62713dc9899773168a31dc57d9132a627148c27b84bd2ee62d148eb93129a5734aca47d2132271523604b8ad0a91711fcba95443963e4f6c59644b1896207fa184c3090ec550fe0b081671ddd4da632293691543083c550492d925a31929fdcf9f276a3e1a135c26b2d0940160228e81026d1fd66318c6f18d231b4638900518c1135626a87f5169d30be58c8c7518e630bc63553f9ae5a462a9f3c4732e8d37266e4914c9b33366418853e5aeea44ba9e7c4f31a4d00be76f802f1ead4e4e9c993d6a75f07cc9eb539ba75e4a828fad1f5091211bc81e538d932a255e4ab87fa9ec7518c0e5419d9ec612ca0b7c19d02dd4c6e7f4909508ee42728ffd1f523c611dc82051f5a08a479c23891f0a09f413c8ff847723e94c3e8f491ed08de478294fc6d72d1d40662449018a52716043c251cfa1ce3b2c8555181932a110a88bd11718ed0a7e1a2829ea2cb473c84b4e53805a26547294d019a0208ca7d5c1ed24a134ae63b97c51a55016e2a9805b0a393dee77f806b2f7906760ce819f1ef938fe097863b036137963a08faa8a5314a46f247f59ef631da2bbc7f50aed1bce3b886f293d745948c04139a53e27ac71f8138a4fb07b4acf4fdb8b0249f2772c03700823b927b4c1b1277d30f67b48c3d1fb54086251845ea033121480c4dcba042121c8b64af79b962bdc6c286491bc5230632288c0a4ab1ca471451fb9c021dac3ba8e02932b034c4ca51b3a33a4ed484c5049842663a20fec69903fa412428789f8a13f427c23990a6836306ec0d881fe9a5734ac6a58d9d16b546be8d0909d261e50428d1c1b1025e07fc046c08d0c7545a62e28d0104690dd618c8374a2c30d741b19198a2672d3c69189991a89445e26184dd16a143de8f491ed090a466a18bc31709ba42f2878d29531c5407e83c93b522c5401629686089cbb1a547f0435badbe594a178c2f106b530f62a185450a5a30f2178c2f1200a121472e500585e249548d74ef79dee5d0236fc74d0dbd0d6ec6a835b2366119c8fd4ff3a2d2407a7edd1e323e211cc8ce4c2f841e63a2514c293145130766178c1c9ed32efc9a792928dbf1d543ad86de9e5707447da95749e530d04a1f4ef7a6d619a202acd23180235246a1820700aa3da2774c2ed06413b6680282a29cbb11bc8d14e4b890a4272649ccd719460c6464949b3a1f60b8c8b043098c320c244d989fc9b4f25d42904d519aa2369c7f98fc083fb07cc0fe90489b9344bc23991449b2b25ec00d801d271930864e78c211b91362e9cd95c70b7135e62b681ff122e034c0164089a1d243c487b4085810a0222314c6290fd535a600a957093ef04144fb45b38b66348688488c29743445c6584b9fa8e22f625b0cef702ba4c6a180c30105a90ebe1d78e4b0036063a120c6a307a101ee03d824095cb327c64783191981088e33c82229427018c79346bd9ebe11cc7ab42238bf6088a2d1d1e508ea410a26cc4db09b22e821f2c21115c90ae679583bb2271088e1f282b9044609ec2fe8b132ee62e3427c905887cb0ae41f9827d016e023c111827b1b2a1e042fe86752e3a4f3c27c95f503865dcc5b28a1316890ae6111827b1b2a17f415c83e5148235e4bb984f90be61e0413e80e30cc649446f68ef503d6)) (q (ReplayFast.packedGroup 6 0x2fa4271987281e730bc10992f325ba00c406187710aca18f44b589672cee50cc4568075257621ac21b8051160226645ec9369013e1e9c3f98787027e4f7417080f32bf54f7631e972d04de23e45e852f38f6e22ccb0a8b0095df2bbc2fd8be895df135c9798ab914ab295426b8be094ab15d43ab875b04f22f6488c93db062a51c45e98aef14aa2fb29ecc27917b14bce3ba863d25e54f265e8865f17bd4eee4cc93af84f62f62573c74f0eb613b4573538dada261e413f5377a8fe01b29b4d36926d709ec5f4536984f22fb455c853d0ed6084c2be88b311a6126499bc26f17a14cc6271820f266e05b2989d6c905ae1a4c2dc53038a164c12603d439180d4b1e01e941727b124beb9a892ea57b24bc9b59376a54348546554d018b8a3402924c5c50b8e44e290ac27d2d62321a8ffd665165904f63f9813c813300ecb838098a307467c8c783fb2339460620098f0941f172c507501da58e47aa79bc4871e6d27864f0988c89571554a424155895605527ecd4cd1fb23f027eec5f11915068e1028097034534968c08b55041a34926dfc0ad2741073e10b81cf025a04bc6df4dbb9b7651d47ee4dbba03a3ebc0cd9182973736ec2728b9aa1231d0c84851fbada24cc2059c0ad016547d6bbf95731b31357e1d28d5e8167085c05943b1875a13b41d851b3aefe17442d295731b8546be4ea85e38e7e5ad205dc5e30175468e8fa91fe82ab01640aa5181841e08545a3511997ce4a5c5ec482daf1e20b41de509fa23232b2800d6b71955357e31d9716819b0334067900131291c7634b871d0ec52e3ea7b8cae96bf0d7c02896588293357c5c7814916bd420e6a38d490c4e34d26dfc1c51b7e06c2840c46508f6479a6f5cdeb213e4202808c73f0de1403e80790109fb33f648414deba91642025cecb9d1bd545ae806912f08ea45124a8c95124d944cebe28c78a06740cc29d853917d9443ec798bbea1ef338c6528cdb129a2f8281dd661057540e61e597a2a06733dc2a38be6a03f174cc0d4d9982d2366280bc2ab1b85402666e92971949323e2e194fa96f32de48c44609991e32d463f8cb70c1232e27f6c97309750c362b9830c9fd70edc8184f41a97a0dca79bc4012a213cae01b95469df309b49e6970a9afb35f48b547918b861e42767c271221138fe3aa874b1d9d33fe17f8cff2cf11ffe30387fe8a33524c7d2825d0e2e1462186c30d0b7102862de80a0899b331c6668cb1199613346614137a8e604da52bc64525e1246e48d8a5695db246c71f820b15d9394e101942c947f4b4c51f92a09c7f246c52b8b8296cf1b2c5b34e1b97ce33dc18d8c969bfb10041fb90389bd73d0479b83ff1db5373e1f985629b8b0e748764a57842637121a9d041221e46741a991f0853f0a7c52b45339bd614cc6f04dcd98be2f4462488b518b136e66b496a096c72b4455c8ac515ba2b6cb6e8aa293f71b844fd4b09ab722c220bfcb6316f5044e0bf81129b3b1674a788da69b0f24d41e64d7fb12e0aea53ec26d14fa289a6b3c7a3001601a24c4d03b07a114de024974e8a5b14dc29685431bf9024e049805d13112c6e1e28fec94d72c6c535443b8e4e10ea087c45f021d2dd61718d9c96e315d48fd425581a2095222bc14d08ad09ae30a826a902320440714b0780364022124c73f04910b2619e82c894df1d9cb194a2f868a2c1a4a0cd67316522ee3218a2e8d67085c81944598b42116224dc643093519063ad8ef88c7f13845b8443b8b7a1aca14ec75f0875043e087829c837718fc32088ba826f33dc676853517cd040631b8101070604dcba7810116ea18dc09b841d01c625046fb81ba928304042e88b750c6e04dcb65841d03a204b41c1827f2ae6289a09bc6370202103c20e85d116ea04dc4a08135136705bc5e94941ad9648543fd861f2b9626ca080cb75026e18dc071810105760acc0828941068637dc6bf8417274201140d68a6e928304dc08082bb0c6e038c13f834912824e849e481b7035a15b41e649418c6e04dc5ba81011282572c6dc49418846183c13f82bb0566038cac585c90bde361cb659699052a55f4bcd826d03e625026dccb750c6e108c30782b301c636e434e8d869b732dd431b813707e60bc437c91649b0f17244e043a18cbe06f61d08e52820318dc09b810125b20fcc1d984d52491040609b8b750c6e361c20b8db90b0a5e142c381010e9a1d2c6b48df703d207ac0de84b69b73135463b90f72265361e5ba86371aff108c6b8c60f200d342687b9164985f138c58041bbaf5a08649ee874d03763c925d1cba31b9a26646e74bef9afe3624c748d8696eb2dd409b863708324b641f983b31a1129be10c8343079a1724537856d271a24d25bac1370c6e1064209827f24862dd415d8c2f2f0a4efc6fb83cd0b92401c49a957317dd30be09b863708322dd413f8c2f0799342637c9248985f17246fb8785200e5de4ab98db917df5dcc2da93af1e492dd631b84190a4604dc30f8b752f0a154c080977318ee01545e98c6116325b7463c4b758c6e104c13f92430c3e26ce26a8c2e862f0c5c6b841bbaf3e2574a2d80a708c504de4298637026e06ec97c827f1a120d244d993a1057526ce6fb81bb09da18dc09b92f904fe34244d98bef07e60ecc15d8f25180a3f849198b7497df09fc1a48f33180a4e845f749b38c6e04dc0dd92f904fe) (q (ReplayFast.packedGroup 6 0x9e40b8427581e62f9c5f684e117b24464a3883150632141a0b8c0f317ce2fb43b5857f117220e445987b709c2083c55c8063069e09bc08c8bd9223251c432383150a0e447208cc76b0cf604640b841e383c62fac079827d15722f9c5f6876b041e17e45ed857f00c622cc3db827d157209cc1a741e384f607765ec82e301e62f9c27193da82b322cc0f09370823307840ee81e302b103ce0798ab904f209d2079c27526d603cc5ed806302322f8c267827525f20c541e08bd10182082c1df86a1028a039c3d887b30f720e4446e88d717be2fb424c8bdd284e2f84a2f8be481e709d41df80f330f210de3c1834322fd0be617c92ee84eb0efc35083c117a204645f1814517b211045f584371572127413a851117b6018ca1d87cb0f6e226a288c11917c60efc3508bd90882259a24ec11917c60efc350844117d610dc55c820d07822f44a388bd30bfe2f6c5f6849d0eda0d4432383150a0f22045eb449d80c620dc3dc889a8883083426886cb05c649a221bc27d17d204645f196d117b62f4c1e08bd101e610dca3886d928b611045ef81450eee133c06488ba88831df44f883472da211049c3981d0a2225ec4408303322d0efe08c8be3077e2fac5f083c117a22dd45ec827b17d219143c3444384f22e7a1dfc3bf157209f45f4877d07822f44079896904f22f64106844328e227c45f68f1117ae0c644974443877e2ae413c8bd9086f08341e08bd104fa2fa43228026877f17fc5f083c117a204645f18bdb077e2f7c03180c104161df4262814501ce1ed43e4885702d60f0c5f080f306de122c23a8bdd284e3b1c9ff91e6885f03043228982878304645f1826f17b20f045ba8be08783259c1378bd9069203cc4b483c105c651c45f58bd30db21df4b4f87630d46186400c43c182322f8c5ed84cf04e22ae41378bd9028a50ec3e488330d5609cc5f4427582322f8c2628be0823304645f582750bfe2f6a13ac11917d609d4c178ab886e30ea4b69427584ea2fa408c8beb09de1b5c3be80f300c6567c96c8585122a07b40f78bd90a46111c3b183710e1614345ef8be50ff60f3c282889d1072638cbb9947086e34d741b5838f2da651c213ac11917d625a4079827d157213bc36b877d2b3e4b642c2891503de2f6429184470ec61c2c2868be5093a2f5c0bd8507113a2fb441c8646823304645ed82750bfa2fa216cc4ed073a4b7c7d5844284eb0b645ea86cd04ea2f6417198e3106623a45f68bf917c10b6613a8bd905c6638c41b8871041a04645ed84ed0dc6596cbb4815324be0e3c5ef95b11572355c5f682cb17ba154cb8a82d88597190c165427582325fec5ed4119823209d455c813f17b24dac322933684eb139413e8be90c8a2f4413b827517b109de17190f0823309dc55c827d02322fa213bc063041604fc5ec977317aa17c44288be90f9609dc3db834f8d8a2f4209fc20b00c613943b982e32f6e4de2079c13f17b603cc5f5834f17d209f43298ab917be2c04031820b25ba1ed43e4888910a259545ea977317c50d3e580834f157203cc5f5863d027e2f6cbc788d70f72018c105898325ba03049e4434f81e62fac31e8b01023309e45ec820d05c6009a079c34f01e62f9c09f8761160210dc277892717c2046410f837117be5d7c8fd93a123ae2f4c15b845f16c10dc608c8b0101e62f9c21b84ef17c6051425e834f17d204fc5ed863d12d217d413c8bd90eee08340139471117603245e98bd12d3e232208ccb0101e62f9c21b84ef17c6051425e813f17b62ae4031820b02322f7c090c0c325ba0e443d8411996022ae4105813f17b6018c0798be7086e13bc5f181450ad22f8425e834f17d218f44b4865f0cae2f441a080c101ce1ed43d887b90f92215c95d879711ae05ac1e183c104ca092c03c86690032046409083710c0e19fc217443796020d3c5f480f317ce04fc5ed84371572018c4b5865f17a25eec32a496b95722fa45ef93590cab4b645ec443781e62f9c3a79482869f03cc5f3813f17b618f413e86530caa2ae45ef8bd101862c04031820b25ba1ec44358a4d086e2f8c1c784ef00d607acacf40f38aea03cc580413f8e9e2c04079896717c204fc55c948309da30bc5f1413f869e2fa44b38b0101e604fc5ef863d018625ac5f184ed15ce4b641c78bd9133a10da4b5cb0101e6259c1a7896b17d1193e061820b05c6424c21ad759106e1ee4438843501c90d3e5f0827d160203cc32789670eb6137452a8aef17ba02dc1a78bed0d524bcc5f184ed2ce247b40f58a87096e142ca3352f396ea4eba577cb0101e629542a9834f97ca2c040798a550a46259c26e865517a20d0409f8bdf0ad618f45f687670d521c341a78bd9044259c45f186cb089252ba1a7cbed04fa2ae410586550c9e1d5c1a582e324d20d3c3668315063244745ea8bd7051a575a52ac967160203cc3a794870b0a2f642768b7517c5259e2ff8bea827f1e9c4b340f397ce03cc5778bea81e72f9c07993bb17d103ce2718a5515725eac459813f0f6e03cc9f94967885a259c5f392f3027e2ae452a8b00a5e72fac5808aef95de2f824b3cb010ca62fa45f1896712d62faa617cb7527b125ae31e8be116ea1e1a4b3c6530cbe4e323d3c39d15cd1e1e36585690ede2f64a43852317c22f4c97c8315064e2fb45eb86a90e1e529ca11413f96022f7c32f8bd10ca6) (ReplayFast.packedGroup 6 0x48046ed949c96cb128cc244929a57224a20fac08f03ea2d924e1c15d138536ee4ca843e8f5f128c3d74d8189925bd23d7d3110046604a007c7c50f5e048c007805d0135359e10c81c8960361f4477964490b72c0442d848908e247e25cec2071d991e463c883648ae33fac777435f86be15c25b4cb691fd200cc78049ff9f422e740ae8d6e888b44244ff8fa92dc211143b14d2ba8c21b5c85c4d1f8c8a099239bc737202130be20d95f4984316f44b588b697db485c4248013002a4c9a5f5c5c11ced1ffe2e087fe87371f9c3f6878911960e6c2cb926097d300fc45b94c51ace1fba5ecd4c50016525258dc15d024525ae3f688cb0fde00fc3418ed312cd24ee13e946488b316bc22c47f98ff22f621b1c02512d508ae1b1822a83ab17040ea46618c2a1982327c1f5127514c6116864e84eb14c413a4aed8b9a2c6a1bcc53906f111163ad844492372bb42ba891a97cf082472942558cb2095250ec27d0bc902c602280b1036e07d450e4be59b02158a539c60d14e52c1e0098b0685930bd41644a29845e28a24b8cf231d41168e20285a28b6f085c4b844598b6e1162231c16908c52f8e33c8f7a97c317849f74bdf83ea4e825eec27d0bca15cc3194bdb87be1ce25ecc6d912b90de610784d706f11d2619f87670d9a1d225ebc049244d27062fb89c09553080c102820715512f565e3914697a75ed4bb145e58c2226b20c7c32d031d0eb625b84b50bca0eb25e8c0f3206634ac6714ba38ba2347a5cfc0e725ee0b325b4c035007e3bba324c213276619225b0cc2118392d0696c827e9603216c8274aef856e06aca744ae7876e3b2c71088e283ab0ffc03a92af03aa18141ff82390a6a4e2a55cc5c92a6a18020b7c16f01e529760f981ed03950eae9e683ab1df129368d88f6d076e471a115c22b2a7d1d86016856d0c7656fc2204759829e0b5211dc23b291e456a11dc23b22a211cc89a423ba42611bc89841f5811e29343b0823b03ea53243ac83431d3e0d1474682b31cd129560e1841b2ddd29363b08a4d240e2972526c1fb0ea607bc3af92071d6a49449be92eb178d1d8672d83470686172c3b092070e0a3a5472b85c7149a037413e8a55076656145898e0c94ab07ec3a981ef0ebe180427c84fd0bc2162c74484ba949b1d8490389298446530a3b0ceb50ea61d842fd85ff2986520c8b847618ec21d4c52689293065293675a875303de49445e3452fa27a44a48928725224d1496292852f19ed0c863b48777064128ce2e4977f14121802338c7610e9e1d6c3388f7484d710f4135843e944340c423b91c094131c1c37f8f74821f008ca24810e8cc309a433044b189621d8a4f8c2b518ed14ae54788730a562da245dc2a91175267672a8176930b00eca90497b8406081c58f433b867e0cec63e449d98ee31cc24e8c6e92d716e44648254810b2d0404249698efe64724b3c6832b31240e19e85310e22159c481466f828a080c2988275023e19ba49dc1c32741249e95787ef0f5a1f9c91b803b0c0a01d41ed809f09fe55fa489ca871cd6182c48995308f4f170401d87a70fd608d248ac2b3008a070cb9f49138b9e18e42d546df8dbe12ca45dc105045e28ec0dc922884a3008c0098251144d226e2458a209117172caa548718e521aba42bc5c52ab521460e194869023173424fc3c7303501c644581e700e2127a400c9130f97107ca0247b5883218da3d3c07310021ea446294cf013e0c6c317478784fa4a82385cc6118ce31e46398ac328f22c62371c70f063662aa33dc705306519a65938c7705c6348a32ac99526fd193e46497108c930394c7d8aec8c8f1dcc37845f9a0d60fdc83a458d8b82413228fcf6303a10fee82a8dfd20560fec81145118752390a11cc03b2a0a08e2283c6430c9d127658c820f210a127463a86e723962c641378c4509c661cc519449d8aea09ec6398b1904fa2b0c9bb8c64888b07e42224457a91a331222acfd91f75110ea8891aa888312e425a874d0eaa147c501418f864e063a1e0c2b7066d0efe7e582f0872304bc02543878c922e8a1a7c1d11b7603ca16cc7a705b109d60ba936283bb070c7fc417187660fcc25e96a522e21df40b881dd290602da0eec27503ba05c41d996a522e245d425e877d0dae0ecc1f998a92b3e603c96c891503d607bc0358387069e1d8c2868560869f0ecc1f995c1003609fc940865900424a9a13ac17107e609f405b8663102207741d996a522e245d425e877d0dae0ecc1f9959f2fae24540f581ef0ac2142c03584550a1a0e1c3b18955254d07760b880f307665a948b8877d22ea1b5c25e83f3305e077426d8aa304ea194c2c681ed03de5f5c48a98210ec614542b042759666025c1028b2f250a24ec58f826f162d07760b883b32d4a45c48ba80f3097a2c9c10180f3305e2b4404b83f30efa1b5c0ee845704ea194c2c681ed03de245450487fa84eb338c04b8cdf250a24ec65281e384de314a0eec5612b5e43da0b8c3b32d4a64b48b840f3960205c45ed896701e62f9c0f18be903ba2ae4b0a88b91072424c5ec84e304de61cc5e841dd84f209d40ee8bea84eb078c5f48bed01e62f9c107827517ba2614322827117a109d613c8bd917da03cc5f3896917c2135ca2993db223a0c64221902717ad05c65e980f317ce2fb43b581e317d215fc45c883902e22f6413a98e282e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2174239892b1d5e3acc33c8ec11d763a9a760cdf729813aee1db8e169d6b076c7184eaf9d5624740ed8eaf1d913ac62b5856910be48dc3c6883d25c60e52757ce311d2e3adc2e1847f10b93aae6b88eac9d4324746b881db15ea3b2274cc5670aca0ff4bf04dd782c222442754dd59086066cc084af59c623ab474b85c30916217248ecd7103b63b242e88e311d5a2474a638ebc923b159c2b283fd2fc6218c452981b1c921224bf048418ace159448e8403090a210242ec3f92fc62174a524af39c623af42018e96948f3a5470b496b8b8a25aa3a2c4ef0efa0c2a0edcec903b619e43a249bf9d1239223a2c63707e6105c20f841d1cca3ab474b8ebd07ba121491b883d03cb28ac72c41dba89609cc30f808f143a291c0ed80810c224cd44df84170041076e3a2856b03b6079439e856515ea4bec6eb4a47a8962874047861f0e8a15ac2b381db03ca1cf474c8637082e490c5238af325f6375274cc2732895291ebda871b143a4e04b958a469d2b15ac2b48051076e0e52746c3f72fc93a0e2b385650e56067cc034e7d8ad639ee1ec980310cd090e15f82429cef018c5ae93b902d5111622290b69ce318645004e6d80e63d326fed5ff18e9278e4f18dfc9cd7419c20290749cc7423484441cd83020ca40e64e5da9de088a72dc1c525f1395e2b68e789cab09c462949c381f2270a641cc8305ba2c9a729c769274d393e2769482973b1dccc1c8b9c9a4717049c48234949703cc5898e4f149654347d3485b9a46216cbaa90448cbb09fc32e826c9c9f393c8ac819b2029393e525938b0c0e3ff26a3c6a304fd31f66568b1f195617c463e4d2390b6413c822846f208d2b865708d471a464ea469c41a182b605740d044459f221014864411b82361112723c11b271d282608d8a088ec3046c3b044b1823612c2042c11b010928ce08d8a3283bb046c0ee49138236244a220c11b08811b7e08d86de9b7f046c6df4c078236301a4ebc11b13ad073e08d81ce93c3046c4f04e4582363fe238ec11b0e3938fe08d8fe48613046c18441fd823607f2717c11b1cb9388608d8f689c3b046c7ed41b1823606c209cc11b027125c608d897093ef046c4fb4b6b82362daa70ac11b27fd365608d8d949c27046c8bf43af82360eba542c11b150935e608d8d789c1b046c9a44e0982363a826fec11b249d29ce08d8a7297cb046c5f24de382364f8a6edc11b2759368e08d8e089b2f046c9994a9d82362a722dbc11b0b6d362608d8e3e8367046c0d94d5582364ad2309c11b0c25302608d8c089507046c54145ad823616b248bc11b122d15b608d856c8b57046c2d54a0d82362832505c11b1415280e08d8a029403046c50049fd823627f24fcc11b13f127d608d89f48d2b046c34a49f3823627ca4f4c11b13d1279e08d89e693cb046c4f2469782361a5a4eec11b13b9276608d89d88ec7046c3b141ff823607fa6a7c11b035a43840db856c9a6b338c59984d719ed1926061864898635c34a1f93ea925b172c496958f0bfe60cc71986bf010256ac12d932d04e25bfa496c11b045a24b49d68701003227cc1349590925b046cc19868f0d1a24b44f28a0e925b60cc35f85cb1c6624b4618421d843e08743c24c31823656acb5c932d03d207cc7fc8d7e925b0eccc1986bf1c660204ad5825b265a0c9cb4f8271016e0fcc4964bed9bc637bc6c4894d186126de88d912320ca3c844db912097d30ab49144959890e25625d4cfcb02365b5434a4b8f82363b74011948096bb082c9e144358422190c06184350d55287e9198a1f169703cc4edce99171d1d56a1f970c8def1d544ed42d18d9a2d2c16886f69697080cb274b1ba122368a584c13520352aee0c88135157661bc35f904495772d2c08f8d348f57005414b87aa92af046c98c439f873e255a554c47f09024112535c11b2761291680b833493bf46048e883f523dd26ee52289bb07720ed479649bba2be0eec797426ba89e4424135441188225ff24acc485208924a61db8d9691d7170c57348c18e0a283a3afcb5b063a2c0a329c65317c2633239bc68308ee03e4736472f8e6e1cba180c1f10601115e105936728750e2622b80f286930d044604345868a3554593434587122ed2144d5952e5907ee3f688cb12cd07d6c0d85a1298107bea078958823707ec95c811a83ab17145f4411b9cae1d7c2e081ef03ea0a24494803b255e1fbc3e187ad11d653b41f98345069207540cd811b1d05075672781d51c89046e2e08e5b03363874757804f02ba08dc08d8b26869300ec04f8239001a39ec7228b1b1c250d161f983450692547475d8e62925307ec717428983f638bc47582891cf923ae0f7937d03e90a2672b875f03de07d470a8e4705123aac20694ec8513170472d804f2a524abc3f787ad0fce202c3f9807507fe08dcc2b828901f239c4a758eb08ebf353c76041fb83ea17340f7958e82ff29ac0bf8ba883df07d40fd83cb1d6a1d7c1e384b903dd1d4e2e0949683df26ec3a981f503de0f2c928480f95522aec58446f3881a2fb2317c6cd0de50d0e2e3803d046a1fbc4228905080a1fac46287ad0fce1ff4b0d8343101d165e1f98636868f03dc09141f583ea24a21a1c2050c5d0a2672d804f068e0d0c15f943d047e16542cb864b25060a2400688eb13be018c9788b5c8c5f101493c95dd299e203c31785470ed2) (ReplayFast.packedGroup 6 0x392409d869129823a9c1b68af31d7639640078e310ad615a42e38979258e20f400497ea80733af4007836d15e600a47248e31027600e423c846d1d6e3acc348933d1cb20abc7418e8e8073003c1b68ebd15e600a47248e310276159c2b28905108622942a6847b0322445474740299c62003c01e85670aca0794761840500523af42438dd51d2100a609d80391d66003c2e58029090238dc75b40298276172c01c8eb31c62003c0f28ec3080a16fc348856b0ace2174756988d2a5e142c014810b257e36dc1f089730b7219ec2f084b883cb04ec01c8eb30d22003c71885690aca0ff40f295311d5a1b9c38283f92fc63adc73f88630902375a1fec13b0b9e00e47598e31001e0db45798ebd0336101ca7841e58826183caea8023311900e6718800f027611d4bef8879109621844518843120a3b0c01c81e507f23ab43078a868073159c2b283f32fc63ab420997e11d79003e09d8e970ba6003c1d98e3107fa0e1409d901f07e610347248ebd033600e4203c13b0ace15a42b286e70e0a3adc73f847d02c21534275888f114100e609d85d30ace159401c854d08e2101a01cc13b0ba6227c43a8039080f53c475943fd801e0ecc74b8e3107fa04ec80f8e491d5a3b0ca63867911823af475b847d0ced0ff639e8e30874725544ee418bad9616ac689403988e25f7a00bc6df112e38ca007c6951c6204ec74b8e49001e005c75e819b007260d47188ebd033600e409d856b0ace15a41d183fd1852309c276818a87fb38c475e819b0276159c2b482d92a1e307c61b8ead080e062c76198452f9a1e521d1c19b0aca2c3c70b815f07963ada01cc13b0ba615ac2b385690aca00e41c183fd1856262c61d8c3907be0e8ca0c43fd9d7a04ec2e9856b0ad25e94a788eb308e2309416c8c2c807315ac2b38565182e306ca138c18802f005c1f9840d08323ab476197e31cf6219a00bc13b0ba639242b5922d29de60d400a80171d6e385c0af97e91d661a4437995551b8a158ca78982f161a2ab2007c13b0ba639242b58565001e00e491694ef306a005400b8eb71c2e057cbf48eb30d221bccc4f9555308e37145d340398276174c2b585670ad215946d7840d0aae15641c18a891ba637c4c05865528ae3712007c54f032238c4724803902763af40e882ab06563964739822501ee0ff4420884f09ce103c4338ead06c201d40078e16909f38c47618427255e3e943f795571cc921062b585690aca33246618cb105b2331a1fec3fd080e3ab45d18ec28a9f06447188e490276210475b884f1d7a153c1e598348a9f0fcc2a7889f115248dc3f884e7156a3b0a2a7c13b0ace15942a684710a9d213e09d94ef1b5e10342ab83c5150215642b585670ad215946e998251be12106724813b1c2e5fa42a746959c6204ec34a87159d2e0f1c80f46959d4e3a5c09d933f07e601242b392071d6e385c0ed884f109a212c452886109ce5f8c7618ead081a3af423d8e8f055e1a540c88bd717d23acc73984652a2d1a5609d85670aca1534232854f95023aca23dc5670aca067c395854e87bb1a2c07f98e487032184bf241db8ad615a4bea413b82763b2471883dd03b611ec75983811d2e122c4df447b88e611dc74b8a551c91076e0ed8e9707030f7409d8e310836011c5d641db87ba3b240ed8ec30b7a04ec71885671cb2010c38a8eb308f60e0441e92371d1a3ab420a869488f71c5475983f71d5a142ca5085af262a392445b87ef108a210423d83f71d5a52842d783f31c8121061fb8ead07e6142c961887d0f5e3adcab48e168e2b010c5f5921e88f706440e181c71c923a3c39387151ce61a7408895c3305a36f41fb8eac87bb3b240ed8ec31d7a0f7423d8e9708025fd42a5c8a51086079223dc13b1c623af41ee81db1d863b242e68047109215bc1f997db1d590f76764848508f6122474b8eb7240e39220fac1c117bd04ee0ed8ec91d8604ec75e8e59080e07d47248489033628e445b41f587ba3adc39288411d2e152c759891d1d4e0f140fa43dd88f660141ee491d8e4a210474b856b0ad2481c75b847b07ba227c9be878907665f5470b413b9d92076c761854b1d66247475b8e5915ea3a5c202813b1c92041c73e8ead2622128c7538ebb28212bd62a58eb30de639f4756413b8a963acc48e8eb70b7a023c2b385690aca0db4202926709162bd441e88430a1660b43c4880b11963764c0c8de11ce6128c16c95e5295a3a9c6d2813b175d247672c891d1d2e11fc01e85bd080a0e04c018846923b152c75986f30e7b2474756454b8e7a3a5c48e8ead0a963af44958eb708d2487c74cc87f1cf71fc455ad2af1cb1152e203854a92571034a77491d8ad639ec72c473d807a247234ac50b1b6d04ee39e86950275247620297ec8d2b15ac2b48ab48cef01d42b5856707fa5f7474c43dd880e5fd20edcec903b624741ee8e970b860ecc718803d12564d547568eb30c1e17244d68671244217a433b86950b710f7648e83cb07b9139e1f9840f2fc63ab21eec91d03b63b242b385651c623adc1ee83f3081e10641c18ead1d7a5f8c23d88631096229490f8e990a9a3accbf98e4887bb3adc2e8891d1d922e8c7568ea107ba1bb473f43dd876615a42b284e7111a48dc1ee8ed11cc93a86241956b1c9138be34a8e2f262a12942868762923b247474b8ea11c923aac75a8ec90b86)) (q (ReplayFast.packedGroup 6 0x121c2f985eb0bfa07dc33c85fb04fa038c33197d7070a563c91a842707c2004c28b89e50b1e354c8f58f59212e180cab045918b8a52522b3c5c1116e1c94314448787e6121a288c5f920cd0f9656d8ac500522b5a0fbc1f704450bf601a969483ef17cc2fd85fd0bd609f407186750cfa397491a801505fa0f9470981f6897745ec83c8fad124e45ca1f2d39909f90bf65018e09094a159a0fbc5fd07ca17ec28884bb0be617f40fb9235002a3974206867d0cea09ec90384bd0bf619e42f5827d01c60bf46c9864114ea06ac88e8b45223d0bf64fe859083ef0f9433e86750be617ec2fe85eb04fa038c0fb82fd0a23144427c42fd85fa12ee2fd85fd09f10bf617e83f304fa038c2f585fd0be619d433e81f707ca09cc13d9207097a17ec33c86630b264e642c58e1303d207acbd19235084e00440098015221239e428b859109763fb452486c70c064f5c18a8b1310da03cc52585471ab9164e2fe98268b1f2c4c2c792e087cb17cc2fe958f07c9163e5898b791426510a1f2c58f097a481c13d86750cfa09cc17e83e18be617ec33c85eb04fa038c21383e1221216e40078697276e0adc2c981d118c231dc88e8ac307ca31922c9c27d01c60cc437b95e28b230adc19c89f118da31840798c7911e631922c7c67d0cea09ec90385f30bf617f42f5827d01c639742068653319a5dcc25484fd1b26384c3b1939916960cd480d869b2d2107deace81f68a6b00fc29a45899ebe1c947ae41f792e2382450187bd094a07da29ac8b70fde1f0c3f388751c52114429a92628ad74474a2c8e688ad3277c8c1456792ea1d8a2b2d0732a2244d22a7c5c32eb5152e34982ab0d8113a64fd836289cf00d469144afa3ca426c8a59043233e04ac7ae448785fa088a0d0c0e303410bde13082f711910686328827e8007000c0d0434980060d2223dc0030e9111e60018b0080e3000c038447180063ca2164c003059111b6001930688a7000c9f4444d800629ba225c00323bd101e001923a87fb000c45f43f780065b121eec003294d0f5600187e083cf000c0f343b580061e5a1d1c0030fbd0e5600189068727000c45e43818bfe45c21bfc6f920110bf62fe94ec83cb19e455c419f820213f20a8d5350b925ef431c8a0082770ce488e813b2032372a09dc339223a3fca085d647067102c637c9146812f025c079402995462b7436682e1041e3d2c568400f8b9627cc2dc400599822b740318b328007003c001802920723a5a001c0051d6e0db400183c90276172c2f087050446180201cc0f1298900a675b80059cb2385c002803909020eec0af802880733a5c002800f027615a42b294f90ba6011c75e847d00720ecc70b815f09d2223442494f50ade48dc1f98ec32fca3ab2002ce49000a000c38a813a8007000c7534005897a000c007813b000a1a4472480451fc202c40a8810b13ea067c2578e8b038238e2085c00f02761a447f0810b01c6041c022802d2a4e05447448e390b12353c3a6968e833f003c09d86911fc20114001856b0106020417e89f5095e3a247378ea91cc23a941fa886482a3086c71c40b1801e01140a880b1036e38e20a8c00f02761a447f0810b01c6041c022800300fa00b402b8ea68163003c09d86911fc2042c0a881f100fe02c20a8c00f02761a447f080030aca07fc2578e891d5211e466e410b820e011471c932f035a06dc051895302a207fa002ce17000a059c73f4005833e396402180051d6500a62b48565107e488a002c5690aca119c27485670ad2223444888751086112c2c9837e8007079400180051d85000e1f9810b0052003c2b585670ad2107c20b8e971d6e3af475683b508f2000c2c8858f07aa21ec1c940038ad6159c2b480031d620e5400483d683cb001476181db8cf218da002c1e5021600a4002813b1d2e3adc7598e170b7e076c3488e951d5a1e2441e88e32bb210047248e051d79079608580291d763a741dc8e1083b715ac2b485bf07ee3a340019237072a20f4b12410b8276172c09d80051c6e3aca014c029007304ec2e9958f001d00a61d9800f008e04ec2e98e1703b653d4916856f109a3b0c1f983811d5900160078005008e04ec9e580291c2e0ecc42f878d03b500160028e96805304ec00794f91d7a174c2b594f50ade3b0cab78eac800b15ac2b385690072119c1da810b089a112c0028028821715ac2b4887710961e344218393072a163c9714039821611b423a81e500720f720f2ce49001e04ec7398ebd055a532a085c10b107a1e24523410b8276159c2b480392fbe0f74226844b000a164c33f837f076e3adc7038e0b055a4cf201cc8770f1a291a014c00b0b2649fc1ca400f827600a4724800f1ce61a4c15689ae801f38c40078ec30e7a003c761813b0052392401c8e311c1e3acc74c83dc801f042c0078eb2833f0eec70b410b805200e408581690276173c7248691295653c428683a2801f00a409d8e492af639cc00785670ad203fc345845310fe1fc4aa48e58821704ec4918e48807300a4724800f06da04ec2b3856915e600e4761810b033e3a3c15781e51cb23acc515883d10ea112c33f8e3a833f042c75e800f06da2bcc71885670aca067c2a5854c83cb1a440f2410b80723b0c75e80291c92003c09d846d1d661a4408581e5855e38ea085ce8f1d7a38c40cf800f08da3acc23c8eb70052) (q (ReplayFast.packedGroup 6 0x1092352c0f7057e1a9218bc317223d1b6ea2d894e8bfb312462f83191895164e1788fc910b50f0e0318b5d0f760f0a29acccb159a32c4627842f19990ffe141813484730ffc11c446f88de14d2267c4c50b250486267812086bf089c1af44598db6116228cc7770a310bf62f085fc8087010c17e47ab80461eaa10ec27d0439198633a866093a730242dc49c58b5629624dfc025160d26ce0088d5e935f60dc6ce460b8c1629ca337c4c50cdd073e0e795e8861b05a41864631955235621d0c63107411a6e360869b1401262e14682d48ccf40348a693e520d9152604b80f315ba2b645608ac70a92189c3b486450cce528a4b9c097158525c619392f8924f189c2a1891da5825cda22bc06314f6078422b490794620c749fa87ce812b0254901490380a25262480d2e521bd23f61e58c3091f7393404d48f389da01520e8c1d1136523866508ccd198e33145ba8b2282df07440b748c9b1ae2714905438b871650e2460c5c50b8247ca45fc6271ca522f69fc90b691530ecc7a048a58c8a4912451c7670d52274a29fc53f18823072450c90d2536360a44fcadd1666330467d8fdd19f9162e3c182212676162a09cd6fd02711b563be85f513ba1b5244ec8591819225e5b69051205a120c8da489191c24512447c675001d2236ae693bf1409222eb8c80e31b75119e2338e3d1dfa00c47c4487f8aba108a43dd461253e421a43cc679280121de108885e90db378c38448678db225b2432c3c916c9026e06e8e6d0135218e27f94fe8c735a4431c4861815e012a3b9c7730ede32aa42fc76d12026462424d785109121768998c6c909f44a489291210a6a4192426cd7f0d7d07ee0fd88b690370aaca8a400782ce1bb415f82e91036208440587a3000e53ca425c5c50dda52c442b47dfa98216a43ef94bf00ae3882421c7050796167432848418bc21f7a41fc5e1036d20765358d12803f004400f801d2de228ea218c043086114a62948de8902717240db48098c8a312a3fdc6430c8a31423f0d62f28391f7e1e49618837306bc0dc81fe8d7313bc35c47bd80863b923cbc041007e58023c6c5a70b3e06da3c0d66916111de697b8b5c8ec331146398ac330e631d23a4d2fd13cd1cf65978aa3162e61cc596472f9402279c0db4601ac7e317228cc7730eda380a28ac3410c8a101a1f7c3ef2216145428c92888b0f51ac45b456fa1c2072a295c76f120514961d1889c8a375f148a643c5878a53b2273c2a92bed015630f867903b64b64bc284e72906355cb68821f0e9a148c20c841f0aa60f34a2385ef1d7237dc68984b7262a1184b8a810b056a4474a09805489cf076cbc292d90cf21724ab986332ef2183c27384190aa609fc208924301aa17fc0f981ed03f2361c689925102021d3419a9057096d139e33c85c90c6655cc96c8587096707b4208c5b504fd0dfe292881d19b906de0fb86008213621408497a30796173493294e7015a02942b783c7008e36fc07680eb1aae09e415b822f1b4600b46af89632e2e2f1c22f81f123d2146c42d8c330a56451a084c109036e1734bd185ff1afd06de2e697a3078e0f2c08485ff03ee04040db94e707e6038c023837f22ee47ac84b843b23d906dea7383f324ca15bc0718411036e45dc8f491eb212e47348f687291eb2181427341b7a4ca011c0db8e3908d342048f1846923e1104615a885b02225c5434e845f270250bc153437fae9e06de93294e70ade011c2f581b7025a06b405387608213038cbd183cb008e173461793f1082204241bf92532fb21cbc96c85ff0bde1ef409b91e92eba0f2c1e385cd2e2a2f1c32084b28e5f494c9f88715144e1d5c74f833514520ada1bfc047065a30bcbd183cb038210449f880e30b9a17bc2ff87bd056e30bcae581c1062a5c5442d837e821330bcbd183cb078e008c7408d692b365e1419685ff056e052c0848111096a216c5e38345228d1c560fb827e8823011c208465d814a020403e865c8def45ec39291788d833c4450043a98752258a352c7f310163864a1e469590265f4a345cb6716de1b445de46778e965732332c213173d19567be9025080a410a11cc5c10471194ea6287ef00161de21cac809072919460fb888a839b08640e64639826a4112287c50f13f118a637d8613001d119e01e803700863b5a182c30508ce2c2a2fec3c9111517ee66a8b2505c6328a2fcc21104162c7a2f9d1ef0e4e47c22f5d3432f0a2f1a2d5d1e123da11dc81f4593828a59720bcca9b166e2ce2090c1450416018c09040d78ff6035c0bc458f8ed2163c474872f0de223f43a186648b1f1da446888fb30a5145e22f977303a5119e08f8b48853b0a7491c8f3b09023d82182c11f17f90a767758ef308ce3bc2045d2430756022c6038fa5060a0a7226cc60506c208d469186a50fcd121e7388018859b593416643e1995224bc62c43ad99e64a5c6554385815e029c3d5802c84e73b7c1dc8fc2805300a456241f783ee17f49be822283ef121c2f985fd03ee17ec13e80e304e651845c683850f0249442c281eb03da154c1118675246a10345b58011002a1fec2d7846107590e166cd84d9173509ce13982230bfa271433e867504f6121c2f985eb03ee19e42fd827d01c60e1491a840d00260f8430185b931861a5c9db8b1321ba45521f0c66323d63b8484b42738cfa19d413d822304e6) (ReplayFast.packedGroup 6 0x47c2628203028a03a40b687cd11da2fe467d40e9965e337c0d48ce716ea32ac13a8ccb00da1514101819101d24be456c8315064e27d467d88a3193103a659782e3092501b6079806d19f203a44fd8caa81d309d46658cfb01d2337c079817b19f601b467c8b2f18ea0b74643825f19320c643b6820d06a220dc42c81a919ce131498e8cf30efa613c9e98cee84bf0cac440417b965e08340798275199606a4673814519f61db41bc817b04c633cc41988371062220c42c88dd19be49bc2a181ef022a31d412f8c9906566144677870d08925f04246850484bf1c3c1ba417b8d422cbc10680f30352339c0a2876d04c620cc41b888910b20de4679817b19be49bc291855503de33bc63a811508ee5a5c12f8c991322321a1bcc275199614f42bb417b80da33e4079821b048d01b60d48ce7165e01b439d40e98a86337a036c0f300da178c679406d99f61dc4597820f0352339c13a8ccb028a551429e88b9107201b463a8cab065a03a464382e10a424cc41e984c881d32cbc13a8ccb2a8a22e441c806d195606a467384d1116231d44449653071e22b444a853d041e05142cd97ad19321d3c19e837919de14249d1817b19a60f3c07483b486f306a46738b2f04ea332caa288b118ea22e441c806d19565eb43a5888928fa111cae68cdf0922284a13acb2f0352339c13a8cf309960eb43658cfb19be0de45ba86a9107622c46558c8718ea22242cd947d099e32642238cef142e03ccbd685570ced0eb667d8cf9095603cc1d681a919ce2cbc13a8cf309960fcc3b592310a8222b445788230fa623742f3817306361c3ca048a17116a4f443e792990d0a1ac446392788bcf06a46738b2f099648c445888890ed61dfc64c8c75064e166c0eb8c8715b20cfc2f3844704de06a46738b2f0996051462d80c12dc633bc6909232895727ec1d6ccab04ea33cc59783ad062a12ac2bb82dd19f631d4643831911023262255c275095633ca1d6c1a919ce2cbc13a8cf309960eb2255c4ab19f51ae665581a919ce2cbc2659001263909d635c8cbd19f61b1c67c828330f25e9407990011956154c13a8cee8d8f33ec59781a919ce1b1c6558783290e4e64291855319be03cc677811f08921aa4b6346c78352339c3638b2e8e7732ac363cb7519bd1ae635c8b2f0352339c1418cf924e626c465546b999f62cbc0d48ce701e61ae4655900124e633e413a8cef284e3c6436342758eda2cbc1018351106e216441988890352339c13a8cde8d731cec67786b919bd1cee59781a919ce23dca1386c795b2048466946b9965e06a4673870d0cde018c509439f873e491a0d4c1a9165d12ae29c8cde835312ac67981a919f2083c67d86b919be20ec7a58c870d8e58e235cc1a919f20b8435c449384f232aa0d4c4ab0bfe33cc0d4827919561cec90a8cfb02a631d42498c990632514c66f473b99e628f465e41a9895617fc56c8cf3197a13840d48cfb0ed631d4bd98cab28aa1ae6bb98c86895706a425585e38f065eb463a44ab9956083467d8cdf09560c6463a8c990bc633e417184dd0d5249a436689f88bc706a410d84ef2b3d12ae0d48cfb0eda08341a88833106223a446e86b90e76178c67c877d095633bcc8c86a10e89178e17189d509ba178a39dc6b919f61db410683511062237441988e9097a13bc67c82e3235d1ae60d48cfb0eda08341a8883311d2150c66586b919f20b8c26e86a90de906a60798cfb0e7632ac8008a31106e1f643c08c8705ba1f446798cdf2dd258ac67c84bd09b61df465e8e4f15b2151c079811f0352646c67789f50aa6603a3e8c5410aed1e0667d80f30e7632ac518883111ba20bc41188370fb2400466f88192cda0ce43c0473b98ea280c67d80f325f20c541938c9902e61cec6438a05104e1f643e78cde8e7703cc50192f9064e32640b98cfb0e1e0c541018a2919f21d1466f82790d420abc08f87cf2d822b6499c900d0fa20afc39d826f257623e462d4a2999f603ccb6e8cde940733cc5018cde942709e456c4a058b6649b2501c0f319f61504101837909ae047c45888af0f921f4c9008c9918ea03cc08f8cfb0406166c1938c87028647740b58cf917322b6403185ff197927e6b368c86903303cc67d854719561db4800820719320cd4387920128121cc408a947b18e916ce140828d281232622bec447089216cc6774577aaf2337c26b8b2e8a4350ac40c8d8089270b8c16e8cf930b6321a248ccfb0ed6084c2ba85231996158c2ad8e9b0afa22c445988830f6e2cbc26b89fb19f220ec3548c8718ea0cb42cd97ad19321d343a5870f28de12446b3808f13f215da248c4d7042603740718115025e124c2488405088e4fcc290895d07ce334a4fdd7b318e927e6060826f18b527d604b8cca92e725cc634443da13650448cf43df887a513c4f8863707be104c13f94870c6e0fcc1d9837f177d273e1aa827e887b273c21e49f39b1e31da4f8c5d10f2a5b2c21e49cf81c637dc4aa453f939e14fc5b0498f9b823332443ccdf19c6189c662408ba5f208843c1808b289d1cfe44381e1131d09d613a873f099d279e4aa8a0093cb2d54581854116b51bde37b917c929f17fc9be446988d24c3a42dd09722ee3d648f491ed261e478401a92548613197c18444c98992476c9928d808f7702f40ef92b704d908e68f991d3213a08e47eb43e387c6)))) (q (q (ReplayFast.packedGroup 6 0x161679c815d204915fe1d6857d9c664a2a2bcd77309ed132671984c88a8b04f48cf437d87920ecc2a285790afa16fc2bf8b6906fa211c3d294111e02422ca928fe88aff15f42bc85450e0a0f241d985cb1c5615de2df94110aed15f62bc854507920f2c1d987050b96462c79c907f00a21704a9490251c5604f22bcc4ab07960ecc21e45779e02422c82e906311c6176c15f9403107904f679c907f216e43fc01a82bf027a22f22a2c3cb0766507224ccdb5228d0efe1df82f1020e25021eac48b0ae10e26568808b071201b41378c53070261ca1c4ccdd0117338c045877f27322b440368cc530f22c9c65a826f18a603043bc849881172b44045838930f236a21c4c08b164e03cc1018c6d25f20c9c036877f192a32d42a2838881172c9c079820300da018c0458ce30ed233449ab92dc81172c9c0798c6d25f20c9c1d98203192a0cf40b992d909de3364045814518a603041ea8b5c871333141c488be8a8b151427983788a8b13ccc88893082b3084c2bf81590c7d14d6067821f03ba5d7a290c5f505ed138610784e12dd9147e031875088672b6c5518b7515a5052664f8cb3029233045658cb9018610ca182c3051a624112284caa9316505f61f9817c8a0b0154279810089a31c749e644cba3660cd2264c67d111d12065f38aa1157911f62e683c7107d0d1e2c48f5a8397537420c85b1039501a664d8cfd0dc633d2020c85d0c71002e3f8954900821f14091800b024a11d4240848b068e1e941b6847d09923c146f6806889930db4249911321423c2c34e84471cc601a2249c6510b5219ea23ec3b30bee17fc0348f0b29e23c0a1fdc421221e30c45b48b2320fa40741fd92ab13be11f4249919e895707dc40e449782ba0ecc0fb85ff07923ecc0289529293217047e08d131f7d124e2e0815f0ca65142248c6411d8a35ea0a8c5c92d7a0542247cf9b092e44421adc20d06b63b321eac7b707a9123632187752865112653a82ba888f128cbf894be875b3a6c4d7855a86f3154c2c2437593d63dba150c7130e2e006211dc535164508760b9870f08d9075eb088df3228d06a65468a8a830f3c94150417b978e04ee33491468167061c059813b04f20cc209dc0b304fa19c42e497790bfe061c4d68375030637dc2d28637143a09e419c8a37042e02b409d8419070622ec28f413b815a085c1d98423038a1ad451d829702f6199a059c67104fa1724bbc85ff04e2061c4d683751bee18dc50e80b323ea2f74a2c81e903e63d24086973904f2275ca7a9773147e447480d813b0cd2213a059c67104fa1724bbc85ff04e2061c4d6837503061ce46fb85a50c6e187c0598a9d0eca08744c382791cd21e1402a88f307960de486684231c4a595c055896d047502ce3a681d7030e39a41d6867104fa09c40c187390c6e187c0d480b32036349413e98a51bea1fecb9b41a9830e09f42ff8e690c6e0fcc1d98135015a50540d4841909aa5daa1d6c27d0c6e0154b559387083e0eb21bcc9e725250dd630685af13ba4c02147c4690689061e13e85ff1a2619c413e85ff04e218dc147841d015a0de4400831503061ce430f818704f20cd49c083750e9a4e1c6ba84bd011e09f427b966d094a111c11d8bed0eee2fba1bac27d03060de414788010c6e02b42e486710e72107405580a52ef217fc138818704f20cd49c083151bee169430f8a9d12ba1d943c284ed1c4a08ee047827d06ea111c5f683450476080c593444797be286a11dc23b1caa19143358d8d286e36121bac27d10e608ec5f68c1117e219aa0c3c279051e015413e85c90bfe18dc05280ab015a0de46fb85a5066a1e1454e8187150607a40f983011c8a4722147c5ff06f20dd47a494470ce209f40c1863707e61724bbc85a5135a5dfc1d98a1d04f2111c0c8832b042e27a486789870ade438420c88611ee20adc4a98a2301e20a3c2248b132e9911261a293fb11f64032223cf49066a3fecb3a82a905261ad44a98a3b137e087401689b3145d0de613e881d0b92287413e977f06f23d246cc9447039e18dc1f983b3075a09e45a58447078e05f2223cc0507990eb62e48a1d04fa5dfc7a48d990c6e0fcc1d983cb04f22d2c0be437984fa18dc05680ab2e9e0dd613e881c835304d41e484bd1e92172413e8637141206a42ac855704f213dc99d895123ea2d144e441a98c6e060c7ef41a38bc2204a0bdc279168903a6082944c80db01b42ff80e880db01b40c8827502d62b644fa80b7165e337c08f8ccb197a0dbc0318edb2ef63b520b5cc7519be05ac655806d165e06a467384c502f61e1cb158cfa82f709d46658cdf01d205b4b688cbd06de09c467d816b195609d4665806d19be1514597811f0352339c2628a31120e20cc41781731106208c64c848f0b6615f20b5ca130352339c597814500da337c08f8203098a03a40b6817b19f609d4665854525f20c9c64c92010faa1f240b5806330f232f20bdc06d165e337c08f819104ea04d413c8ad9016e27d47be416d84ea332c0368cdf0a8a064467986b904f233cc13a8ccb00da337c2a28b2f023e06a467384c50406064456c89f50af222bc45987d30f6e4aa40d140e984ea332c0368cdf0a8a2cbc08f82030352339c0a28cf916ea32ac0748cf316e2360499188af05c231d43e98c870b3632649008cfa81d333e463a8b2f19be06a467386cb00da) (ReplayFast.packedGroup 6 0x1ecc3a89232b2e60fcae284290702051a03dc0290e2a01ec9e6969c81af00a4693407b923601ec68a84e11a2d01ee4e6914680c3009c0718ddb00321a4449680290bda1c0437d886d24f609a400785ff095609fc884935b0712004c03788252f4228444ff8d1b23ee0a7428f8c66804f003c2f6827100f601841168ddb0a06009a030c07b005209e437d85cb00c2206c16b98a92016035a030c07b0bda003c014827104f205a40138503035203cc0308203055a15cc5a598a907c106a638086fb0bda05a4007802904e2009c281861304f217fc2e580d7035262a4056900b131229a41c8812f119106a601485ff095660d40d48cdd19760e046d5962d199106a601498a881af00a48a398a90701009e2f6827909561bec38080290b96255cc448027290656a49898d171b56452a03dc00f041e15d4138827901ae05a41c0807b2dda18f432289dd1e2217f206bc0d70bda09e437d87010b96206c0b582af104a1f6c0d78331180e370a0b5c061001d01ee2ba807a81af003c13c8029004e035c1578c3081af00a400782790bda009c35b820f0aea09c42e581690032376c03082ad061a2d2c03dc3812dda4a5c4044061805230c2013c339223a04d40d4400f801e009c13c827102d6018486b8b1f257a2c5a030c0290bfe003c013827904e205ac06e84ab00c22e245bb8c2301ad018610a8061168619145db96ec80c3085403092a50c8a2c5a030c215042e148c29e8b232b5202b41a883151f6a43ea013cb2f01c6003c2f685ff0e02018403d80270c5218f45a48aa5169e134cc384027801e2cbc030807b01c60cbc19993f72b4a19145a6802716690cce2ba853d13ca52d459182a12cf50cbe0078b2f00c217fc2558029065d01ee07185ed0bfe12ac37d87010052140c6ed861300f60cbe55580d79eb243148f590970c4653ea03dc57522e261cc7ac90c5212e43cc8e6804f006a01ea030cb2f01c6003c2ba85ed0bfe1bec380802916b6140c5cb8ab71b66376c30998731eb2431484b90f3239a018402f807a804f17b437d870100524f3432f886c801f003c59683150bda17fc25586fb0e0200a42e598a925b2349cacf980f01c607a4259832f004e0ccc40d8dc2804f603c2918d2731524b6440780e30d42140c30980d70992154c23a8b8516f6190c013447588ea2f3458a8a79175513265919835254d035ec5480e301ad0cbe07186fb0e0200a443686610cb60cba259d621125a29121a8c76d06a220d4469892f245e190c59d44758eda217c1a88bc12b6e2e92013cb8517122c9c5c0922f25da517a007cb2d0bda05a400785031bb611d406e92f90052009a007c47501ba4be4014800f1bb6009e259959e801f009c0b485ed0e0200a4007863d25f2349c5a38b030ebe4bc223ac02931522a8a013c7010052009ca418ab2804f037497c8169004e17b42ff80290b96567c0f581ed14d211d468c40d78cb6035a013cb2f00524be40b48b1f004e277478890fb223d009e31e80270402567a24bc645018219921dcc3b92275124e014900d228e3c9c0af8b2708d64512247d00d228e403c793815f164d11d62818ddb08210cbe0718715065e09a4129800e887b1b341f6417d876605f42b143ed8c8e535476643eb8d962e721f4d0bd181e1bd49928c3c87cf53c400b42fda21a43cc8f091eb22ee1ffc84b40298b961c14ad684930766210c0fb82fd095600a41f987e1087a15dc2a243ada0ca544488d43a78c865e3a1bec0c302db190c9599394819f1e5c7f3409387e65072014c49307d20fac2b183c90052513c06787150052024c1f583e90ab60f9c38286bf019e038c2e5832d109a0e9c35f40ff88ea3d5a049c3c900520fa406780e30b9643b434898250fc500a61f583e90e0a172c1d687050b9653c41e583e9019e07dc8b0924b07d6244c1be83c907661c1425e85cb0d4256b471990d525160fb4951848f00de4b3c0498dab1b8205b461a97a70051024e7ea91e5237e03fc0288b5f0f16024c84d44378b9621321f5c37d019e172c38294f107d618dc1e588a1092e10da1d3c4f7074e438221bc3c907961c5405b944f086d125e1e5837d0b960fac45080cf0c6e1c141e48569016e020c51280b50d7e0114c5e44378ad2020c5128a1487d717a406780e30e0a13221f4c4ab07960df41f4890d07d6020c21b84ed019e0f2405b8e810e2a2894aaa944f14290fae25583cb06fa15a41f4c437019e1c5424b85810bde12ac21b837d07920f2c38285cb07d2193c42643e9a89e5dc49538a97215e0fa450f91cb16260facb4f84e8892f12ac21b80cf06fa0f2c38285cb0d7e1aecb4f95f5191110de067837d07920f2c1d987050b96521c489843704de4be4a7886bf2b5a0c5419682af064e57d42a49771088a4c7c951804f0a2605744c684968a273dfc7b9880d1ef110de33a8436819f09e406780b304fa0df41e483cb0e0a172c2f782710b625dc47aa8d610b0216cc9e985130d7e1aecc1b892d181214d45228d7e8b6721f496145b18e0a15fe2e58b130afb56b436e40cf81660df41e483cb0e0a09e40679771121a4a9c61a8b12819f17bc13c837d07920f2c1d987050b9615f4c0e80cf2e321d6c32b93130afe02cc5898f548aff03b44f0864f162644bc836916b276915f638285cb0afe1c141e5837d016615f42b445a5a43a3d722c4cf3f1eb9)) (q (ReplayFast.packedGroup 6 0x2e12019c6a1228e057c054803301460804407925101ba53c43b2874d00020b5c3d0879d0d161f043f480ab0de223bc41c80b10b1e42a45c440b196525144261955320dd02ae4c98b868147028c58f40a99aea5cf4051cb3116521b2c1f64017801e00a496c80b1001e005c13780a50bde00a413c80e30956172c0fb80d704de00a496c80aa802f00a413c80e325b2003c2e594f1002e05aa03dc00f03ee283c01385cb001e00a42be983729e21afc35d8e33055e0cb419580a308fa0f9c03d8492814712ac00785cb0a9600940fb8029079a0e3c05181f900b202a4a2390cf038e16dc6ab8bc7228e407452040a9801e07dc014979b0352123a051c3cd0d1a0ecc25b80a300ae06cc6cb983f268a0fea051cd8702265e6c054804a80b7189c29e9876804f016c0138169004a07dc00780290b96283c35f884d079a353c5ef405b804e011c5d6800f0b9621346df802529e200a423e816914ca36e403d85eb228d009e02d8027267e003c21b40278956028c00780272ee6322402d80272ee6028c00780290d422c8c06991471e4e32046508ccd02ca10f2069c05b0146003c2e5857d1481009e02d800f005212ac01340a383ee016c0b4800f0052172c35092d904f212ac13780d30146283c2ce8e3307ce0e740e740a381460524bb840a39b8e028a069c02925b2034a02dc02900b64b6400780b103ee016c13784ab00524b642e5800f29e209e40b486a102921fdc2f080d7836e0e7471981ce81a709e413781f7001e00a42e586a108fa53c43fb8bc7014705248a3405b801e172cad68169004a07dc00780290b961a8450794f10d7e1aec71984ab05621a349db805b079a10ac212838f0a46028c1d296cf096e438438183f1288e05f4a0381a90ce60fa2051c05b00f6003c0fb8a0f0766024a02dc5cb001e1aec34781690d7e0ac40fb8a0f005211f41c183e700b6451c2f5813302060c3c18b405b8b9600a4007816908fa034a012c0290146016c012800f0b96034e1f3807a814b003c0fb8a0e80b707dc0078a0f0052029496c8f27228e028c0128023002607dc00785cb0d420f344248bad2b1640341f395ad29e21afc35d8e3302be2dfc9db97250d1e1464345831500b60d34419883111d223743788bcb17862f3ca2f8bb4814b00a48a380a3004a003c2e583e7178d028e0118013001e00a42e585e108fa06dc25580d701460e740bc91470456034c6e383e30742029438a40d3801e11f42f084ab02f208ac00985cb014606dc1ce80d7004600a4069849907421c520bcc1790145034e069948328d235aa0bcc5e10b96003c0db839d00f5028e06b800f03ee178425585cb036e0ecc23e838f003600a449a9773042a09c405181d902fe29b40bc8a35151d028e06580250046006c6b58d57014601fc04180a5135e1582116c6cd173908ae6b080832ee1085600781f70bc2006c49a977301ae12ac2e581b7076611f41c781a903b344bc8a5906d137250447d180831ac106a60bf8aa714da190cad8886b119a48bc33687771521035e00781f7003600a435092d904de09e40d489352ee607648ff86f900da1cf40a380d683b300a400792d90161073e96c85b913a61a3c34983572bae096434986910df20bf2013c061004d06a600785e10b9606dc1ce802925b205ae5ea807b895601860fb806d001e1a84030824500f62f1c0b591cb162646940d7860104e2517448d97a730e22cc46568ce90e86190c94b8145094206a466a41af8eea191433681d92dd906a618a838f110249020b5c07b04de02ae0fb800f00521a8413c814880f7003c014807b25b2472a03dc06100f6003c2e592f9044209bc193857d1c7d01ee007857e80c307dc00780290b960184055827100f609bc589969f05ee09b46a381ed326d02ae03081f700522d0400782790afd01860078bc703ee01b43508061011e02ac13893cd04de4694a2e87750c925e9c66a40ab80c2003c5e381f700da00a4350814901ba09e48e58b130c0246944d58645015649648f590971eb24314b76862502c653ea055c0ed01d64cac00785cb014a02ac4b280ad247a257414d8a8313162e2c2484149978e01b439e827f0696035c1a08645028e33d48ff989119ca1dbc10580c10d96051424e83fd0dde166c47688e5192e079c95d82f8828f191410796ec81af2b0462c97a718b901860078bc70052018413091eb1fa2425c97290f280f709bc8e54061801e2f1c0fb80290b96018403d873d186247ac7ac90291fa2425c87990c527da48ac027955d00e61e9c8f087e722ee08ac2a5910c80f709e4a2391cb16260b542a582ad069d01860fb800f00da00a42e5806104f23d24a2391cb0c02191403d8b13039e152c16a407b801e09e48d2852303ee01b46ba92a480c32f1c39e8c3127da248c71582fc804f451cbb88db4801f07dc036800f0bda17fc25586fb0e0200a401380e300c201ec281861302d6407c0a38db901ae10a44848cb1198a2b3466780f309b6018c2a38f66828f5eb4096812f0e2a242c20840d78df60ab416b85cb0bda0abc18685ff203e1c0407185030c2612ac6dc80d725f24f1c2b140d781e6038c2f685ff0df600a438a841116964f3432c81f92df6277425c89bb0542052203dc00f005230c40138e0d0c7a018400785ed0bfe12ac37d80290b96407c09a882531121b0c989869101ae) (q (ReplayFast.packedGroup 6 0xec18a8003233e18dc03683f3013e5624a90819113b6467497c84131c36463c4ad86432a3501960018679233d00261f995892339000e79c80e5018e181c83f85c11d2600d40d48fb7225e08d43f387ef0ffa1e8c127800900de01dc03c80f922c60704acd80f301ba000c03240f9a0fe031c01a85c1225e08d43f387fd01f2181c11486450fda20ac40587f301ca06a47db8e93064206cc87f810520fe00d42e082350fda20ac00791a1034a1c9c1918191241906ce1278077001a00241148e85050a090c1608689072a09920d2d07f062a00d42e082350fda20ac46591a10e4e0c8c0c881a4835341fc01a80c70b82399a07cd07f006a039406386070b8208d42c695610fce0fcc3fe94cf049e3edc03780f9032f09f403640f9a7c230548b1872b23390396063860720fe1704812803f1e7244bc2c282350fce1fbc3f687eb0ffa1f0c3d1881f118a533c12782292616002400680c500f20194a628123040a11c407287b10f661ee495d886911ae03e4316862b0a86102207cd7971a3e0b0c17440c7a0fe17041768197001e031c07c919929d20af483f91a1204a22dc3f6881f225e06a42c282e883530af483f91a1204a22dc3f387f3225e1bb479c858503ee42dc036943d2e5a175c416949681f341fc8d09025035244ba063c00f234241fc897819705da181c2e082251d260414063943129d20a9c15491610cfe458c1798727134a34043f387eb118a03e4be740c7832e031c7db8045001e0bb4303861f036655d414d92290106070c053856918d106ce8d0907f134a1fac46287ed11960114117861f0552458c97381a5038646742b4981f0106466478980aa834b458c02291a120fe245471c919d303e46620ccc6ed02ce0ba20cbc00f20fe43fc0cb9025007e170411a87ed1196031c7db82ef22c60bb48d0868524c246740e383c0832f031c7db82ef03ea458a07cc1bb0325031e063800f2341031e07c90ff018e409483f803b011e181c2e0861f1d2644bc11a92e50fce1fb43f5923711962314ab2919d2ffe458c17987272f9e19140c99721036646620c9c6e90dd6101a07cd07f0076170411a87e7101644bc07c9199126e42da07cd07f29a2458c06390250076170411a87eb118a55948ce81c501e61fbc3d682f5011e187c07c81a5040a065c4c240f98076170411a87eb118a4b94342808f0c0e187c3eb88d301f2064c316819787e6536c95341938c8a48ba07cc5c1046a1fb4465858d2f2e1ab2063c07320fe00ec04786070b82187c45b92e50fce1fac4059237118a55948ce81990326065c06380f9022e047c0d990ff2b46252c170912e81f341fc2e08607007601cc97281990326065c06388b70fd62314ab2919d0fce48dc047861f01f243fc0d9d82d2e2a463c953886281f341fc45b87e7127e08f485b40c7a0fe22dc3f688cb0fce21d43f887ef044a3a4c8b091990d0623c407c847708a2259c3f287932e8e1c343b386c90c960504063846c835316144784199a0fe181c03992e504c206648b188b70fde1eb401d85c1229e534c06e83f301e606a4036827b0e2906a6331827f065a57fa0ccc8b70fd623143f6882b0b821c9c3ae81992f9e1f74192418b80e6200caee4163b05a2432001c163000505fe84f9189163632a4ba09295213d05f649d8b2282f30eec8a3416baee237742e486793126464a0b2cd890b9e062a0a4c27d1a2104a63c6900680eb3d7c0ed9207083201d477784891eb501d60ed92071e02052420c840f00ea05947778f5b02523d5a0b2cf531dda11bc7a8407583b610749038f711e02171411a87ef0292106420783f3097a01d47a98eed033629c20afc2ff144501d67ad8eef00ea3dc42e282350fde229c3d687c30fce48dc0cd88e724b63c74b8a84ff07ae15442a687232aed05260ed841d1dbd044e15d82b7064e53a206bca212371034e8a3900d08d6120c8a940b18cf255ca055d3ed08be0aca054d8b30a1246842419024814b53bc928407b84de1dfc1ac81eb07a217fc5cc92f900f6003c0fb82bb0e161d84a1f8b18814713041c4407b81465ecc5ef81f7001e028c1598105014a1dfc1ac81eb03d22e6497c807b015216bc03680ab07a20a9c38c93d70c2a186c1298a010bfe4a9c627830b098e2b34c398cc8815716bc2128a2d0c264f5c36c81868153003c05182b3020a02945cc97b325f201ec07980a9121a10ac5918acd199e33242a083471346467403194108153028cbd992f902d200642b1800f01460acc08280a52f664be403d877f0d2e4c8413796d4814b182c80340a3b0ea04d203dc94f25f2003c5cc82bb04de01ec6188b1880f707dc25e876080c3186c2da403397f62c0c16e8bf6804b39ac7c340178c8a25da007c033095601840078027002e00cc052807b004a5dcc17d85cb0052003c35f82af0d760f9c069845908fa07c4025892d015100ce00b80a500f6009c01285cb001e00a435091471e4e00ccbb986bf055e40340af80a301621aec49680aa8163003c2e58033005202c40f880d3a9e21aec34684b681631a84007807b002e00ccbb98029228e3c9c01386bf055e40340af80a301520292055c3e708b211f402540a98b9617bc52240a3927225244b0822d128500ce7938029228e005c05283b300f6009c00785cb0a960c540fb86a106720abc806815f00662f2c5888bbb07d6) (ReplayFast.packedGroup 6 0x1afc182402d808a2a0c07680eb00fe02e40d681031e261b6c016875b0dc2258c1d48bdb13160eba12ec78d04b90a862e786791d465dfc522429f85660adc8708334853b052c5c8943484eb0db403891a283a33f240e6c67902df12ac15b85d12ef218dcab98419083a05bc0e882792bc505be14e8637083a10642e895732ef21e5425582b702de521c0e8831524d609d40e6861f18f224cc6388ac318e6318c3888213316e40ba13ac63708321e542e8977909560adc20e957302de521c0e8926b062a187c13a8c7918e22b0c63980f30e1a4d320b7d5e302dd0a7631b841d08321744ab997790f2a12ac15b829d03a249ac49991f10bfe217214ec0b3290e578c282429ba34631b20fdc13d208247c484c91e30b8a07ea144c4a51c1109ae1358f431dd6120c79e428587aa58f2135caa91ad909a6bb9845f322d093ebb9845f286a3f2a121d1b908e64702000c0dd00024e443d28fe9213a211c44d423d87660374a088f0125a2417211cc0032ee2503201ec03d2b0508de354945e845b379426f422b972613ec8a3417fa8c205fa10ad11d030239a2100d4770c4e4eaa0d5c2b703563ddc67f4085810a301a0f4c6430c8a34320eccddf097e2f220e7c7770ee632b20d9c00f25a906a636c800f292106960838ba8833b083416541599cb6521a013c06302b1002609e8003079600240018071027a05a4013819d0e5647a4528872b13463d6c2e0872b0766059ca4b90c6833b45dc7988169004e0ecc52889a302ce1d4c5294169895604062ff8031816619e4080402782d245ec8f580c90ba6009c52880310bfe1aea0afc279071100c606482ad2222174c8f791eb00921a4435b868f23ca119401895cb307e17ac5938529092a0b8434a403180624b649644027804e0322018c88d026d009e2e991ef12fe1afc36191e52f4a11946a289330a8260fc6004009800601c409e819d2ada00240188027078e45bc39391c080630f1c8df4009aada012400491eb0b9a541cc43838d1eba0fcc8e88031004e47ca018cfd5006245ec8a581670c9a1bb43d0879f103e1ea4175831d29f90026ab6815f004e00220afc0490b9a621c1c681a502be45cc393802723a506967d68727004e3f5a0afd507009217341c6988700a255b401383f302be1c9c2de9079097608dcbc2980082bf427411c85c102bd067600183cb0279057e11b80f124e104f69be80028193299c2f940c78b9a06da038c003007717349038071055e0aa4084803b218a451c7ac91ed221a425c42b82bf0fce1fccb96849f237500ee90380c7102203247938f0f1e3a3d147808edf057e00ecb968e2311550326064922b027a41b482e90631fea001a09ec5c5046a1fbc3d1813d2166193485f413d8b8a08d43f6881f11961fbc3d187e70f1204f40b3864d2a46440a09ec5c521fa0ee489d94ad292e131491f40c98dda42cc79383b9227641b491588ab0b8a1f9ca4b87892c0d031e2e6914d1ebe432c889922b057e031c373847d23820a2432640c782ce548c41087a330360ecca79407180e24cec4bf9207129e11f40638bc725b2572c19c40c7833a1352038c97f240e0124862914723c2003c8f68f59212e215c3f3880b126e4db2004cf5d227e3cc2001c00321d207dc2f2919f225e000c8748009001e468403880c70d0a1a0c87f919901921c9c0af91628193288c22f851705fe59b403d9476818f003c8d0907f00121b9c680800321d24d7c897800920fe003c8d085c50e4e458c48890b71402466c79c8167109653ec05480dd262d01c60fb806d233e003c8d0907f225e0024373800321d23a4c7db8467255e1f9c40580710e4e1c8438f862722c642dc06394b30192463c7d282ed05fe43fc15f97f681931714112836109b206ec2ec8406818f003c8d0907f255e1f9c91b800321d23a4c342868121fe101c17f86431f4a0f648c74071a33e003c8d0907f1f6e4abc3f688cb08ce002437385c522d25c842cc867f0d0a46649c590ff0222032423040098012003c8d080710b4e1784063912e81f33ba40c340c9a54e142c48640719e7241fc00791a1225e215c3f392370fe601c42cf8009233e42dc02785f7018e0324130826f047e0af458940c9800643a4884825b2b22463c00d8e1f1f6d031e85b8f3920fe215c3f588c50fce1fcc8cf800321d2462c09e826b1d96098488496792b22463c8b18a970c0a4b9a038d07f1e7200d4004919f001e468400182251d2606dc1d990b7009e44bc83895512932215c105919b02b61f9c1e487890fe6462c45e85db07320e5c76582c527be032440380710c690026001885321d1000e83f8003233e44bc0049163001e19e48d085c52efe031c40983b3216e3ce4a4b88570b0a059c3f3919b0fe60f2445e82e1057e31dc15490fe818f000c8cf86792efe000c8cf912f20fe003c8d08f3910ae1fbc3d180350dce17142e48679048a031c8cd85ff02ce1934353918b216e0d2c027949501ba18cc38a841101cb4f34b7d40c78006467c03cc67914110086151829f0ef637da004c00f0006467c18a80091f6e19e431b977f083e467401080779026019605981008043468439486791412466cbb28ce2801341fc00791a1123e1f9c3fe80772616463c6d8860300ca1fbc3d6803b0006467c0108a43001101de176806520fe003c8d0891f0fde1eb43f3923700e6))))) (q (q (q (ReplayFast.packedGroup 6 0x3d6c713819b01e5011e07f82711eba09f406e800f1ebe3c04023802b255e297c3f787eb1e9e1eb446291091e2e2614ab283f31eb653bca83812b1ddd011e793800f1ebe17340238109246a0f2c2ff94bb1eb103fe001827d04460fcc31b800301fe088c1f981971eba4aac2d292a30c4e020c0e3919101e63bbc78093b5023e2cca07fcf01000608bc13e9411276a0fcc31b83f300064aac2d292a31a520ac4777982d01fd08be63382791e4e17fc8e54223a8223c020eac27d141106ae27c8372834302cca6e416983560aea0b0d8af08e6122c81e412b9ebe3d3c7ac86f318423d5a07bc0f72131049e06486f681f3038c68193972acd03de6fc93b48073504400140138056004c1b6822280573e8c0098f8b0b8e00ac01c80dd1dbe52540278f90807300e476f404988fe544201cc0131f16171c1b68467001e3f5c11a87ed103e232c3f7884500560584ab48fc31fa200e417481271f220afc8108f9a8073004c7c585c706da119c0078fd7046a1fbc42295691fa200ac0b08fc3079200e43f387f30dce0b7c0d18049002655a47e8802b1f1605847e1836d0256499c7e783f3255a1ebc48640398072004c7c585c706da119c0078fd700561a9c3768fd11dbe05847e183c91f16003c7eb80130b8e0db423382350fda207c01582e5057a05847e18f91057e3e6c35386e71056400c0d18fd501f23eb427381688073003c7eb802b00263e2c2e3836d08ce0d2c35386ed1fa208d43f6881f05ca0af437380e3105603dc76f81611f860f2442081a30bc23e448018fd5057e3e6c07c8fad139e139c4908f7d009635e4245803881f30c5439380f881ef03dc7e88013034211fc0078fd68343004c7e88f8b136a3b7a0b0c3b7120503de07b8fc31f1600ac00980291fae3b7c7c7952c81ef03dc37380131f16171c0158edf1f4600a442086ff0e0e3f5c7c883d110ae1fb4465881f024e548c4328f9b06124f3207bc26101ee3b7c13780131f163e8c01483c91fae400c7c88857009e1f9c3f9823f057a05840b4cf7d09160d120b0c01306da5304b18834481ef3f0c0098f8b0b8e00ac76f8f91076e525a028c48b0b860edc7959524805700ac009836d1f16119c2e382350fde211407b80511fa103de27284dd24450146014802b1f463f5c3768fd100263e2c2e3836d08ce08d43f387f305c21b9c76f815d00933df47c881f71fae004c1b6943d2e5a17547e183c91026400c7ea94c11f9e58c44cf95110c4e337a015c02b1dbe3e8c0ae8f7d1f163e8c00985c71fa200a47eb88570fda232c02880f71f36049c8108fc3076e4ed42428fd32ffe0122093cfd700260db47e796312b0d01267e8822f0e0e3e2c0148fd710ae1fac46287ed1196004c1b6869d08be4084c168e2f12aa13c47e1842500924a9c1db8d2c81ef00a47eb88570fda232c00985c706da38b407b40519f463e2c0148fd710ae1fb446580130b8e0db471680511f3603dea5684852c623f4c3ef8fc302ee3e42028cf8b00523f5c63b88570fda232c00982a91f5a01447e9848510e101460148fd71f16215c3f688cb0fd6231463b82a9009208bc0fb80130b8e10c47e7869d30ca117c81089550a1a12947e187631252160406e819e80933eb47c580131faa1c9c21886af1cbe3f3c2428fc730ca142c7e9402b9f46059c76f401380263f440158f7d02c23e2c0098fd100563df40078fd709063edc02486e708fa3b7c13981d4809301247ea802b1efa003c7eb8f8b116e1fbc3e180131fa2120c09380f71f3604940c8800d0fda232c44987e7246e25ac7e78fb70d5e1c947e986f31f8e117cb8a849509fe13acbe885751b9d01260158f7d00263f440078fd71f1622dc3f787c30906049c00681250fda232c3f392370b8a3edc904861f0cf23e8c37686a70d5e1ac4103876d063a16643ca94371f8e165c1ed402b801e3f5c0388fad1f46004c7e886ed00123edc09e81691faa16f40248f8b046634043f58599118a4b9c1f98bac802700a47c58fd71f6e17140098fcf240e0f2c73a8f7c80273edc7eb920707965e847be8edf0022005445b94bf0fce1fb47e187890fe6232c015845f2e2a1a7424a84a500a2031c7c885d50bba50f491f82bd00260a9c244928f1fa6160427e40519f6e481c1e58fd71efa22dc3f397a1002a1fb4465802b08be129434e97151dbe0044a5f8fc300a2207c2e685c50dce1c1c7d1815d292a0ba417580dd057a0d2c153928f05ee0682015c3cb2f420044a5f8fc3240e3df42e28f9b039a1a147ea92611fa61bcc7e3860506be3e42009c3b3027a3df47eb8fb72f42005445b87e710ea17143f688cb0e6e3f3c009845f1f963e6c2d494ad0dce031a009c3b3027a3df47eb8fb7116e1f9c43a85c50fda232c39b8fcf246e202c25e849504ba3f540098f9b01ee496c342828b2bca2494a5694c5040649840d3872112be1f52009c3b3027a3df445b87e710ea3edc3f785c50fda232c39b8fcf29de0fcc7ea843b1f5a3b7cbd08011297e3f0c02880150026173445387a3246e12f4b8a84ff00563f1c2068fd30e4a161c1cd97ef0aa21abc2cc86812bfa3e442b3848d1ab500ae27f869d07e60f3ca7f84271f2e154c28682ff054e14c4500802a84bb53bc1f985cd0cf2073420797151f8e13fca7f95731f2d05860b08fa2820717341e5838b246a2804009825c80ff) (ReplayFast.packedGroup 6 0x44240d9804d04fa00ac06e90792c36438a04cc523062a071400583e1254a4f04404407380ea06cc026823d0005019e026801f04f2511c00080ff30be0f449d5404d808e007c138827d0056000403a800301fe03741f98403080a01340d98f5d23de426c95381672212416487a80731252453c8df81910176562c2b18d6b1c3a12a4066404d84fa165a023c27d003e000403a800301fe011caa4800f0fde2114026815d1ebe499c1f986372545013603a8003008e171c00f827104fa00ac06e804d2c363ffc50e910903c9013603a80ff000209f400f804d07661d541f981510ca90136023827d003e00ac0008075000603fc4dc94110b2e1622023c0012d7603fa00fc01f00ce3c0407680eb009a01d400195490fde21140ee8eef24ce003c7af401f80ea019c023804d0f963d7413c800101fe065c1f9801f0401019e02687cb000201d400180ff032e03740ae803700ce193c7f485c70b12026c20a823512521fb481888cb0f5e40f404c862727ce00a4822409b81fe00040ae804d0c9e1f2c03a946d013303fc000815d009a019c3278fe901da03ac03a80032a2250442b8800f1082058454184a30a1d019e02680010c9e30c2026c00100ea000c07f827d001e01341d9809902ba019c3aa91971fd22564a8883f3080205442c4409980ea000c13e8f011eb63d7c242951107e616941fa929d1e9d019e07580ed13b20114007804d00ea000c1dd83b700ce47a404c91bc80cf003c026807500060eec07580ed13b2011403391ed2c7a026642081ff035a04ca033c00f00ea000c07580ed009a00dc03395490fde21141dd89d9076609f4242854f1d220fcc1fa801f01722a0c04c8151253a473204cd01d02aa58d2033c045076601d4001827d1bda379c84e884103fe06b471c90950d060b1c519909a809b01d400180dd008e00dc026804f00ce1e943ce88470fd2552484c909d090a0d92026d05d218e432c24293b48003065c13882790002435c050400b92f603ca000c001127a085c07780cb288e3d244f4819100ea119c13e802b04f209c40078003009a0c5405683910656095c2b790e114760a7c04c80f10222002c0918161108e1efc3e089050f521fb425795491486404c04d40ad842e03bc05e982b04fa00ac0018197168e2cd45a68777125e05b469283cf07f24b6c591404d842e03bc54c8b1880030004007827900ea000c58c82bb009a435c0e18b330292049a026c0dd216a3cc48be8c8f20f100060fa831501da09e4138819704fa00040598f471002091c58b8b1f257a2cb2000c099001e023c13c80750006065c0d98001009a3c047af8f5d2a923cdc24587ef0fda5444a6287c31196189c07a81250d5e394458f404d801e09e41388075032e013405680a181e62c5c52b8b1e809b3bd484d804d23e50006000804680eb05f409580750133003c0d0407582562da40be819704fa037403a800f04e209e4050802b162e2c7c1188b190c8a1fbc15d87c3062a4bc44e580988143042458c4075801e03fc03a9097213a1bb42418f0102fa065c06e827120ba356c3d088cb0f82207c357812505d60c74103892f162d01d60be85cd025603fc13e80dd079600a45b481a100ea3c0482e8d5b0f361e843cf86a50f821ea4831958f288e29a405094ef03a60fcc06e827102d229fa050d31b2aa6425203ac029079617340d08b69045601d47af94ef01423d72115c02901ba013486592871ab5013606e85c5292a2f64026804f1b4211dca5f90c2834303747778fe91fee4114027859082fb03fc0958755079653b413e80ff025617343aa83cb02fa3fa401490452b1e00ac77788570fde1eb406e83f3130a3ffc50e8ecf03c905f601483cb0b9a057403a8f5f0b1253bc050d58f04fa037401581a1014210347ad40ad815a05f20f2c0dd1fd2410c52f9034834303747808f5d14be3d3a095c27906da04f400483b3008e03fc0cb85ff166632bc67e816704ed03fe836812b01fe3c9c13e80dd001e45340d0836d077658bc8a381e5005605ac97f951114c212146e491412292128c98141e59e4e41b409580ff03420eec8a3836d2c5e0ecc007914d006a065c13e80eb01da08d43f688cb04560fcc0f281512296358431387af27ce4512115c12b1e4e00d411a87ef108a0db48a695110a9e475c0ee914883cb09f41f981511ea90686836812b01fe0ecc00197a30342452c836812b01fe0ecc09e80dd1e4e42cc027800f292a30c48068003229a09f40158a5f014245044959148834341b409580ff076604f406e8f272166013ca4a8c31033709f4519412b8b8217148a584ab229903fe859906d1e4e0374ac2402da1c25bba00fc27d076603fc016821f2006003cbb9812b01d6066ca5e856d00221d6402c801f0172583415d89e283370ecc07f9773035504ae13e83b3043e07943c692d701de1334c4a92a6805b09f41d980ff03ca619c3c680dd000609c413c9773036613ec1158b931dea22a46f683731eb2472c026801b00b2525412d815d186243cc0168343005503fe07f83b304fa1b64a2d977311520544a5e80032c6a0dbc44340ff81fe0ecc09580eb0db2516cb6486b3322e5dcca5e800f164603cc0cd82470c9e331422f811f0ae23e120cdc3b30db2516cbb984f5115104ae07680ffa88e0f42023c0ff06da09f402380b3034204f40158eef298e)) (q (ReplayFast.packedGroup 6 0x34c6fb81ed06ae0d54a3186330c1e076cb65802313ee57dc074813b03fe09bc09c40238cf2043406995811bee07b41ab8a9d03b65b2c3198021052e106400181110312008c15192c502c20fcc27c9511076641b484e8fe9212a270c7804023821a034c0f683550046007406d8da2831319e408695732ef2034c6fb80212d9607b41ab8a9d02220d542548e43141a0a8c0c48ed9003a036a088c11105110a5e33c810d01a607b41ab8a9d0c66183c0108297094a293a14bc0d32b020a6a0f6c0d3021a19e4ab986330c1e076c19c80e903da107420c8a5d064507b6069810d2b02008433c81db0c66183c19c80e92ef259ec18a84bd000607b42ac971502c240220f6c423011e4e6c8d1830c81d303a40e08fcc821b172433c8df70b5a034cb6586332ef255cc08681cd0cf2019496286d90d46087a0e6c6790399077633c8a3281b709bc06d40d38cf2034c0e6ca330041034e2d680d30766008433c8003079218dc1f987e12822418c84e8f0120ba267484540d38796008601085ad03b60fcc06983b303ba001c01d81cc83bb19e406985ad0bfe0192069c0d3034600840ed81d107e616b41b9800780065074a089063212e4274780800720b9034e01081d10b5a034c3bf830b0b9217b405880f10c1e319c78a81d797c20dca069c5c90b5a17b405880f10c1e319c33c990d2ae60084191819b2bc615ac92180d503a228644dd40a38cf2015496c819b0252643478a834d0c2249f42da40218cf200840518df70545026e33c861f228e034c0368b7d070e026a0e9d3cd064105ee1f981da8147028c00a964b0042074c082800f03d9028e2ff919500aa041401081d30cf2187c03283150146066c5a2914701a62f1c5be809b17665ea41c340a3804219e403281d306aa368c33c805504de0cccc2181d7178e451c53b81dd30e627ca010c6790042028c137817b002a008c14b8111020a219c4b686bf0e9a01941aa830506a20a761e381ed98623d920e5c35700c905ee2e480b1014619e4152813b07a24654ab98377008104ee33c95732efe07c41698d9906ae2a72058c6791bed028e010800f0cf20154bb9819b03b617fc03283391bee0e2c14e80a30ba20e0cb658a268147028c0e28bc7252204ea051c3bf02f5008601081a90251008600786790252172431980b100420f444b481f90645008633c81291bee17240588f150c66643401091a903a60434afb801503965e8405141cb8cf2076c1f98323021607b40e590b90b5645921cac77f15390e360ed84131bfd0e2e531826f2ac50e260aa8cdd209233420b2c67902c9077e94681df28810a1614280028487090c1db86bc870b481c09e95111bcd0e06b0a88b111d2205c271877105c2050c167862f07a657ea0d8c1610005065ebb9826909f1033e1a080c10745026e1c08196810f142c70293050b5e129caea80870362562a021c7bd0086033a000c00107c900b604d802c81f3000407c429f81360a7a150c09b05410e060008af881470004051408b8002022a1b7c00109010d96000843286c300044e7435981361a6a1a8c00107bd08ee000823a8273000409c434f813621ea1a6c09b0da90d1e000889e86670004b39433180021cf2197c00112e50ca604d86c086470004208432180021c5218bc09b07090c3e04d8486800b0004002430d80022b82184c0011a8d067e000819e860b00045c742fd81360e7a17dc09b1a9d0be604d89c0830b026c0c242f581363c42179c09b1fd90bbe04d86de85d7026c92b42e58002246a16fc00120090b5e0008be685ab00045b142cb8002574a046c09b011906f604d81bc858b026c9db42c381362652160c00115ed0abe0008ba0854f00046b4428b80022a8213fc09b1b1509f6000945c84f3000454242778136370a139c0010df909c604d8da684bb00047c0425b80024b8212bc09b17c908f604d8a6484630004acd422f80022a4a115c0012bd5087e000844e8033026c00c4217813625d2103c0012ff108060008e8083df026c4b741e580025e6a0f0c001154d07760008ade83ab0004afa41b3813625520d0c09b0c7502d600080b4816f000405b40db8002036a0cdc00104fd065e0008aae82fb000448c416980022b8a0aac00115a105460008adc82930004561413380022b5a095c0011545049e0008ac8824b000456d412380022b1207fc001158d03d60008aea81e3026c2dc40ef80022b02076c001159d03ae0008ab681c7000456540dd80022bf2066c00115d1032e0008ad48177000456940b980022ac2059c001157d02b60008acc8143000457f409b8002038a04cd55f23b10226194920f01f901d6007874480e714b4293853280cf1a74702404d89fa4f12023c0bd03c231ea01ec1f700d900ae0a181ee803f14dc15d400184fa037403a80030002007c015804d007a02cc50e80470b8e586ca88941121d6136c0d181d521e5011e07f80011e02059c84b803d0166066a01ec04d003e09c413e802b1e9201d400180dd0366019c212910900e602240239061043e5d7c01e8e571bcd011e00f827100ea019c2129109085606cc026804704f2119c13e802b032e037400780990136022484d906124ee4272044c01f001e09c403a8067084a442421581b3009a011c13e802b0002000c06e961b2a225044875808909b61f7c879409b803e09c403a8067084a) (q (ReplayFast.packedGroup 6 0xb8c1ad407380e61e62049c6790f69023633c977e80ef4b64003406b91e6001a034cc7d024d01961058e7680ab185c1f7404d85c20b42023c0630231008602a80078cf2001c0108a32807704f412183848043003c0038021092a076c1f983b307920f2c00182232822427482e908b0b8657c491f40078cf2008400381f900765dfc2e495730c66003c0db92cb064500ee2e4803b009a00840038bdf0cf237dc0a9814d03f2011cab996cb04da066c2ff8d13207500ee33c8021000e07e40f581f103b600ec0d083830bee5b2cbbc8069033617fc007806506ae12c41e64069800e19e40fc85f72ae616d4319403b800e17240fc81f10cf255cc7738632800f01a4010806b0cf201dc0ed8069011a0084c4d86791a26019401d804705520ecc1f98006811b01a433c8021011a626c689829d00d50236035867900d2008403bc4ad0bee2a7403b85ff0f0901de33c80770bfe072a03bc6791bee173c1ca86ba80d701a433c8021009a011c0ed85f70c66183c1e68419070612e43ad867926a2344ca1784b51bee019471c91c90226042c220406980422f8c0d180210cf21b5c00787090b923bfcab98633043e03942da404d808e19e4026832b030217248fa404d808e19e4034819b065a569c3a5874d2f6608646fb802103b654c40268417083e02bc05380f931820684230819f096d013633c8df7008e01a40cd97b32a620cb4ad3874d043200840cf804d318248643e3963a809b011c33c806903360cb46fb97b303b6155ca98867900ca011c0108f25009a0aca034c26f008e008403497730cf237dc0078f2480d3008433c977300d237dc02381bf038a01ac1338ea31c8e0ada035c1db00d2106420981c5083e00840358861011901ae0ed80690826490c0df81b5083201ac1d9867900425dcc291861f0bfe01dc5368a8f30ee078203bc09303b501ae33c977f0042204c48b8a3300d501a613781db0042011c05c80b30cf21724b65977f04fe18cc3078069019a37dcbb98077056235fc36b915680ef01dcb8a800f01b901de0109773008e076cbd483b307e6026c21180af14fa289c15598a100ed026e18a80470042076c33c841d070605bc04682ab31360a3c04d40cd825a04bc51340698cf2008402385c90c66183cbbf81db04fe5ea42788165033e0c5419687852ee62a7425280cd04ea471403440cd8cf2187c1a282c12292450428091448167076c05980b98cf255cc2e88bd2816719c49e680210cf25dfc023826d03e607e40f796fb317a02cc51188131d0e296a059c6792efe4f3413696fb01a203540fc80470166173c14f40b38cf2008431981290dae01ac3838a0a80ef000ca0e8bbf2822392c1a240478042008c33c81cd073a0d42010c047004101b6193835706aa3652023c6791bee011a034c165057609d450d4047808e01e427b4047816619e4023845b001e17fc0ed861f00d210641e389f108d201b45e3838880d302cc33c8077008e116c00785ff0172011c0ed83f3178e01a205cc32d00c902ce023845b001e13d4059812880d3157409b8068816701dc02386792f66057c2ae859280ef19e403b819a80d30bc403440778cf202cc03b86e7008e076c00785c92ae602e41b6981b083a10640e892d3200e07ec1918a5d026d02e60ed80b3008e19e405c8d7101ea157406685c92ae6612400783f31bee5dfc319867114660d8c19181d7000e0d3c0f7903722c903d633c800f03b60fcc51990b91a1102e66b89242816717fc03bc129001e19e4bbf8df70f0a011c0ed80771f0602ccabe80f5029602e207ac6792efe37dc2e490070ce22a741918a270dca07cc03283831ff603360578390816719e4bbf8df70b920d8a03bc0770cf237dc05981b304a102ce023979d0cf25dfc6fb8785016602e637285c9153902ce02381db0cf2097c4408301051a3ccc265823110fd01de33c8df703b603642e482fc808f011c2e486792efe085c6fb81832cad01a622190a2808f011c0ed80b9019a4e1401140478cf25dfc02386e70166344c18a8076808f076c2ab86790c3e01b44d480f300d20b5c0238b4b1c3609bc9848dcc808f076c2ab80f305ae26a433c806d0a46187c07a80eb021e1dd42bd8047115e03fcb988150821f33dc64b8b2d0ed21cca07ac0f305ae19e4036937b263a20dc67b935319ba2cb43ec87ce81d7057c65240dd856e0082066c1db0cf237dc2ab8413031a0444461983b064e0a4c7f082a1056d02e60ed86791bee155c2098111021e230a023c1db0aae0a2c291861f12b61dd49a087430e821d1c31e864511624e7c44481d90172341c0f48bf51686343c023930c8173148c30f895b0e824e7c321938519ad02ce0ed85570a4619e430f8e012c2602e414580cd01ea02cc6f7813b01b902ce33c8139027602cc50380ea8277187cc3b41399886281c5e640f58cf2187c6bb987701e903362bd88af11ba40bc39a94a30e821aa403693f7019902e633c8e0103b6155c291861f19ee04e45e28bb101722ee45b98b0f0d521b2c24d83f7174e19149c28b3c827333dcb0986e709ee451c33c8e0105c6325c33c861f067a528c38788f5027230e46098c3f0d9609bc1c9864517e504e630f873319b9044638d818d1f960e3428e402180420734011810d8cf20f241a840e988be364206dc56d0761034e69d8b751a71008e2e48679021a) (ReplayFast.packedGroup 6 0x2d3c5a8803b2e4e2d140308320817b01fc0198023279e4b3402581bf18ee1afc16c81490122146c6a040918422098c41988e92f61012e03f803300464f3c63b82d916b6352c5ba8d48804701fc0a48211004602440af8b5b1a7e1ddcbc9804b1a6e15649de40918046052410880bd0312024469989271a71024605e807f169a024463b80332f0a13b406940bd812231dc3b68023029200f4bc9883511a60e9a048c07f279e00ca011cc6b00fe0524108802302be2d6c3bb804b1a6e0a0c2ac8c77277a424a025c07f02be00cc0a48507086a31dc16e84f303523472011c02300660524025803d18d22c6428385ff18ed012e03f82830ab21afc0644033812231dc025807f050600f40a480d700665e44635403381ea035c63c8c67012231dc0a4803d069601fc18e8bff06d604840198371017903d606b803d02922d343af979081af31e4025803d0eee052403f942701ae2d3c581875f16a6151c518817510ee484441b84771139035e03f834b012231dc02583ff01a3447419c96672035012e63c81cd0696012c88e833903660cbc05b8fb0809731b4025807f012231dc633877d029200f4108834b18d2249c18a8e69163205c422b91432ee61b6463780bf322e0484635865f09a102f669d872d180502466338149027e2c62045c08b022e236a045d341115e1f4c1098091023a480203fcc6d017a31140a480d118e6022c18a937500fd022e05e8c4500fe31cc068803d02924d0445c8839011603cc3ba834b26ea1aacb3e8c77042a39a458c91430db20b6c13481eb01ae072408a85ff004e319a06bd45b0f562c6463c8c7301a200f40a49341115e21a4109808b01e6001c0479593062e48940d98c6902ba102c1168473209503460688c72817b31cc05e80d18a7231e205ec149007a19149fb8c728117022c639853b007a0824046d2f525d1022e622826f18ca31cc104803d0a764ba445c88390322022c88e937481173194518816880ff09bc632406d840a0872025c34b064100ee88b8b4905b22d3200ed2d90022156400e84f9002201fc0d884a3050900762a980d1056d00461a5987925b2022ca43801d00da106401d841b1ee201d413785530ab202f407980292f420044a5e801508ba035c373808d207619fc00a845d01ea4c6c0178225118208d400286a70fce018c02540f5a01a042c8a640d78dce0af498d80d7118208d43f387ed0fe6207cb9682e7216501b6a43801d0ab2154c045987904de01d403680bd998203cc65b8c4d01c632e459081450682030410581750a4a4d92036c00f290e00742ac80f30aa6022c03a808d0076521c00e85590aa6022cc3c807525f201b4142408d98e22c640a48c6f18f21c34031866e8077521c00e85590aa60fcc96c84bd30f2148c03a92f90b16248c1549305064e01b4c8b803b0c11012e01e876902fa048c05d80cb03760cfc36896c2803b4b6404584bd30f21e0c137948700ea4be40ed81d500521bfc2f685f529da007408a81590b164e9415493bf04ae645ca5e804b034a041c98892a7087e2c8c05e8d6300260abc03280ac80970bac6aa813d254e090c9a7401da5b261e4045801d032e03d200ec2210f06521c97c81d525b261e4a76804b011609bc03a808d003a04340fe80f4821b03d40ec93111115023611092d9005261e4a76808b0f06521c97c81d50dfe01d4042804b097a03d434c811308be023419b85550fe903c659180ad039e32c4666826f027e328206dcd510b46000a058c9b90005026e66c809b164d028e322894481270db4012851108024dbc839408d830a0c4a03cc03d30be02cc13e92b10bf501ae03c801b814601dc0ee80a300ee001c0ed8165290e024c001835d0aa6104c1f98801002602340588355076601ac22d80f10046006c80386032822423c845934b212a427482e837b0bb61a0c2e182272651006e1d880db003600740c740f18146043403b40a3814600841d9832104c200a41e583c9000605ec1119411213a4174475908a8147001c0ee80a2807f1c9401f85870b32348a040c3210102029c0da8335067209dc181829505ee03c2028c00328223fa4780908b00a242720a5c2610641028610682e31d9a2dd4050814b277a374200bc643002d078621c953d2b8103ae0fb80ea80c307dc03041d983ee2ea20d2c1f70349022e0fb808a83af07dc4c741d183ee0d820e7c1f70475072e0fb8346837f07dc28c41b783ee0cc20dac1f70cb901a60fb8068836707dc6fe41a783ee0c220cfc1f72105066e0fb9002831b07dc0f2418b83ee2cfa0c4c1f71a79060e0fb8b5682df07dc682415f83ee35320a9c1f713dd05360fb89ec829707dc6fd413b8182082c225413981c2507a078c61d01e1046694b8d9e8223414c666410f8792178408740ff82a203fc18c812680e714fc9cb8072821f5bec1364079800e003c051807900620772085c89120d903e6202801281eb003ca7781b081bb195c30e40cf8ece1b2c2678885285102fe2aa89a080c30364921982903ca01842fb80f105320b12048c541268222bc46e87d3115a208c45c876b067a6374a048173034e1c3c41480910e621a143c780cf017e0ed204bc09707e60372072c3bb20b102fe05f818a81bb02dc00940d5812e004a068d715036103360ad925c817309ec0af40558eae0152051c00f014502ce33181ce8137)))) (q (q (ReplayFast.packedGroup 6 0xdb40048cfd195e266467b40cb86da002459940bd802a0f1c19083cb001e17fc06380210b9a025405f80bd070630c406580230656288c4e28bc7047a095417740c7802a0f2c96c83c70642513c06380d701aa03cc2ff800f0042032c01180d901ba335c6518cd519a25ba459240dd807a02cc321837d0cda0f3c467842711ba154c9788caf195a329411b8ca681b30c5400f40d581e602dc06a803d1942330c3968cce81af00541e597852a0e23f405540c7807a00541e383cb25b20c84a2785ff02a2049c09280ed018e5e14095827d033a02b2063d2d9024e054407981552dd204aa00ac01526fa30c4063800f26fa025405f802300a609bc1968b33025600f45968b17014603ca029c315064202940e980532485031e007937d012a0c5400a92d91862008c05580a52f0a11240e940a5807a2c7c06e812a805f171411a87eb118a1fbc3d687e70ffa0264a7094cf29a6559409c4015802a13f40118015018e177c014937d012a04a42e696bf017e40e401780d7064207443c18971290e02942a9874881af098413780130d462c4c8368901229500be17f8102802b4df401480bf012a173400a8a01005e004419094ed05ee0a0c19a8295067100be00a8a010c7a17b4035803d26fa00a405f9039097a173401180d715da0f1402c8439248648d406c8427005e148c16681b71976018c09940d786da008c00a8a010c7a00f425e80d7289e0c840db97b306de5bb465d813318b203041e140d78c7a00f406b832105ca011c290969f2dda402a06bc03d04de5ecc0db836f2dda32ec0998d0b078500562f686ff0e0e4df401480bf0b9a1d5c17a80d7246a00544fe9773034e004427a40ddaf222c9206cd81b15de0374b4c40cb8212008a05dc6e70bfe003c15e977307a206a402c814f000e22a47fa836d118204f41198c310fda207c174914707723c9a02cc5ff2ee60f4402c94bc815f322c5998cf7070233f2053cb1718ba02861c08c46812300f464f8f6b06d22c82023c03d04b6510c8c4915d08ae011c654405789de015a03ccc8301d5015e27994bd277e016402b821b1c42091a016c02d09e613b41e583c9289e0ecc137809100f20d940934079807a02cc04d85fb018605b4035801300060f3c212807881370ecc035823881235114895403f994a026c670403b82a202ec0954031807a05446578cfd0a0e335a016c02904de00fc81c84f309da00c401d821b005a4e642ac80af014e1d943a6809101422c4c36d91ca81432bec29780d9166632bc0508cfc812351142978ce2805b13cc13784ed005a00f405980ab194a51146708cd901220552016c03b09e600fc018826f207213b44708201005a6144086402d85be09cc81c8d29005a020c2b4403b816e13cc01f826f2072023c2768bdf007a03cc01d8ca519c60554964894d2752336ca138cd0807700ec07a82b4817702ec09280cf019500fe13780fd022640e427680b7054e2f7c014803f0aa6043201fc02901fa02dc2798bdf007e02fa07ec02909da071c08990390382286c22f8191076603f2089c4f309da00f4a228ce119b2329459381550166024201fc33507e640e409882ed05fe0ce41468043064209845898afb201a1594089906721b244e446a803f225a21e489b4113aa22417c83b854f107a1ff4985822920d6181c43c9074819f1aa4067408b82e61da42a0808a80c300f458991a504fa0184bd5886f0bf50146028941c81b3036432f89d90379043622e81b082170814101812a820f07d400940fd800625641a940f588be06c206bc619042e2c12069c2b3004503464b88022819317b42fa87f905220d8a05fc2b7004502f661880ab80822c8a03ec02300e72f7c022808904320cb4c3a95a710a2070c0d6812d0e9a1d2c03981f900fa0b0c13c86db05f60fcc0078f25006604242d485af0b421a740cd8a4904e20bcc1d98bc709ee0dfc9264073835a070c02281ff00e606845e384f70156003c42d40738386029c04180730df247a4003903909fa0ecc8874089809601fc05e818101fa1d2c188826f2b2216bc2cf910925f2001c0449875017e02f4137818101fa1d2c188959130ea38cc04a40bf8386011471595f70456042421040bd97be025e00780958576008a03fc59b0045012e1938022808300f40958097008204ac1f98b2d03b62ccc313804b166200443be8321163e17e45938927062a43ec011932d00ea148459480bf1c2a36b4595404b8046012c37383f300822cb40ed8b330c4e04ac97c8b1f0bf245ec87d8ef711022c4a025cb3302560c54011832d163e17e44938b26808304ac1f98b33220a189cc3b403383820aca011c02318ca01fc0088c770f0601ac02089b127a6012c04a8b27033e350c01e8d4900663afc386876f2ff6350436584530c8a078a04ac07f004631940089132809701fc0118c651362004435f81b323e5010603f802318ca004401dc6bf008100ce03f802318ca004463b81491a5e00f421781e280470d2c011803301a2008c09a403396b6060c019807f007631dc279877d004605241088b030ebe28c4942883716461f6442c97a506f2148c5a78b53123a4e7438688773236506c31180948077060c5ad86e700fe1afc011814916061d7c5a79683250a2aec2a3887723e2154c5a9402380660ecc0a4834b00fe008c21682d9279e31dc02580bd2d06) (q (ReplayFast.packedGroup 6 0x9e2ff802b001e3c5400d86e7007e000413782bb020a04540c394e913fa19fc3698765006243ec07f802721f100c601e8f31153e0dd401a800504ba402ca59805b230e09348b6402b807e0004137800f050212f40158b13249208cc3f387fd008601541e4802d289e427ca21912b229a5074354803080872c4c01e801b001e0aec00082610766066c3c680cf030e0bb40ee81cb0a5e193c2c0816b09f2452c0788af10c4210942a984a90452078438e90de805712f401f8001007a09bc00d800f0576045437385ff06b2077402985210cbe4b5414a82330fda207c01590fb01fe324c03180c31e4e4d64032814305cd00ae029803d1e62029400280630ed2049c091825d005500febb9828d05220004137801b001e0aec08a826100ee024404b80a3020217bc2fb92d506c608cc3f387f3049e00fc17891fd040e02c422a403fa76a00fca228042814732fc64f8b2111be32da04bc3b30f1a0dcca5e937307550246bb9828d052200f41378521017617fc0d480c9003233041208c9f1976038c57290b9008a016c516811880ef5dcc03984f9005a029a039c5210db20c3c3514055807a02cc0718c7f193e32fc59085f9102a0b3a029cc7f0122050c590402f80c60552000c02300a6022c00d809706424be4c3a802f00e61be401e800100aa451a039c07325f261d403b402f812e006c19080731c7a0ab497c800725aa08d43f6882b103e014cad3874d0eca0864c3a834b025e04540c8808b06820a0415e829128b6118c29185790df200f48a3864505ce5dcc017831f064a1c3c1669663080d014e011809700a6486c00d832125f201ec04582810146035c12292f900f600f4000864525de4aec466922f015d035e919803d01e6000409b864527ee321467a8b2d19da05d409d40a3a5f201ec0458281030e066c00f803d01e6000405780a3190a33d49a9813a819744dc902913880ef12f404584fd007a000402a809a80a7008cbb9800f012e0454045801b0502638414880cb064201cc03d92f900ee00bc5e38052805f3cc471e80d7178e44248c38faf230a459c8728405005d035e96a82330fda207c15e8d7d01ae093c1ba40d79e6254441d6907b033245b2065c32100f64be42bc40a9aee6029e4de84f6812f006c04b408981c661cc65d4055b0e647fa029c03d059661cc70d40439d9642c200dc01b0552008a00dc01b0556008a00dc0230036029c021832d016e0fcc05480028087006c61880528037006c053804300064ed4a08895907e6075407b40438006029c021808900aa008c196951107e602da02aca230361010e011804325aa0ecc11a87ed103e029c00180552a220a1481081b080ab0c8418a83f303aa02dc7aa89df0656020c143818d00aa280406540a780d6000c05385c70766010c11a93b528221fbc42280d702c6058206bcd6f1136157a053c06b014e000c06c80a901ca035c9da40a98152544206cc26b25465442053c1dd01b2010c96a82350fde2114053800301ba037c48690450086036c2a7869d088e359206fc0dd0006029c48680db2c4e577c34e84471dc5037600180a700864b5411a87ef108a03742b8902102c21954a8840dd81ba03e451596272c7a40840b040dd81ba4a9cb1a87af095d0376b1391f281b7286c66240d9800650449da895901ee4a9cc1680da81af18c44dc8896819f0b940bf803c819b1b2c0a2806c819700f4b048b1304fa17ec05282bd2f22190c061898305cd028601e80f303960b54322810b01822604085803d13a2326c5988d73284a028205ec2532725029e1f9800308561094a88982d02c10286060864506821da418d805d01ce1ec43d992bb10460f741da88dd04ca0504053405d8636030432283410ed201740508807104e23fc1a48265014f4a6412440a18fb2079c0ab9200810302dc03e8045046208bc0418080811b09bc045401f8116010401e8b2d1666007c0468539164d0106020808b16461e0c00892d90d0e4e642768b27068200f45998b2b166203cc594876f1149022e050832101a2022a050c3210116012c05e80a100fe0c82050c0a7022a316462f80a10bfe1dac6268b17004e03ba053cc5918be0c8462980a130ea03cc01e80ef0ed62c5c623833f0286135c08f80cb2646406c0ca80a6819714ec08f81de818f01ac8f240bd8642022e58b8c5f017a022c62c80ab0141022e0798c49017a00f462c831b1336265c04580ee817b00f40088c5d017a189c62780c701965fec62640cb81de17c4bb98c46818f314c26e8c55019e1a1c62b40bd98a61da462488990e6603cc3c1939903b603548bd40a7af5622bc3e9853b27fa1cfc06f80cc814303bc62e83210046029c58b803d09c6028405e87272f4d02f69b0961481430cb410980a10b3631243878b5918a5029e07983210046029c62e80bd162e266c4cb8c490636022a05ec14d02a6062c0b784e30d9d029e193859b014d02860508b1681575ecc011401f8426083c0954015817a0db40078023002a01c400f4015802a003c0118109079617fc0638021078e30c404a80ab025600f459883150ede032c190944f164a0df41d383cf11b2109c41c85232f2656945c140cb817e02541938b2714461be42d540bd801e02f4065809501ab0cb401140cb817a09bc063836d001234d40a88c5f007a61cc67b40bd817a032c00a85ff018e) (ReplayFast.packedGroup 6 0x243a00dc2e50296005400d8f6b04ba402c041803d0eea003c0a584bd2ca25bb445687410c7a208c1948023062a4a5c58f8c8d013e4d1a00dc059010e441c039801a80cf2f1c00d4047897a011a02bc05700ed014e793817900d500c602280370e4a01a2000c3b31e4e01aca10805b008a00dc06980950e4e004c000927500d216643028791006211cc033805280e701cc045404184c2010200fc261003d0186030808a805b00b404540018002024a04fc7bb0115008e1ac8022813b09840e740998756022a04bc0011bd50246000934a810f5a7c0114083800237b203bc0011bcd01c6146802280df0004834406b8002419a034c00120e501960008ff080b70004832405580023bea029c00120dd0126000905c808b000483a40438002416a01fc001214d00e60008f0a806f000483b403580023c22019c001214900c6000906a805700047804029800203a405f402580023c9c83a9077004a419c009940a804f0004836401b8002425a00cc001263d004e01b8401058e1c942cc8366801b000478587251e0d002e00090450e4a3fba001d09b0003003c001800101a607d405f400380d6005471e800b1e4e000400792d5046a1f9c3f787ed0fe6202c3d6881f000600647868f1b1db63d0c00982bf0d0a0f24ad18f3d2546003407d86ed013e548c68082e7120e251a00cc0030766005400592a32821000e00780151c7a4b5411a87e710161fbc422801900164a8c00080bf002a38f40058f27027a3c3c7af8f1d000624dc2a78f570fbe3d6a001c00b00063d7c0248f588033005471e800f25aa08d43f387f300163c9c0008f0f1e8a269c78e401380163c9c0008f0d1e36269c79a400b80d6003c01483f3004e008c000800b006602da005c03500264b5411a87ef108a0064014801b0032004c005803525aa08d43f6881f000200c200cc01300520fcc0058027006a000400c802b001e034c96a81f5046a1f9c95395ef121a5dc440587af007e4ed423980c68057009c0098029001600d4000800f01a64b540fa82350fce1fcc01597712bde11148df8ebf02ee444200cc027002600a41f9800b006a000400780d325aa07d411a816b0fce202c00c92a7088a24343d79111126e031a00cc0350026009c0058029001e4b5411a87e710161fcc00080d303ea05ac1f9802b00323c7c86083f908060edc49b91b7149a021c8e1401380520fcc013933f002500a6005803500020054014800f25aa08d43f787ed108a207c018897900163bd2018d137220242ec8d691b5057e0662014c01500620004013800b00524b5401a82350fce1fbc4228038807f440485d8937234d00e640580292296432400191f3222224dc2a791e50fbe47ba018c015001600d4000802925aa08d43f387ef0fe62114015963512f100ae89b9101231a269c85d40199fc63e4c7df8f9d1c6a3e9c0bb8fc480270db4000802a8017002c00c83f3006a51443f788450fce1ff4013803f23aa1004009804500fa08ac69480b5064201bc04182612bb643ba009c00b0025006600580150071002e0058015004e0064007803104c200d4a2887e70fe6000400183bb228e431402a910c8063000406983b30046045419081d100fa0d5c193804302362e5200cc01506e6002e0058027000200a406981f50027005400189b90025002e1d9800b007a189c002400b802a00e4000802901a60c540138015006a51443f7884507660064130826f0062099c02993d510820cec0dc800b01e6000ca88805b0052432c2a78473218e1f7c861405b807a12f42e08035009e16ec2ca85d90bae348c97896ed245e32a446888cd00ae23a42268cac80a7006413083b3004e005401a94510fce1fcc09e83b7000242fc6d087e100a6440a018c3b3003200f4013826f000200a40698315002a4f3401893d50bc2210408788652df606e43ad863d0eae03cc978869f0a4201a2018c2610002034c0fa803528a21f9c3f987fd00620edc00995dd21b642b48698055809e014e15f823e8063000406981f528a21f9c3f987fd006257748e74019800200a406983b3004e0c841ab8023064e016c02a838f011612f400a803528a21fbc3d68115007a1914029806500320d0c12581af25762334bc7922f19fa004467b4065804e00a4000810701a5014e00080d303ea0c5425e803528a21fbc3d68031077a0064029938310a9016e18396e104b2167c3974055800200a40698027011607d400a811500aa004c1a190ea80ab000406981f5062a00d4a2887e70fe600c402990ab21b2439c4d390d0807f00540014031a8a21f9c40585c100023f047cc8f95007e3e34342860706be00c2029c03528a21fbc3d6801906821fac46287e70fe61ff42e094cf29a649e404c94e10e1e05cc322922f0ed2038446684072576208c68f948905921764a1e40438026000c1dd834321e500fe2e08fc11f2a3ef4392809880633e347cf8f991f6624dc3ef8fb8805701c406940278002003c05f401babde55a482c40198182031404e4001802a008c01f800104de003c00d828100560064589924904661fb4465802700aa04042fb8031052a0be417b80bc8063006c0c394e90cfe26dc54a93b50195009e58991471e4e0ecc54f82b918160eec0d191370e4e072a00cc02b007e0004137800f00363c542ff801929d2009c7b58ae5136d006614a80bd0031))) (q (ReplayFast.packedGroup 5 0x56c060801680130014a43852300820ecc085803d0c8a00441f986870026014403e93050136056c00d80c1007a19141a0801f001200f43b48c95002e3362003c005001e0054079808d25f20c5400881dd000e4b54006801d001603c405b8018803b00f43b4812b166224fc5908b1d01825e5c02f88050e1e05cc466851510460922005c005001a0774007801501e600f425e808d0022002c08a84f92ee60b540318cbf009a31fa005c005000e002c00e802f1969002e018815d00160192006c005011a001c0ee800f007a004401a80390c4e0034392809d09f2154cbb980a0802700140088012803f00f44e88c9b284a35cc02e401b99fa32746718ceb0a5633c2009c03b02a9001e002803d0022054467e8b33085e3302000c005011a000400980070266006c00f80e328c2134c05c401b8266138c00d8124800f00140098007001e0004046803d0c8a005406080210eea125c9fb97b90a4663f40478023003e518400280ab17a1008e01e8775268e059c012402199ee001401e8769011a19140078007003633d45e397730cda47fc64288d3008a00dc38f847a8037001400785ff0efe34ac3844013800a001c0078001011a00f43228033007e004c09981510e4a0b32009c005000e003c000803f0066451c046803d0c8a0d04c388cf700261c7c0c98cf4800300140468001025600f409984bd028d000600284bd011a00f43229871165a001401e84bd011a1914c388cf7002633d4060800f000e00541a084fd0036000405491fe80370014105803d0ed2035402580f326a6006c23c8c848027001401e8769011a1914c3889c7001e001c00a92d50bfe01ec0558013062a012c079866d2f72325c9a982d7119a1b1495d882307ba017c12488f88037001401e876f2ee601fc67280cd192d005e365806c8027022401e4005800a052c00b802d00420ecc00a85f7001e006c793914700d6011401b8001008655a4009804f108e01a43d2897d201a0714040809a8037001400780150296005c016801b1626021c5899445049e025a00bc0270036005c589977300cd005e00d82e5000a0ecc0a584bd007a46940308049002e5bb200dc5ff000900260488008800b009c002814b2c122c4cbb980150f1a06acbb993d5297a02640389372800b00f40a5801b005201540028015001e01ac01b80430046011c029914708fe32d2023c00f006e005403585c300ea1df437f81dd008a00c431387270b062b9c02d806f010a0262011c023035100a600d80750296005400780290352020c7b54029802a008c7b5807900ae00a2011c08700e5006e003801b00aa011400a800f00d600dc02380530026) (q (ReplayFast.packedGroup 1 0x4b64002808d007a191400092f901aa03cc25e834101a2004400a800f000e13b402083c9005600240ed80b70006006404d81d7199e02b46488cc70222) (ReplayFast.packedGroup 0 0x50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34715 : (runProg 6 (evenMask 217) (s34715,get4 s34715 0) p34715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h40 h76 h82 h84 h86 h88 h92 h104 h106 h116 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34715 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,Z7097,(R u1 Z3 1)⟩,⟨Z758,(R (R Z4420 u26 26) u126 126),Z7848,Z758⟩,⟨Z1941,(R (R Z5108 u26 26) u106 106),Z1941,Z1941⟩,⟨(R u116 Z2694 116),(R Z5870 u126 126),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z226 65),Z3708,(R Z7251 u82 82),(R u65 Z226 65)⟩,⟨Z1235,Z4680,Z1235,Z1235⟩,⟨Z2151,(R (R Z5343 u22 22) u86 86),Z2151,Z2151⟩,⟨(R u49 Z2914 49),(R Z6470 u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,Z7595,(R u65 Z434 65)⟩,⟨Z1479,(R (R (R Z4905 u22 22) u76 76) u86 86),Z1479,Z1479⟩,⟨Z2300,Z5432,Z2300,Z2300⟩,⟨(R u116 Z3108 116),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z647 79),Z4160,Z7722,(R u79 Z647 79)⟩,⟨Z1737,(R Z5007 u76 76),Z1737,Z1737⟩,⟨Z2492,Z5730,Z2492,Z2492⟩,⟨(R u127 Z3298 127),Z6896,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3586,Z7127,(R u65 Z27 65)⟩,⟨(R u79 Z794 79),Z4476,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1971 u104 104),Z5161,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2755,(R Z6026 u68 68),Z2755,Z2755⟩⟩,⟨⟨(R Z273 u22 22),Z3743,(R Z7282 u82 82),(R Z273 u22 22)⟩,⟨Z1283,(R Z4733 u76 76),Z1283,Z1283⟩,⟨Z2214,(R (R Z5364 u22 22) u86 86),Z2214,Z2214⟩,⟨Z2965,Z6562,Z2965,Z2965⟩⟩,⟨⟨Z474,Z4000,(R Z7637 u92 92),Z474⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R (R Z4942 u22 22) u76 76) u86 86),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2347,(R Z5532 u26 26),Z2347,Z2347⟩,⟨Z3188,(R (R Z6818 u68 68) u92 92),Z3188,Z3188⟩⟩,⟨⟨Z692,(R (R (R Z4260 u22 22) u26 26) u86 86),(R (R Z7753 u40 40) u104 104),Z692⟩,⟨Z1798,(R Z5027 u76 76),Z1798,Z1798⟩,⟨(R u113 Z2527 113),Z5759,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3355,(R Z6974 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R (R Z7154 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R Z4564 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2027 u104 104),(R Z5189 u126 126),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2811 63),Z6126,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3774,(R Z7368 u83 83),(R u15 Z308 15)⟩,⟨Z1345,(R (R Z4784 u22 22) u86 86),Z1345,Z1345⟩,⟨Z2244,(R (R (R Z5381 u22 22) u86 86) u126 126),Z2244,Z2244⟩,⟨(R Z3015 u106 106),(R (R Z6646 u40 40) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4060 u22 22) u76 76) u86 86),(R (R (R Z7660 u40 40) u92 92) u104 104),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4964 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2364,(R (R Z5566 u26 26) u106 106),Z2364,Z2364⟩,⟨(R u63 Z3238 63),(R Z6846 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z714,(R (R Z4294 u22 22) u86 86),(R (R Z7781 u40 40) u104 104),Z714⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5048 u76 76),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u49 Z2548 49),Z5805,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,Z7000,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z154,Z3665,(R (R (R Z7195 u40 40) u82 82) u104 104),Z154⟩,⟨Z1129,(R Z4624 u106 106),Z1129,Z1129⟩,⟨(R Z2134 u106 106),(R (R (R Z5327 u22 22) u26 26) u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2855,Z6315,Z2855,Z2855⟩⟩,⟨⟨Z364,Z3849,(R Z7430 u92 92),Z364⟩,⟨Z1404,(R (R Z4819 u26 26) u106 106),Z1404,Z1404⟩,⟨Z2260,(R (R (R Z5401 u22 22) u86 86) u106 106),Z2260,Z2260⟩,⟨(R u127 Z3062 127),(R Z6726 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z581,(R Z4114 u76 76),Z7689,Z581⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4982 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2399 u106 106) u126 126),Z5615,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨(R u127 Z3261 127),(R Z6869 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4336,(R (R Z7818 u40 40) u104 104),(R u15 Z735 15)⟩,⟨Z1900,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1900,Z1900⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z5843 u106 106),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3464,Z7032,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3543,(R Z7107 u92 92),(R u1 Z8 1)⟩,⟨(R u15 Z762 15),Z4432,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1946 u40 40),(R (R Z5114 u26 26) u126 126),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2719 49),(R (R Z5967 u68 68) u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3719,(R Z7256 u82 82),(R u65 Z237 65)⟩,⟨(R Z1259 u26 26),Z4694,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2155,(R (R Z5350 u22 22) u86 86),Z2155,Z2155⟩,⟨(R u49 Z2930 49),Z6494,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,Z7607,(R u65 Z446 65)⟩,⟨Z1491,(R Z4910 u76 76),Z1491,Z1491⟩,⟨Z2319,Z5462,Z2319,Z2319⟩,⟨(R Z3120 u92 92),(R (R Z6762 u68 68) u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z658 79),Z4172,Z7729,(R u79 Z658 79)⟩,⟨Z1761,(R (R Z5011 u76 76) u126 126),Z1761,Z1761⟩,⟨Z2503,(R Z5735 u106 106),Z2503,Z2503⟩,⟨Z3318,(R Z6907 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,Z7132,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4488 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1975,Z5167,Z1975,Z1975⟩,⟨Z2774,Z6058,Z2774,Z2774⟩⟩,⟨⟨Z284,Z3749,(R Z7288 u82 82),Z284⟩,⟨Z1320,(R Z4740 u76 76),Z1320,Z1320⟩,⟨Z2223,(R (R Z5369 u22 22) u86 86),Z2223,Z2223⟩,⟨Z2977,Z6587,Z2977,Z2977⟩⟩,⟨⟨(R Z484 u26 26),Z4020,(R Z7642 u92 92),(R Z484 u26 26)⟩,⟨Z1529,(R (R (R Z4946 u22 22) u76 76) u86 86),Z1529,Z1529⟩,⟨Z2351,(R Z5540 u26 26),Z2351,Z2351⟩,⟨Z3196,(R (R Z6824 u68 68) u92 92),Z3196,Z3196⟩⟩,⟨⟨Z696,(R (R Z4268 u22 22) u86 86),Z7758,Z696⟩,⟨Z1812,(R Z5034 u76 76),Z1812,Z1812⟩,⟨(R u113 Z2531 113),(R (R Z5773 u106 106) u126 126),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,Z6982,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z7159,(R u65 Z70 65)⟩,⟨Z1038,Z4578,Z1038,Z1038⟩,⟨Z2084,(R (R Z5315 u22 22) u86 86),Z2084,Z2084⟩,⟨(R u63 Z2823 63),(R (R Z6143 u40 40) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3817,(R (R (R Z7381 u40 40) u83 83) u104 104),(R u15 Z320 15)⟩,⟨Z1356,(R (R Z4788 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2248,(R (R Z5386 u22 22) u86 86),Z2248,Z2248⟩,⟨(R u63 Z3023 63),(R (R Z6651 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4078 u76 76),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z4969 u26 26) u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2368,(R (R (R Z5571 u26 26) u106 106) u126 126),Z2368,Z2368⟩,⟨(R u63 Z3247 63),(R Z6852 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z718,(R (R Z4300 u22 22) u86 86),Z7793,Z718⟩,⟨(R u116 Z1852 116),(R (R Z5053 u76 76) u126 126),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z5813 u126 126),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3434,Z7012,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3672,(R (R Z7229 u82 82) u92 92),(R Z165 u20 20)⟩,⟨(R u88 Z1159 88),Z4636,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2139,(R (R (R Z5331 u22 22) u26 26) u86 86),Z2139,Z2139⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),Z6346,(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3860,(R (R Z7446 u40 40) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z4842 u106 106),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2264,(R (R Z5406 u22 22) u86 86),Z2264,Z2264⟩,⟨Z3075,(R Z6737 u68 68),Z3075,Z3075⟩⟩,⟨⟨Z586,(R (R Z4126 u22 22) u86 86),Z7693,Z586⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4986 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5636 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6876 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4352,(R (R Z7823 u40 40) u104 104),(R u79 Z742 79)⟩,⟨Z1918,(R (R Z5085 u22 22) u86 86),Z1918,Z1918⟩,⟨(R u116 Z2679 116),(R Z5848 u106 106),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3489,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3559,(R Z7113 u92 92),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R Z4444 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1957,(R Z5141 u106 106),Z1957,Z1957⟩,⟨(R u113 Z2733 113),(R Z5991 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z249,Z3729,(R Z7268 u82 82),Z249⟩,⟨Z1265,(R Z4708 u126 126),Z1265,Z1265⟩,⟨Z2159,(R (R Z5354 u22 22) u86 86),Z2159,Z2159⟩,⟨(R u113 Z2946 113),Z6510,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z3911 u22 22) u86 86),(R (R Z7616 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1497,(R Z4918 u76 76),Z1497,Z1497⟩,⟨Z2329,(R Z5509 u26 26),Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R (R Z6773 u68 68) u83 83),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,Z4184,Z7743,Z671⟩,⟨Z1770,(R Z5016 u76 76),Z1770,Z1770⟩,⟨(R u49 Z2510 49),Z5741,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R (R (R Z6925 u40 40) u83 83) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R (R Z7138 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4510 u126 126),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1993,(R Z5175 u106 106),Z1993,Z1993⟩,⟨(R Z2800 u126 126),(R (R Z6075 u40 40) u104 104),(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨(R Z294 u86 86),Z3760,(R (R Z7333 u83 83) u92 92),(R Z294 u86 86)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4747 u76 76),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2235,(R (R Z5373 u22 22) u86 86),Z2235,Z2235⟩,⟨(R Z2989 u26 26),(R (R Z6630 u40 40) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z506 u76 76),Z4032,(R Z7646 u92 92),(R Z506 u76 76)⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R (R Z4950 u22 22) u76 76) u86 86),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2355,(R (R Z5550 u26 26) u126 126),Z2355,Z2355⟩,⟨Z3200,(R (R (R Z6832 u40 40) u68 68) u104 104),Z3200,Z3200⟩⟩,⟨⟨Z704,(R (R Z4276 u22 22) u86 86),Z7764,Z704⟩,⟨Z1817,(R (R Z5038 u76 76) u106 106),Z1817,Z1817⟩,⟨(R u113 Z2535 113),Z5784,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3392,Z6990,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,Z7165,(R u1 Z92 1)⟩,⟨Z1063,(R Z4596 u106 106),Z1063,Z1063⟩,⟨Z2108,(R (R Z5319 u22 22) u86 86),Z2108,Z2108⟩,⟨(R u127 Z2837 127),Z6162,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3828,Z7413,(R u79 Z340 79)⟩,⟨Z1366,(R (R (R Z4792 u22 22) u86 86) u106 106),Z1366,Z1366⟩,⟨Z2252,(R (R (R Z5390 u22 22) u86 86) u106 106),Z2252,Z2252⟩,⟨(R u63 Z3037 63),Z6674,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4088 u76 76),(R Z7674 u92 92),(R u79 Z556 79)⟩,⟨(R Z1630 u24 24),(R (R Z4973 u26 26) u76 76),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2373,Z5599,Z2373,Z2373⟩,⟨(R u127 Z3251 127),(R Z6857 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z722,(R (R Z4307 u22 22) u86 86),(R (R Z7801 u40 40) u104 104),Z722⟩,⟨Z1873,(R (R Z5073 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u113 Z2573 113),(R Z5827 u126 126),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3451,(R (R Z7017 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3686,(R (R Z7233 u82 82) u92 92),(R u1 Z199 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4648 u126 126),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2143,(R (R (R Z5335 u22 22) u26 26) u86 86),Z2143,Z2143⟩,⟨(R u116 Z2886 116),(R (R Z6422 u40 40) u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z406,Z3866,(R (R Z7468 u40 40) u104 104),Z406⟩,⟨Z1455,(R Z4861 u106 106),Z1455,Z1455⟩,⟨Z2276,(R (R (R Z5411 u22 22) u86 86) u126 126),Z2276,Z2276⟩,⟨(R Z3093 u52 52),(R Z6742 u68 68),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z591,(R Z4136 u26 26),Z7700,Z591⟩,⟨Z1726,(R Z4991 u76 76),Z1726,Z1726⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5692 u106 106) u126 126),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),(R Z6884 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4360,(R (R Z7829 u40 40) u104 104),(R u79 Z747 79)⟩,⟨Z1923,Z5094,Z1923,Z1923⟩,⟨(R u116 Z2684 116),Z5853,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3496,(R Z7051 u82 82),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z7118,(R u65 Z23 65)⟩,⟨(R u79 Z787 79),Z4460,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1967,Z5152,Z1967,Z1967⟩,⟨(R u113 Z2744 113),(R Z6006 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3737,(R (R (R Z7274 u40 40) u82 82) u104 104),(R Z268 u22 22)⟩,⟨Z1274,(R Z4720 u126 126),Z1274,Z1274⟩,⟨Z2197,(R (R Z5360 u22 22) u86 86),Z2197,Z2197⟩,⟨(R u113 Z2955 113),Z6546,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z463,(R (R Z3987 u22 22) u86 86),Z7629,Z463⟩,⟨Z1504,(R (R (R (R Z4938 u22 22) u26 26) u76 76) u86 86),Z1504,Z1504⟩,⟨Z2342,(R Z5518 u26 26),Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R Z6789 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,(R (R Z4254 u22 22) u86 86),(R (R Z7748 u40 40) u104 104),Z688⟩,⟨Z1789,(R Z5021 u76 76),Z1789,Z1789⟩,⟨(R u49 Z2518 49),(R Z5752 u126 126),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,Z6961,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,Z7148,(R u1 Z40 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4546,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2015,Z5179,Z2015,Z2015⟩,⟨(R (R Z2804 u86 86) u126 126),Z6098,(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨(R Z298 u86 86),Z3764,(R Z7356 u83 83),(R Z298 u86 86)⟩,⟨(R Z1339 u82 82),(R (R Z4752 u22 22) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2240,(R (R Z5377 u22 22) u86 86),Z2240,Z2240⟩,⟨Z3006,(R (R Z6636 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R Z510 u106 106),(R Z4050 u76 76),(R Z7651 u92 92),(R Z510 u106 106)⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z4955 u76 76),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨Z2360,(R (R Z5559 u26 26) u106 106),Z2360,Z2360⟩,⟨(R u63 Z3233 63),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z709,(R (R Z4284 u22 22) u86 86),(R (R Z7776 u40 40) u104 104),Z709⟩,⟨Z1827,(R Z5043 u76 76),Z1827,Z1827⟩,⟨(R u113 Z2540 113),(R Z5798 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,Z6995,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3658,Z7172,(R u65 Z129 65)⟩,⟨(R Z1071 u86 86),Z4612,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2125,(R (R Z5323 u22 22) u86 86),Z2125,Z2125⟩,⟨(R u127 Z2847 127),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3832,(R Z7424 u92 92),(R u79 Z346 79)⟩,⟨(R Z1390 u92 92),(R (R Z4796 u22 22) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2256,(R (R (R Z5397 u22 22) u86 86) u106 106),Z2256,Z2256⟩,⟨(R u127 Z3051 127),(R (R Z6719 u68 68) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z569,(R Z4100 u76 76),(R Z7683 u92 92),Z569⟩,⟨(R Z1655 u92 92),(R (R Z4977 u26 26) u76 76),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2389,Z5604,Z2389,Z2389⟩,⟨(R u127 Z3256 127),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4316 u26 26),Z7811,(R u15 Z728 15)⟩,⟨Z1894,(R (R Z5077 u22 22) u86 86),Z1894,Z1894⟩,⟨(R u49 Z2609 49),(R Z5838 u106 106),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3456,Z7022,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3701,(R (R (R Z7241 u40 40) u82 82) u104 104),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4664 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2147,(R (R (R (R Z5339 u22 22) u26 26) u86 86) u126 126),Z2147,Z2147⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z6454 u92 92),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3875,Z7485,(R u1 Z415 1)⟩,⟨Z1467,(R Z4885 u106 106),Z1467,Z1467⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z5415 u22 22) u86 86),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3097 u52 52),(R (R (R Z6748 u68 68) u82 82) u83 83),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u15 Z631 15),Z4146,(R (R Z7714 u40 40) u104 104),(R u15 Z631 15)⟩,⟨Z1733,(R Z5003 u76 76),Z1733,Z1733⟩,⟨(R Z2476 u40 40),Z5708,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3274 63),Z6892,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4392 u26 26),Z7836,(R u79 Z751 79)⟩,⟨Z1931,(R Z5103 u26 26),Z1931,Z1931⟩,⟨(R u116 Z2690 116),Z5860,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3505,(R Z7062 u83 83),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,(R (R Z7100 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z759 15),Z4424,Z7851,(R u15 Z759 15)⟩,⟨Z1942,(R Z5109 u26 26),Z1942,Z1942⟩,⟨Z2700,(R Z5872 u126 126),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z227 65),Z3710,(R Z7252 u82 82),(R u65 Z227 65)⟩,⟨Z1247,Z4684,Z1247,Z1247⟩,⟨Z2152,(R (R (R Z5345 u22 22) u86 86) u106 106),Z2152,Z2152⟩,⟨(R u49 Z2920 49),(R Z6478 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3880,(R (R Z7598 u40 40) u104 104),(R u65 Z437 65)⟩,⟨Z1480,(R (R Z4907 u26 26) u76 76),Z1480,Z1480⟩,⟨Z2303,Z5441,Z2303,Z2303⟩,⟨Z3109,(R (R Z6758 u68 68) u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z648 79),(R Z4164 u106 106),Z7723,(R u79 Z648 79)⟩,⟨Z1751,(R Z5008 u76 76),Z1751,Z1751⟩,⟨Z2493,(R Z5732 u106 106),Z2493,Z2493⟩,⟨(R u127 Z3300 127),Z6899,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,Z7129,(R u65 Z28 65)⟩,⟨Z811,Z4480,Z811,Z811⟩,⟨(R Z1972 u104 104),(R Z5164 u126 126),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2764,Z6030,Z2764,Z2764⟩⟩,⟨⟨Z275,Z3745,(R Z7283 u82 82),Z275⟩,⟨Z1285,(R (R (R Z4735 u22 22) u76 76) u86 86),Z1285,Z1285⟩,⟨Z2217,(R (R Z5365 u22 22) u86 86),Z2217,Z2217⟩,⟨Z2966,Z6566,Z2966,Z2966⟩⟩,⟨⟨(R Z480 u26 26),Z4004,(R Z7638 u92 92),(R Z480 u26 26)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z4943 u22 22) u76 76) u86 86),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2348,(R (R Z5535 u26 26) u106 106),Z2348,Z2348⟩,⟨Z3189,(R (R Z6819 u68 68) u92 92),Z3189,Z3189⟩⟩,⟨⟨Z693,(R (R Z4262 u22 22) u86 86),Z7754,Z693⟩,⟨Z1799,(R (R Z5029 u76 76) u106 106),Z1799,Z1799⟩,⟨(R u113 Z2528 113),(R Z5768 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,(R (R (R Z6975 u40 40) u92 92) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R (R Z7156 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),Z4568,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2028 u104 104),(R Z5191 u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2814 63),Z6130,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3810,(R (R (R Z7377 u40 40) u83 83) u104 104),(R u15 Z309 15)⟩,⟨Z1349,(R (R (R Z4785 u22 22) u26 26) u86 86),Z1349,Z1349⟩,⟨Z2245,(R (R Z5382 u22 22) u86 86),Z2245,Z2245⟩,⟨(R (R Z3016 u106 106) u126 126),(R (R Z6647 u40 40) u104 104),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4070 u76 76),(R Z7665 u92 92),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z4965 u76 76) u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2365,(R (R Z5567 u26 26) u106 106),Z2365,Z2365⟩,⟨(R u63 Z3241 63),(R Z6847 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z715,(R (R Z4296 u22 22) u86 86),Z7785,Z715⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5049 u76 76),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u49 Z2549 49),Z5807,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R (R Z7002 u40 40) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z159,Z3666,(R (R (R Z7220 u40 40) u82 82) u104 104),Z159⟩,⟨(R Z1153 u24 24),Z4628,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,(R (R (R Z5328 u22 22) u26 26) u86 86),Z2135,Z2135⟩,⟨Z2859,(R (R Z6322 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z375 u40 40),Z3854,(R (R Z7437 u40 40) u104 104),(R Z375 u40 40)⟩,⟨Z1413,(R (R Z4825 u26 26) u126 126),Z1413,Z1413⟩,⟨Z2261,(R (R (R (R Z5402 u22 22) u86 86) u106 106) u126 126),Z2261,Z2261⟩,⟨(R u127 Z3063 127),(R Z6729 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z582,(R Z4116 u76 76),(R (R Z7690 u40 40) u104 104),Z582⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4983 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2400 u106 106) u126 126),Z5619,(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨(R u127 Z3263 127),(R Z6870 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4340,(R (R Z7819 u40 40) u104 104),(R u15 Z736 15)⟩,⟨Z1901,(R (R Z5082 u22 22) u86 86),Z1901,Z1901⟩,⟨(R u113 Z2632 113),(R Z5844 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,Z7036,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3553,(R Z7108 u92 92),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),Z4436,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1950 u40 40),Z5116,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2727 113),(R Z5979 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u65 Z239 65)⟩,⟨(R Z1260 u26 26),Z4696,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2156,(R (R (R Z5351 u22 22) u86 86) u126 126),Z2156,Z2156⟩,⟨(R u49 Z2932 49),Z6499,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3884,(R (R Z7612 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1494,(R Z4911 u76 76),Z1494,Z1494⟩,⟨Z2326,Z5484,Z2326,Z2326⟩,⟨Z3124,(R (R Z6763 u68 68) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),Z4174,(R (R Z7734 u40 40) u104 104),(R u79 Z659 79)⟩,⟨(R Z1762 u106 106),(R Z5012 u76 76),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2504 u104 104),(R Z5736 u106 106),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3319,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3602,Z7133,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4492,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1976 u104 104),Z5168,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2775 u22 22),Z6062,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z286,Z3756,(R Z7297 u83 83),Z286⟩,⟨Z1321,(R Z4741 u76 76),Z1321,Z1321⟩,⟨Z2224,(R (R Z5370 u22 22) u86 86),Z2224,Z2224⟩,⟨Z2979,(R (R Z6602 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R Z485 u26 26),(R Z4022 u106 106),(R Z7643 u92 92),(R Z485 u26 26)⟩,⟨Z1532,(R (R (R Z4947 u22 22) u76 76) u86 86),Z1532,Z1532⟩,⟨Z2352,(R (R Z5541 u26 26) u126 126),Z2352,Z2352⟩,⟨Z3197,(R (R Z6828 u68 68) u92 92),Z3197,Z3197⟩⟩,⟨⟨Z697,(R (R Z4270 u22 22) u86 86),Z7759,Z697⟩,⟨Z1813,(R (R Z5035 u76 76) u126 126),Z1813,Z1813⟩,⟨(R u113 Z2532 113),Z5775,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3376,Z6984,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3644,Z7161,(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1045 u22 22),Z4580,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2104,(R (R Z5316 u22 22) u86 86),Z2104,Z2104⟩,⟨(R u63 Z2824 63),Z6146,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,(R (R (R Z7382 u40 40) u83 83) u104 104),(R u79 Z328 79)⟩,⟨Z1357,(R (R Z4789 u22 22) u86 86),Z1357,Z1357⟩,⟨Z2249,(R (R Z5387 u22 22) u86 86),Z2249,Z2249⟩,⟨(R u63 Z3024 63),Z6658,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4080 u76 76),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u79 Z550 79)⟩,⟨Z1606,(R (R Z4970 u26 26) u76 76),Z1606,Z1606⟩,⟨Z2369,(R (R Z5576 u26 26) u126 126),Z2369,Z2369⟩,⟨(R u127 Z3248 127),(R Z6854 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z719,(R (R Z4302 u22 22) u86 86),(R (R Z7797 u40 40) u104 104),Z719⟩,⟨(R u116 Z1858 116),(R Z5054 u76 76),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z5818 u106 106),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3436,Z7014,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3680,(R (R Z7230 u82 82) u92 92),(R Z166 u20 20)⟩,⟨Z1171,Z4640,Z1171,Z1171⟩,⟨Z2140,(R (R (R Z5332 u22 22) u26 26) u86 86),Z2140,Z2140⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6402 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),Z3861,(R (R Z7454 u40 40) u104 104),(R u88 Z382 88)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4848 u126 126),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2265,(R (R (R Z5407 u22 22) u86 86) u126 126),Z2265,Z2265⟩,⟨Z3084,(R Z6738 u68 68),Z3084,Z3084⟩⟩,⟨⟨Z587,(R (R Z4127 u22 22) u86 86),Z7695,Z587⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4987 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5648,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6877 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4356,(R (R Z7825 u40 40) u104 104),(R u79 Z743 79)⟩,⟨Z1919,(R (R Z5086 u22 22) u86 86),Z1919,Z1919⟩,⟨(R u116 (R u84 Z2680 84) 116),(R (R Z5849 u106 106) u126 126),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3491,(R Z7047 u82 82),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3560,(R Z7114 u92 92),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),Z4448,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1958,Z5144,Z1958,Z1958⟩,⟨(R u113 Z2738 113),(R Z5998 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z251,Z3730,(R Z7270 u82 82),Z251⟩,⟨Z1267,Z4712,Z1267,Z1267⟩,⟨Z2162,(R (R Z5355 u22 22) u86 86),Z2162,Z2162⟩,⟨(R u113 Z2947 113),(R (R Z6541 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z455,(R Z3946 u106 106),(R (R Z7617 u40 40) u104 104),Z455⟩,⟨Z1499,(R Z4919 u76 76),Z1499,Z1499⟩,⟨Z2330,(R Z5510 u26 26),Z2330,Z2330⟩,⟨(R u127 Z3162 127),(R (R Z6778 u68 68) u83 83),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z676,(R Z4186 u126 126),Z7744,Z676⟩,⟨Z1786,(R Z5017 u76 76),Z1786,Z1786⟩,⟨(R u49 Z2511 49),Z5748,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R Z6930 u83 83),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z7141,(R u1 Z37 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4512 u126 126),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z1999 u40 40),(R Z5176 u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2801 u86 86) u126 126),Z6078,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨Z295,Z3761,(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),Z295⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z4748 u76 76),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2236,(R (R Z5374 u22 22) u86 86),Z2236,Z2236⟩,⟨(R Z2990 u26 26),(R (R Z6631 u40 40) u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4034,(R Z7647 u92 92),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1549 u126 126),(R (R (R (R Z4951 u22 22) u76 76) u86 86) u126 126),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨Z2356,(R Z5551 u26 26),Z2356,Z2356⟩,⟨Z3201,(R Z6834 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z705,(R (R Z4278 u22 22) u86 86),Z7765,Z705⟩,⟨Z1818,(R (R Z5039 u76 76) u106 106),Z1818,Z1818⟩,⟨(R u113 Z2536 113),(R Z5785 u126 126),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3393,Z6992,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,Z7166,(R u1 Z101 1)⟩,⟨Z1064,Z4600,Z1064,Z1064⟩,⟨Z2109,(R (R (R Z5320 u22 22) u86 86) u106 106),Z2109,Z2109⟩,⟨(R u127 Z2840 127),Z6166,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3829,Z7414,(R u79 Z341 79)⟩,⟨Z1383,(R (R Z4793 u22 22) u86 86),Z1383,Z1383⟩,⟨Z2253,(R (R Z5394 u22 22) u86 86),Z2253,Z2253⟩,⟨(R u127 Z3045 127),Z6698,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4092 u76 76),(R Z7677 u92 92),(R u79 Z557 79)⟩,⟨(R Z1631 u24 24),(R (R Z4974 u26 26) u76 76),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2376,Z5600,Z2376,Z2376⟩,⟨(R u127 Z3252 127),(R Z6859 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z723,(R (R Z4308 u22 22) u86 86),(R (R Z7802 u40 40) u104 104),Z723⟩,⟨Z1874,(R (R (R Z5074 u22 22) u26 26) u86 86),Z1874,Z1874⟩,⟨(R u113 Z2575 113),Z5828,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R (R Z7018 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3688,(R (R Z7234 u82 82) u92 92),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4652 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2144,(R (R (R Z5336 u22 22) u26 26) u86 86),Z2144,Z2144⟩,⟨(R u88 Z2889 88),(R (R Z6423 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R (R Z7469 u40 40) u104 104),(R u1 Z408 1)⟩,⟨Z1456,Z4878,Z1456,Z1456⟩,⟨Z2285,(R (R Z5412 u22 22) u86 86),Z2285,Z2285⟩,⟨Z3094,(R Z6743 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z621 15),Z4140,(R (R Z7705 u40 40) u104 104),(R u15 Z621 15)⟩,⟨Z1727,(R Z4998 u76 76),Z1727,Z1727⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5700,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),Z6888,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4364,(R (R Z7832 u40 40) u104 104),(R u79 Z748 79)⟩,⟨Z1924,Z5098,Z1924,Z1924⟩,⟨(R u116 (R u84 Z2686 84) 116),Z5857,(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3498,(R Z7052 u82 82),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,(R (R Z7121 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z788 79),Z4462,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1968,Z5153,Z1968,Z1968⟩,⟨(R u113 Z2745 113),(R Z6013 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z269,Z3739,(R (R (R Z7276 u40 40) u82 82) u104 104),Z269⟩,⟨Z1277,Z4724,Z1277,Z1277⟩,⟨Z2209,(R (R Z5361 u22 22) u86 86),Z2209,Z2209⟩,⟨(R u113 Z2956 113),Z6550,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z466,(R (R Z3988 u22 22) u86 86),(R Z7633 u92 92),Z466⟩,⟨Z1510,(R (R (R Z4939 u22 22) u76 76) u86 86),Z1510,Z1510⟩,⟨Z2343,(R Z5519 u26 26),Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R Z6808 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,(R (R Z4255 u22 22) u86 86),(R (R Z7749 u40 40) u104 104),Z689⟩,⟨Z1791,(R (R Z5022 u76 76) u106 106),Z1791,Z1791⟩,⟨(R u49 Z2524 49),(R Z5754 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R (R Z6964 u40 40) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z7150,(R u1 Z41 1)⟩,⟨Z935,Z4548,Z935,Z935⟩,⟨Z2016,Z5183,Z2016,Z2016⟩,⟨(R (R Z2805 u86 86) u126 126),Z6110,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R Z299 u86 86),Z3765,(R Z7360 u83 83),(R Z299 u86 86)⟩,⟨(R (R Z1340 u82 82) u92 92),Z4757,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2241,(R (R Z5378 u22 22) u86 86),Z2241,Z2241⟩,⟨(R (R Z3012 u106 106) u126 126),(R (R Z6638 u40 40) u104 104),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4052 u76 76),(R (R (R Z7653 u40 40) u92 92) u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4958 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2361,(R Z5560 u26 26),Z2361,Z2361⟩,⟨(R u63 Z3234 63),(R Z6842 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z710,(R (R (R Z4286 u22 22) u86 86) u106 106),(R (R Z7777 u40 40) u104 104),Z710⟩,⟨Z1833,(R Z5044 u76 76),Z1833,Z1833⟩,⟨Z2541,(R Z5800 u106 106),Z2541,Z2541⟩,⟨Z3399,Z6996,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3660,(R (R (R Z7176 u82 82) u83 83) u92 92),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1072 u86 86),Z4616,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2130 u106 106),(R (R Z5324 u22 22) u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2849 127),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z349,Z3842,(R Z7425 u92 92),Z349⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z4797 u22 22) u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2257,(R (R (R Z5398 u22 22) u86 86) u106 106),Z2257,Z2257⟩,⟨(R u127 Z3056 127),(R Z6721 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z573,(R Z4104 u76 76),(R Z7684 u92 92),Z573⟩,⟨Z1659,(R (R (R Z4978 u26 26) u76 76) u126 126),Z1659,Z1659⟩,⟨(R (R Z2395 u106 106) u126 126),Z5605,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u127 Z3257 127),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4320,Z7813,(R u15 Z730 15)⟩,⟨Z1896,(R (R Z5078 u22 22) u86 86),Z1896,Z1896⟩,⟨(R u49 Z2610 49),(R Z5839 u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,Z7026,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3703,(R Z7243 u82 82),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4668 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2148,(R (R Z5340 u22 22) u86 86),Z2148,Z2148⟩,⟨(R u88 Z2900 88),(R Z6462 u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z423 1),Z3876,(R Z7567 u92 92),(R u1 Z423 1)⟩,⟨Z1470,(R Z4887 u106 106),Z1470,Z1470⟩,⟨(R Z2293 u76 76),(R (R (R Z5416 u22 22) u86 86) u126 126),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u116 Z3099 116),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z634 15),Z4150,(R (R Z7716 u40 40) u104 104),(R u15 Z634 15)⟩,⟨Z1734,(R Z5004 u76 76),Z1734,Z1734⟩,⟨Z2477,Z5715,Z2477,Z2477⟩,⟨(R u127 Z3295 127),Z6893,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4400 u26 26),Z7839,(R u79 Z752 79)⟩,⟨Z1932,(R Z5104 u26 26),Z1932,Z1932⟩,⟨(R u116 (R u84 Z2691 84) 116),(R Z5861 u126 126),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3506,(R Z7067 u83 83),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,Z7101,(R u1 Z5 1)⟩,⟨(R u15 Z760 15),Z4426,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1943,(R Z5111 u26 26),Z1943,Z1943⟩,⟨(R u49 Z2706 49),(R Z5954 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,(R Z7253 u82 82),(R u65 Z232 65)⟩,⟨(R Z1256 u26 26),Z4688,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2153,(R (R Z5348 u22 22) u86 86),Z2153,Z2153⟩,⟨(R u49 Z2921 49),(R Z6486 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,Z7603,(R u65 Z440 65)⟩,⟨Z1481,(R Z4908 u76 76),Z1481,Z1481⟩,⟨Z2316,Z5451,Z2316,Z2316⟩,⟨(R u116 Z3111 116),(R (R Z6759 u68 68) u82 82),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u79 Z656 79),Z4168,Z7725,(R u79 Z656 79)⟩,⟨(R Z1759 u106 106),(R Z5009 u76 76),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2501 u104 104),(R Z5733 u106 106),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R Z3316 u126 126),Z6900,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R (R Z7130 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4482,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1973 u104 104),(R Z5165 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2765,Z6050,Z2765,Z2765⟩⟩,⟨⟨Z277,Z3746,(R Z7285 u82 82),Z277⟩,⟨Z1286,(R (R Z4737 u26 26) u76 76),Z1286,Z1286⟩,⟨Z2218,(R (R (R Z5366 u22 22) u86 86) u106 106),Z2218,Z2218⟩,⟨Z2971,Z6571,Z2971,Z2971⟩⟩,⟨⟨(R Z482 u26 26),Z4006,(R Z7639 u92 92),(R Z482 u26 26)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R (R Z4944 u22 22) u76 76) u86 86),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2349,(R Z5538 u26 26),Z2349,Z2349⟩,⟨Z3194,(R (R Z6820 u68 68) u92 92),Z3194,Z3194⟩⟩,⟨⟨Z694,(R (R Z4264 u22 22) u86 86),Z7755,Z694⟩,⟨Z1800,(R Z5031 u76 76),Z1800,Z1800⟩,⟨(R u113 Z2529 113),(R Z5769 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,(R Z6977 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R (R Z7157 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z1023,Z4572,Z1023,Z1023⟩,⟨Z2029,(R (R (R Z5313 u22 22) u26 26) u86 86),Z2029,Z2029⟩,⟨(R u63 Z2815 63),Z6138,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3813,(R (R (R Z7378 u40 40) u83 83) u104 104),(R u15 Z314 15)⟩,⟨Z1350,(R (R Z4786 u22 22) u86 86),Z1350,Z1350⟩,⟨Z2246,(R (R (R Z5383 u22 22) u86 86) u106 106),Z2246,Z2246⟩,⟨(R (R Z3017 u106 106) u126 126),(R (R Z6649 u40 40) u104 104),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4072 u76 76),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z4966 u26 26) u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2366,(R (R Z5568 u26 26) u106 106),Z2366,Z2366⟩,⟨(R u63 Z3244 63),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z716,(R (R Z4298 u22 22) u86 86),Z7786,Z716⟩,⟨Z1846,(R Z5051 u76 76),Z1846,Z1846⟩,⟨(R u49 Z2550 49),(R Z5810 u126 126),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,Z7007,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3668,(R (R Z7227 u82 82) u92 92),(R Z162 u20 20)⟩,⟨(R Z1154 u24 24),Z4630,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2137,(R (R (R Z5329 u22 22) u26 26) u86 86),Z2137,Z2137⟩,⟨(R (R Z2880 u40 40) u52 52),(R (R Z6323 u40 40) u104 104),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3858,Z7439,(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1415 u20 20) u26 26),Z4827,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2262,(R (R Z5404 u22 22) u86 86),Z2262,Z2262⟩,⟨Z3068,(R (R Z6731 u68 68) u82 82),Z3068,Z3068⟩⟩,⟨⟨Z583,(R (R Z4120 u76 76) u126 126),Z7691,Z583⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4984 u76 76) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5623,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R Z6873 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z739 15),(R Z4344 u106 106),(R (R Z7821 u40 40) u104 104),(R u15 Z739 15)⟩,⟨Z1905,(R (R Z5083 u22 22) u86 86),Z1905,Z1905⟩,⟨(R u113 Z2634 113),(R Z5845 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,(R (R Z7041 u82 82) u92 92),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3555,(R (R (R Z7111 u40 40) u92 92) u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z764 15),Z4440,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1955,Z5125,Z1955,Z1955⟩,⟨(R u113 Z2731 113),(R (R Z5982 u68 68) u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z244,Z3725,(R Z7264 u82 82),Z244⟩,⟨Z1262,Z4700,Z1262,Z1262⟩,⟨Z2157,(R (R Z5352 u22 22) u86 86),Z2157,Z2157⟩,⟨(R u113 Z2940 113),(R (R Z6506 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R (R Z7613 u40 40) u104 104),(R u65 Z449 65)⟩,⟨Z1495,(R Z4913 u76 76),Z1495,Z1495⟩,⟨Z2327,(R Z5487 u126 126),Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R (R Z6769 u68 68) u83 83),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4176,Z7739,(R u79 Z660 79)⟩,⟨(R Z1763 u106 106),(R (R Z5014 u76 76) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2505 u104 104),(R (R Z5737 u106 106) u126 126),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3320,(R Z6922 u83 83),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7135,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4500,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R Z5172 u106 106),Z1977,Z1977⟩,⟨(R Z2776 u22 22),(R (R Z6073 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z288,Z3758,(R Z7298 u83 83),Z288⟩,⟨Z1324,(R Z4743 u76 76),Z1324,Z1324⟩,⟨Z2229,(R (R Z5371 u22 22) u86 86),Z2229,Z2229⟩,⟨(R Z2987 u26 26),(R (R Z6603 u40 40) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z491,(R Z4024 u106 106),(R Z7644 u92 92),Z491⟩,⟨Z1538,(R (R (R Z4948 u22 22) u76 76) u86 86),Z1538,Z1538⟩,⟨Z2353,(R Z5542 u26 26),Z2353,Z2353⟩,⟨Z3198,(R Z6829 u68 68),Z3198,Z3198⟩⟩,⟨⟨Z702,(R (R Z4272 u22 22) u86 86),Z7761,Z702⟩,⟨Z1814,(R (R Z5036 u76 76) u106 106),Z1814,Z1814⟩,⟨(R u113 Z2533 113),Z5777,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,(R (R Z6985 u40 40) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3645,Z7162,Z88⟩,⟨(R Z1046 u22 22),Z4584,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2105,(R (R Z5317 u22 22) u86 86),Z2105,Z2105⟩,⟨(R u63 Z2826 63),Z6150,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3826,(R Z7387 u83 83),(R u79 Z331 79)⟩,⟨Z1361,(R (R Z4790 u22 22) u86 86),Z1361,Z1361⟩,⟨Z2250,(R (R Z5388 u22 22) u86 86),Z2250,Z2250⟩,⟨(R u63 Z3025 63),Z6666,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4084 u76 76),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u79 Z551 79)⟩,⟨(R Z1628 u24 24),(R (R Z4971 u26 26) u76 76),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2370,(R (R Z5585 u26 26) u126 126),Z2370,Z2370⟩,⟨(R u127 Z3249 127),(R Z6855 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z720,(R (R Z4304 u22 22) u86 86),(R (R Z7798 u40 40) u104 104),Z720⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5055 u76 76) u126 126),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z5819 u106 106),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3437,Z7015,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3683,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R Z167 u20 20)⟩,⟨(R Z1181 u83 83),Z4644,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2141,(R (R (R (R Z5333 u22 22) u26 26) u86 86) u106 106),Z2141,Z2141⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),Z6410,(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u88 Z393 88),Z3863,(R (R Z7461 u40 40) u104 104),(R u88 Z393 88)⟩,⟨Z1447,Z4855,Z1447,Z1447⟩,⟨Z2273,(R (R Z5408 u22 22) u86 86),Z2273,Z2273⟩,⟨Z3087,(R Z6740 u68 68),Z3087,Z3087⟩⟩,⟨⟨Z588,(R (R Z4128 u22 22) u86 86),Z7696,Z588⟩,⟨Z1712,(R Z4988 u76 76),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5650,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3268 63),(R Z6879 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4357,(R (R Z7826 u40 40) u104 104),(R u79 Z744 79)⟩,⟨Z1920,(R (R (R Z5087 u22 22) u86 86) u126 126),Z1920,Z1920⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z5850 u106 106),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3493,(R Z7048 u82 82),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R Z7116 u92 92),(R u65 Z21 65)⟩,⟨(R u15 Z768 15),Z4452,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1959,Z5146,Z1959,Z1959⟩,⟨(R u113 Z2739 113),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z258,Z3733,(R (R (R Z7272 u40 40) u82 82) u104 104),Z258⟩,⟨Z1268,Z4716,Z1268,Z1268⟩,⟨Z2189,(R (R (R Z5356 u22 22) u86 86) u106 106),Z2189,Z2189⟩,⟨(R u113 Z2952 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z459,Z3980,Z7622,Z459⟩,⟨Z1500,(R (R Z4920 u76 76) u126 126),Z1500,Z1500⟩,⟨Z2338,(R Z5511 u26 26),Z2338,Z2338⟩,⟨(R u127 Z3163 127),(R Z6783 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z679,(R Z4188 u126 126),Z7746,Z679⟩,⟨Z1787,(R Z5019 u76 76),Z1787,Z1787⟩,⟨(R u49 Z2514 49),(R Z5749 u126 126),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,Z6936,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R (R Z7145 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4514,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2001 u40 40),(R (R Z5177 u106 106) u126 126),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2802 u86 86),Z6093,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R Z296 u86 86),Z3762,(R (R (R Z7346 u40 40) u83 83) u104 104),(R Z296 u86 86)⟩,⟨(R Z1337 u92 92),(R Z4749 u76 76),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2237,(R (R (R Z5375 u22 22) u86 86) u106 106),Z2237,Z2237⟩,⟨(R Z2991 u26 26),(R (R Z6634 u40 40) u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4046 u126 126),(R Z7648 u92 92),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R Z4952 u26 26) u76 76),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2358,(R (R Z5552 u26 26) u106 106),Z2358,Z2358⟩,⟨Z3203,(R Z6839 u68 68),Z3203,Z3203⟩⟩,⟨⟨Z707,(R (R Z4280 u22 22) u86 86),Z7768,Z707⟩,⟨Z1820,(R (R Z5040 u76 76) u106 106),Z1820,Z1820⟩,⟨(R u113 Z2537 113),(R Z5796 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3394,Z6993,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3652,Z7168,(R u1 Z104 1)⟩,⟨Z1065,Z4604,Z1065,Z1065⟩,⟨Z2121,(R (R Z5321 u22 22) u86 86),Z2121,Z2121⟩,⟨(R u127 Z2841 127),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3830,(R (R Z7416 u40 40) u104 104),(R u79 Z343 79)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z4794 u22 22) u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2254,(R (R Z5395 u22 22) u86 86),Z2254,Z2254⟩,⟨(R u127 Z3049 127),(R Z6713 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4096 u76 76) u106 106),(R Z7680 u92 92),(R Z562 u76 76)⟩,⟨(R u88 Z1646 88),(R (R Z4975 u26 26) u76 76),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2378,(R Z5601 u106 106),Z2378,Z2378⟩,⟨(R u127 Z3253 127),(R Z6861 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4310 u22 22) u86 86) u126 126),Z7803,(R u15 Z726 15)⟩,⟨Z1892,(R (R Z5075 u22 22) u86 86),Z1892,Z1892⟩,⟨Z2594,Z5829,Z2594,Z2594⟩,⟨Z3454,(R (R Z7020 u40 40) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3697,(R (R Z7236 u82 82) u92 92),(R u1 Z201 1)⟩,⟨(R u88 Z1216 88),(R Z4656 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2145,(R (R (R Z5337 u22 22) u26 26) u86 86),Z2145,Z2145⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6434,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3873,(R (R Z7472 u40 40) u104 104),(R u1 Z411 1)⟩,⟨Z1464,Z4879,Z1464,Z1464⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z5413 u22 22) u86 86),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3095 u52 52),(R Z6744 u68 68),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u15 Z622 15),Z4142,Z7710,(R u15 Z622 15)⟩,⟨Z1729,(R (R Z5001 u76 76) u126 126),Z1729,Z1729⟩,⟨Z2454,(R Z5704 u126 126),Z2454,Z2454⟩,⟨(R u63 Z3272 63),(R Z6889 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4368 u126 126),Z7833,(R u79 Z749 79)⟩,⟨Z1929,(R Z5101 u126 126),Z1929,Z1929⟩,⟨(R u116 (R u84 Z2688 84) 116),Z5858,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3500,(R Z7058 u83 83),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,Z7123,(R u65 Z25 65)⟩,⟨(R u79 Z792 79),Z4464,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1969,(R Z5158 u106 106),Z1969,Z1969⟩,⟨Z2750,(R Z6014 u68 68),Z2750,Z2750⟩⟩,⟨⟨(R Z270 u22 22),Z3741,(R (R (R Z7277 u40 40) u82 82) u104 104),(R Z270 u22 22)⟩,⟨Z1280,(R Z4728 u126 126),Z1280,Z1280⟩,⟨Z2211,(R (R (R Z5362 u22 22) u86 86) u126 126),Z2211,Z2211⟩,⟨(R u113 Z2958 113),Z6551,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z470,Z3992,(R Z7634 u92 92),Z470⟩,⟨Z1516,(R (R (R Z4940 u22 22) u76 76) u86 86),Z1516,Z1516⟩,⟨Z2344,(R (R Z5520 u26 26) u126 126),Z2344,Z2344⟩,⟨(R Z3175 u126 126),(R (R (R Z6811 u40 40) u68 68) u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z690,(R (R Z4256 u22 22) u86 86),(R (R Z7750 u40 40) u104 104),Z690⟩,⟨Z1796,(R Z5023 u76 76),Z1796,Z1796⟩,⟨(R u113 Z2525 113),Z5755,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,Z6969,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R (R Z7152 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z937,(R Z4550 u126 126),Z937,Z937⟩,⟨(R Z2024 u104 104),(R Z5186 u126 126),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2806,Z6118,Z2806,Z2806⟩⟩,⟨⟨Z300,Z3767,(R Z7361 u83 83),Z300⟩,⟨Z1341,Z4764,Z1341,Z1341⟩,⟨Z2242,(R (R Z5379 u22 22) u86 86),Z2242,Z2242⟩,⟨(R Z3013 u126 126),(R (R Z6639 u40 40) u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨Z512,(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7655 u92 92),Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4962 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2362,(R Z5563 u26 26),Z2362,Z2362⟩,⟨(R u63 Z3235 63),(R Z6843 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z711,(R (R (R Z4288 u22 22) u86 86) u106 106),(R (R Z7778 u40 40) u104 104),Z711⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5045 u76 76),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u49 Z2546 49),(R (R Z5801 u106 106) u126 126),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3412,Z6997,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z146,Z3661,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z146⟩,⟨(R Z1074 u86 86),(R Z4620 u126 126),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2131 u106 106),(R (R Z5325 u22 22) u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z2850 127),(R Z6302 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z353,Z3847,(R Z7426 u92 92),Z353⟩,⟨Z1400,(R (R (R Z4798 u22 22) u86 86) u126 126),Z1400,Z1400⟩,⟨Z2258,(R (R (R Z5399 u22 22) u86 86) u106 106),Z2258,Z2258⟩,⟨(R u127 Z3057 127),(R Z6723 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z579,(R Z4108 u76 76),(R Z7687 u92 92),Z579⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4980 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2397 u106 106) u126 126),(R Z5607 u126 126),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u127 Z3258 127),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4324,Z7814,(R u15 Z731 15)⟩,⟨Z1897,(R (R Z5079 u22 22) u86 86),Z1897,Z1897⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z5841 u106 106),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3460,Z7027,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3704,(R Z7249 u82 82),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z4672 u106 106) u126 126),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2149,(R (R Z5341 u22 22) u86 86),Z2149,Z2149⟩,⟨(R u116 (R u88 Z2903 88) 116),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3877,(R (R (R Z7571 u40 40) u92 92) u104 104),(R u1 Z424 1)⟩,⟨Z1471,(R (R Z4888 u106 106) u126 126),Z1471,Z1471⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R (R Z5417 u22 22) u86 86) u126 126),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3100,(R (R Z6754 u68 68) u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z645 79),Z4152,(R (R Z7717 u40 40) u104 104),(R u79 Z645 79)⟩,⟨Z1735,(R (R Z5005 u76 76) u106 106),Z1735,Z1735⟩,⟨(R Z2478 u40 40),Z5723,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3296 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4404 u26 26),Z7842,(R u79 Z754 79)⟩,⟨Z1933,(R Z5105 u26 26),Z1933,Z1933⟩,⟨(R u116 (R u84 Z2692 84) 116),(R Z5865 u126 126),(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3517,(R Z7070 u92 92),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3542,Z7106,(R u1 Z6 1)⟩,⟨(R u15 Z761 15),Z4428,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1944,(R Z5112 u26 26),Z1944,Z1944⟩,⟨(R u49 Z2707 49),(R Z5959 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3718,(R Z7255 u82 82),(R u65 Z233 65)⟩,⟨(R Z1257 u26 26),(R Z4692 u126 126),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2154,(R (R Z5349 u22 22) u86 86),Z2154,Z2154⟩,⟨(R u49 Z2927 49),(R Z6490 u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3882,(R (R Z7605 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1482,(R Z4909 u76 76),Z1482,Z1482⟩,⟨Z2318,(R Z5453 u126 126),Z2318,Z2318⟩,⟨(R u116 Z3114 116),(R (R Z6760 u68 68) u82 82),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u79 Z657 79),Z4170,Z7726,(R u79 Z657 79)⟩,⟨(R Z1760 u106 106),(R Z5010 u76 76),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2502 u104 104),(R Z5734 u106 106),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3317,(R (R Z6905 u82 82) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,Z7131,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4484,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1974 u104 104),Z5166,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2767,(R Z6054 u92 92),Z2767,Z2767⟩⟩,⟨⟨Z282,Z3747,(R Z7286 u82 82),Z282⟩,⟨Z1287,(R Z4738 u76 76),Z1287,Z1287⟩,⟨Z2219,(R (R Z5368 u22 22) u86 86),Z2219,Z2219⟩,⟨Z2976,(R (R Z6575 u40 40) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R Z483 u26 26),Z4012,(R Z7641 u92 92),(R Z483 u26 26)⟩,⟨Z1527,(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),Z1527,Z1527⟩,⟨Z2350,(R Z5539 u26 26),Z2350,Z2350⟩,⟨Z3195,(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z695,(R (R Z4266 u22 22) u86 86),Z7757,Z695⟩,⟨Z1809,(R Z5032 u76 76),Z1809,Z1809⟩,⟨(R u113 Z2530 113),(R Z5772 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,(R Z6980 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,Z7158,(R u65 Z68 65)⟩,⟨Z1037,Z4576,Z1037,Z1037⟩,⟨Z2083,(R (R Z5314 u22 22) u86 86),Z2083,Z2083⟩,⟨(R u63 Z2820 63),(R (R Z6142 u40 40) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3814,(R (R (R Z7379 u40 40) u83 83) u104 104),(R u15 Z317 15)⟩,⟨Z1355,(R (R Z4787 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2247,(R (R Z5384 u22 22) u86 86),Z2247,Z2247⟩,⟨Z3018,(R (R Z6650 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z530 15),(R Z4076 u76 76),(R (R (R Z7668 u40 40) u92 92) u104 104),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z4968 u26 26) u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2367,(R (R Z5569 u26 26) u106 106),Z2367,Z2367⟩,⟨(R u63 Z3245 63),(R Z6850 u68 68),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z717,(R (R Z4299 u22 22) u86 86),Z7792,Z717⟩,⟨(R u116 Z1847 116),(R Z5052 u76 76),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u49 Z2551 49),Z5812,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3432,(R (R Z7009 u40 40) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3670,(R (R Z7228 u82 82) u92 92),(R Z164 u20 20)⟩,⟨(R u88 Z1158 88),Z4632,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2138,(R (R (R Z5330 u22 22) u26 26) u86 86),Z2138,Z2138⟩,⟨(R (R Z2881 u24 24) u52 52),Z6326,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3859,Z7444,(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1416 u20 20) u26 26),Z4836,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2263,(R (R Z5405 u22 22) u86 86),Z2263,Z2263⟩,⟨Z3071,(R (R Z6736 u68 68) u92 92),Z3071,Z3071⟩⟩,⟨⟨Z585,(R (R Z4125 u22 22) u86 86),Z7692,Z585⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4985 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5630,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R Z6874 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4348,(R (R Z7822 u40 40) u104 104),(R u15 Z741 15)⟩,⟨Z1912,(R (R Z5084 u22 22) u86 86),Z1912,Z1912⟩,⟨(R u116 Z2678 116),(R Z5847 u106 106),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3488,(R Z7043 u82 82),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3557,(R Z7112 u92 92),(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R Z4442 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1956,Z5134,Z1956,Z1956⟩,⟨(R u113 Z2732 113),(R Z5990 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z247,Z3726,(R (R (R Z7265 u40 40) u82 82) u104 104),Z247⟩,⟨Z1264,Z4704,Z1264,Z1264⟩,⟨Z2158,(R (R Z5353 u22 22) u86 86),Z2158,Z2158⟩,⟨(R u113 Z2943 113),(R (R Z6507 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R (R Z7614 u40 40) u104 104),(R u65 Z450 65)⟩,⟨Z1496,(R Z4917 u76 76),Z1496,Z1496⟩,⟨Z2328,(R Z5498 u126 126),Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z669,Z4180,(R (R Z7741 u40 40) u104 104),Z669⟩,⟨Z1765,(R Z5015 u76 76),Z1765,Z1765⟩,⟨(R u49 Z2509 49),Z5739,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3323,(R Z6923 u83 83),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7136,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),Z4504,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1989,(R Z5174 u106 106),Z1989,Z1989⟩,⟨(R Z2778 u22 22),(R (R Z6074 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z291,Z3759,(R (R Z7332 u83 83) u92 92),Z291⟩,⟨Z1333,(R (R Z4744 u76 76) u106 106),Z1333,Z1333⟩,⟨Z2230,(R (R (R Z5372 u22 22) u86 86) u126 126),Z2230,Z2230⟩,⟨(R Z2988 u26 26),Z6614,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z502,Z4028,(R (R (R Z7645 u40 40) u92 92) u104 104),Z502⟩,⟨(R Z1547 u86 86),(R (R (R Z4949 u22 22) u76 76) u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2354,(R (R Z5544 u26 26) u106 106),Z2354,Z2354⟩,⟨Z3199,(R Z6830 u68 68),Z3199,Z3199⟩⟩,⟨⟨Z703,(R (R Z4274 u22 22) u86 86),Z7762,Z703⟩,⟨Z1815,(R (R Z5037 u76 76) u106 106),Z1815,Z1815⟩,⟨(R u113 Z2534 113),Z5779,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,Z6987,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,Z7163,(R u1 Z91 1)⟩,⟨(R Z1048 u22 22),Z4592,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2107,(R (R Z5318 u22 22) u86 86),Z2107,Z2107⟩,⟨(R u127 Z2834 127),Z6154,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3827,(R Z7394 u83 83),(R u79 Z335 79)⟩,⟨Z1364,(R (R Z4791 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2251,(R (R (R Z5389 u22 22) u86 86) u126 126),Z2251,Z2251⟩,⟨(R u63 Z3036 63),Z6670,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4086 u76 76),(R Z7673 u92 92),(R u79 Z555 79)⟩,⟨Z1629,(R (R (R Z4972 u26 26) u76 76) u106 106),Z1629,Z1629⟩,⟨Z2372,Z5598,Z2372,Z2372⟩,⟨(R u127 Z3250 127),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z721,(R (R Z4306 u22 22) u86 86),(R (R Z7799 u40 40) u104 104),Z721⟩,⟨Z1871,(R (R Z5056 u76 76) u126 126),Z1871,Z1871⟩,⟨(R u113 Z2572 113),(R Z5821 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3439,(R (R Z7016 u40 40) u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z194,Z3684,(R (R Z7232 u82 82) u92 92),Z194⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4646 u126 126),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2142,(R (R (R Z5334 u22 22) u26 26) u86 86),Z2142,Z2142⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),Z6415,(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3864,Z7464,(R (R Z401 u68 68) u104 104)⟩,⟨Z1452,Z4857,Z1452,Z1452⟩,⟨Z2274,(R (R Z5409 u22 22) u86 86),Z2274,Z2274⟩,⟨(R Z3092 u52 52),(R (R (R Z6741 u40 40) u68 68) u104 104),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z590,Z4132,(R (R Z7698 u40 40) u104 104),Z590⟩,⟨Z1723,(R Z4989 u76 76),Z1723,Z1723⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5659,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R Z6880 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4359,(R (R Z7828 u40 40) u104 104),(R u79 Z745 79)⟩,⟨Z1922,(R Z5088 u26 26),Z1922,Z1922⟩,⟨(R u116 (R u84 Z2683 84) 116),(R (R Z5851 u106 106) u126 126),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3495,(R Z7049 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R Z7117 u92 92),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),Z4456,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1960,Z5149,Z1960,Z1960⟩,⟨(R u113 Z2743 113),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z262,Z3735,(R (R (R Z7273 u40 40) u82 82) u104 104),Z262⟩,⟨Z1273,(R Z4718 u126 126),Z1273,Z1273⟩,⟨Z2191,(R (R Z5359 u22 22) u86 86),Z2191,Z2191⟩,⟨(R u113 Z2953 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z460,(R (R Z3986 u22 22) u86 86),Z7623,Z460⟩,⟨Z1503,(R (R (R Z4937 u22 22) u76 76) u86 86),Z1503,Z1503⟩,⟨Z2340,(R Z5517 u26 26),Z2340,Z2340⟩,⟨(R u127 Z3164 127),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z682,(R (R Z4253 u22 22) u86 86),Z7747,Z682⟩,⟨Z1788,(R (R Z5020 u76 76) u126 126),Z1788,Z1788⟩,⟨(R u49 Z2515 49),Z5750,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R (R Z6939 u40 40) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,Z7147,(R u1 Z39 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4520,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2002 u40 40),Z5178,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2803 u86 86) u126 126),Z6094,(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨(R Z297 u86 86),Z3763,(R (R (R Z7355 u40 40) u83 83) u104 104),(R Z297 u86 86)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z4750 u76 76) u126 126),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2238,(R (R Z5376 u22 22) u86 86),Z2238,Z2238⟩,⟨Z2995,(R (R Z6635 u40 40) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4048 u126 126),(R Z7650 u92 92),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z4953 u76 76),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨Z2359,(R (R Z5558 u26 26) u126 126),Z2359,Z2359⟩,⟨(R u63 Z3232 63),(R Z6840 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z708,(R (R Z4282 u22 22) u86 86),Z7774,Z708⟩,⟨Z1822,(R (R (R Z5041 u76 76) u106 106) u126 126),Z1822,Z1822⟩,⟨(R u113 Z2538 113),(R Z5797 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,(R (R Z6994 u40 40) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,Z7169,(R u65 Z127 65)⟩,⟨(R Z1070 u86 86),Z4608,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2122,(R (R Z5322 u22 22) u86 86),Z2122,Z2122⟩,⟨(R u127 Z2846 127),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3831,(R Z7423 u92 92),(R u79 Z344 79)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z4795 u22 22) u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2255,(R (R (R Z5396 u22 22) u86 86) u126 126),Z2255,Z2255⟩,⟨(R u127 Z3050 127),(R (R Z6714 u68 68) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z567,(R Z4098 u76 76),(R Z7681 u92 92),Z567⟩,⟨(R u88 Z1647 88),(R (R Z4976 u26 26) u76 76),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2383,Z5603,Z2383,Z2383⟩,⟨(R u127 Z3254 127),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4312 u22 22) u86 86) u126 126),Z7807,(R u15 Z727 15)⟩,⟨Z1893,(R (R Z5076 u22 22) u86 86),Z1893,Z1893⟩,⟨(R u49 Z2607 49),Z5832,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3455,(R (R Z7021 u40 40) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3699,(R (R Z7237 u82 82) u92 92),(R u1 Z206 1)⟩,⟨(R u88 Z1217 88),(R Z4660 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2146,(R (R (R Z5338 u22 22) u26 26) u86 86),Z2146,Z2146⟩,⟨(R u116 Z2896 116),Z6442,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R (R Z7473 u40 40) u104 104),(R u1 Z414 1)⟩,⟨Z1465,(R Z4884 u106 106),Z1465,Z1465⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R (R Z5414 u22 22) u86 86) u126 126),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3096 u52 52),(R Z6747 u68 68),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u15 Z630 15),Z4144,(R (R Z7713 u40 40) u104 104),(R u15 Z630 15)⟩,⟨Z1730,(R Z5002 u76 76),Z1730,Z1730⟩,⟨(R Z2475 u40 40),(R Z5706 u126 126),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3273 63),Z6891,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4372 u26 26),Z7835,(R u79 Z750 79)⟩,⟨Z1930,(R Z5102 u26 26),Z1930,Z1930⟩,⟨(R u116 (R u84 Z2689 84) 116),(R Z5859 u126 126),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3503,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,Z7124,(R u65 Z26 65)⟩,⟨(R u79 Z793 79),Z4470,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1970,Z5159,Z1970,Z1970⟩,⟨Z2753,(R Z6015 u68 68),Z2753,Z2753⟩⟩,⟨⟨(R Z272 u22 22),Z3742,(R Z7278 u82 82),(R Z272 u22 22)⟩,⟨Z1282,(R Z4732 u126 126),Z1282,Z1282⟩,⟨Z2212,(R (R Z5363 u22 22) u86 86),Z2212,Z2212⟩,⟨Z2961,Z6554,Z2961,Z2961⟩⟩,⟨⟨Z472,(R Z3996 u26 26),(R (R (R Z7636 u40 40) u92 92) u104 104),Z472⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R (R Z4941 u22 22) u76 76) u86 86),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2345,(R (R Z5531 u26 26) u126 126),Z2345,Z2345⟩,⟨Z3182,(R Z6816 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z691,(R (R (R Z4258 u22 22) u26 26) u86 86),(R (R Z7752 u40 40) u104 104),Z691⟩,⟨Z1797,(R Z5025 u76 76),Z1797,Z1797⟩,⟨(R u113 Z2526 113),Z5757,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3353,(R Z6972 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R (R Z7153 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),Z4560,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2025 u104 104),Z5187,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2808 63),(R Z6122 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3773,(R (R (R Z7363 u40 40) u83 83) u104 104),(R u15 Z305 15)⟩,⟨Z1343,(R Z4767 u126 126),Z1343,Z1343⟩,⟨Z2243,(R (R Z5380 u22 22) u86 86),Z2243,Z2243⟩,⟨(R (R Z3014 u106 106) u126 126),(R (R Z6645 u40 40) u104 104),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4059 u22 22) u76 76) u86 86),(R Z7659 u92 92),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4963 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2363,(R (R Z5565 u26 26) u126 126),Z2363,Z2363⟩,⟨(R u63 Z3237 63),(R Z6844 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z713,(R (R Z4292 u22 22) u86 86),(R (R Z7780 u40 40) u104 104),Z713⟩,⟨(R Z1840 u40 40),(R (R Z5046 u76 76) u126 126),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2547 49),Z5803,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3415,Z6999,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z148,Z3663,(R (R Z7190 u82 82) u92 92),Z148⟩,⟨Z1075,(R Z4622 u106 106),Z1075,Z1075⟩,⟨(R Z2133 u106 106),(R (R (R Z5326 u22 22) u86 86) u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z2852 127),Z6310,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z354,Z3848,(R (R (R Z7427 u40 40) u92 92) u104 104),Z354⟩,⟨Z1401,(R Z4813 u26 26),Z1401,Z1401⟩,⟨Z2259,(R (R (R Z5400 u22 22) u86 86) u106 106),Z2259,Z2259⟩,⟨(R u127 Z3061 127),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z580,(R Z4112 u76 76),Z7688,Z580⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4981 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2398 u126 126),Z5611,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨(R u127 Z3259 127),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4332,Z7817,(R u15 Z732 15)⟩,⟨Z1899,(R (R Z5080 u22 22) u86 86),Z1899,Z1899⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z5842 u106 106) u126 126),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3463,Z7030,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3706,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u65 Z225 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4676,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2150,(R (R Z5342 u22 22) u86 86),Z2150,Z2150⟩,⟨Z2912,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z426 1),Z3878,(R (R Z7590 u40 40) u104 104),(R u1 Z426 1)⟩,⟨Z1478,(R Z4893 u126 126),Z1478,Z1478⟩,⟨Z2295,(R Z5418 u26 26),Z2295,Z2295⟩,⟨(R u116 Z3105 116),(R (R Z6755 u68 68) u82 82),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u79 Z646 79),Z4156,Z7718,(R u79 Z646 79)⟩,⟨Z1736,(R Z5006 u76 76),Z1736,Z1736⟩,⟨(R Z2479 u40 40),(R Z5725 u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3297 127),Z6895,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4408 u26 26),Z7845,(R u79 Z757 79)⟩,⟨Z1934,(R Z5107 u26 26),Z1934,Z1934⟩,⟨(R u116 (R u84 Z2693 84) 116),Z5869,(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3519,(R (R Z7075 u40 40) u104 104),Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34715 ok34715)
