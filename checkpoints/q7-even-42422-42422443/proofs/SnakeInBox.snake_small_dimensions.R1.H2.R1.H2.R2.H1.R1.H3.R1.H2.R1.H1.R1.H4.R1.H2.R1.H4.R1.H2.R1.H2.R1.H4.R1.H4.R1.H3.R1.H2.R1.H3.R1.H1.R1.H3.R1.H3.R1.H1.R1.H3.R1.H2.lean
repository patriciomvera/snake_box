import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s24184 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298086833846011674640) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 963869282075836468) (lf 57728185999369) (lf 57728185999369)) (node (lf 794703) (lf 8560054936911655288840) (lf 794703) (lf 794703)) (node (lf 68727329235005) (lf 828753594928267302) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 109960357789828) (lf 131948912050200) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325524299797) (lf 123153356161088) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798002144061472918) (lf 4026826764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3522833) (lf 8560172056890246201400) (lf 3522833) (lf 3522833))) (node (node (lf 83418980840616371454885892) (lf 1008892084880932892) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 855786745484361882) (lf 74773166129160) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725718556701) (lf 1098997064119549964) (lf 68725718556701) (lf 68725718556701)) (node (lf 3391829) (lf 9003056050843736145988) (lf 3391829) (lf 3391829))) (node (node (lf 120957017759898) (lf 1008919572671741992) (lf 120957017759898) (lf 120957017759898)) (node (lf 7047028805) (lf 1044942872669577284) (lf 7047028805) (lf 7047028805)) (node (lf 1639378441600868458) (lf 9003056024455457079316) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 900799095143333904))) (node (node (node (lf 872488965) (lf 85764591550488) (lf 872488965) (lf 872488965)) (node (lf 11142112669538808283150) (lf 100063611715638) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7583899665) (lf 1044909887320457224) (lf 7583899665) (lf 7583899665)) (node (lf 1139548161054703836) (lf 8707745999584586399782) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 13624500363) (lf 131948912214040) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 8265105225299742343240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426865737) (lf 1098969576328445964) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178789) (lf 9003056044246666379320) (lf 3178789) (lf 3178789))) (node (node (lf 12282159239) (lf 8265123215508996046876) (lf 12282159239) (lf 12282159239)) (node (lf 11658900736126696767540) (lf 105015708942348) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1843423) (lf 1098959680723779604) (lf 1843423) (lf 1843423)) (node (lf 3514795) (lf 8707836095766389784658) (lf 3514795) (lf 3514795))) (node (node (lf 1269903) (lf 119854821228584) (lf 1269903) (lf 1269903)) (node (lf 119310502109321) (lf 1062977062656868447) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177961) (lf 97860561813540) (lf 16175177961) (lf 16175177961)) (lf 702640714760290320))) (node (node (node (lf 4764803079) (lf 113254932480024) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 1008908577555513402) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 7748542312855034740744) (lf 48933972369429) (lf 48933972369429)) (node (lf 1958111) (lf 8560172049193664806954) (lf 1958111) (lf 1958111))) (node (node (lf 13892706439) (lf 900805692213231644) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558581) (lf 8855401038958056620110) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626072694811) (lf 1062950674377408524) (lf 67626072694811) (lf 67626072694811)) (node (lf 3277107) (lf 1044950569250865212) (lf 3277107) (lf 3277107))) (node (node (lf 6107144219) (lf 1080962874132037672) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 129755190755340) (lf 565315) (lf 565315)) (node (lf 942187) (lf 8117396136133673811988) (lf 942187) (lf 942187)) (lf 3178869)) (node (node (lf 10805813393) (lf 963865983540953134) (lf 10805813393) (lf 10805813393)) (node (lf 14631395466) (lf 1062924286097981448) (lf 14631395466) (lf 14631395466)) (node (lf 13724936101522781667380) (lf 120952453562404) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 7600869285471334072336))) (node (node (node (lf 40133852209159) (lf 1008905279020367896) (lf 40133852209159) (lf 40133852209159)) (node (lf 31339638579221) (lf 1008919572671742016) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 747678904554258444) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304157569248) (lf 9003056040948131495986) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 10403094675) (lf 8264952078723155656732) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023593) (lf 1135030259721961556) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510321755) (lf 945864778902454284) (lf 6510321755) (lf 6510321755)) (node (lf 3522881) (lf 8117477227315245695044) (lf 3522881) (lf 3522881))) (node (node (lf 18143888187405) (lf 113254932676648) (lf 18143888187405) (lf 18143888187405)) (node (lf 117661570236615) (lf 882810542271004722) (lf 117661570236615) (lf 117661570236615)) (node (lf 66528037642281) (lf 8707754996888236507156) (lf 66528037642281) (lf 66528037642281)) (lf 3441021)) (node (node (lf 88859811084653856798556166) (lf 900818886352961588) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 761869) (lf 882780298319003656) (lf 761869) (lf 761869)) (node (lf 113643749955258445950812216) (lf 1098989367538040868) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1008885487811166224)))) (node (node (node (node (lf 90119) (lf 1080943082922999824) (lf 90119) (lf 90119)) (node (lf 10994736881380318601250) (lf 1135006070466052148) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 5302198289) (lf 828737102253850632) (lf 5302198289) (lf 5302198289)) (node (lf 114852675792889672658288700) (lf 8560118003799113007142) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1006739467) (lf 963880277192015896) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025331) (lf 138546787582016) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106603593) (lf 118753161674764) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293461) (lf 8560181064089500958776) (lf 3293461) (lf 3293461))) (node (node (lf 98966516703378) (lf 7600959364060951412764) (lf 98966516703378) (lf 98966516703378)) (node (lf 9224227823600260169882) (lf 945830694914506760) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 1099005860212703244) (lf 139103053766813) (lf 139103053766813)) (node (lf 3424599) (lf 9002983994349209714758) (lf 3424599) (lf 3424599))) (node (node (lf 270359) (lf 117653516222504) (lf 270359) (lf 270359)) (node (lf 57729259970569) (lf 1098986069003329604) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211023) (lf 882796790993436708) (lf 7584211023) (lf 7584211023)) (lf 981863889643962384))) (node (node (node (lf 1409392645) (lf 900805692213133336) (lf 1409392645) (lf 1409392645)) (node (lf 11745452175) (lf 1135007169977974838) (lf 11745452175) (lf 11745452175)) (node (lf 50033618231379) (lf 7453367386077380771848) (lf 50033618231379) (lf 50033618231379)) (node (lf 1007727) (lf 8707773021182350671910) (lf 1007727) (lf 1007727))) (node (node (lf 9887580933094851559428) (lf 1080981565829988376) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101717107859607) (lf 8855419050058031251528) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287234073) (lf 828760191729549324) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309861) (lf 945863679390810172) (lf 3309861) (lf 3309861))) (node (node (lf 13745439023113) (lf 9298239962830412316700) (lf 13745439023113) (lf 13745439023113)) (node (lf 532543) (lf 107758515421196) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 8560036929110215540756) (lf 1843297) (lf 1843297)) (node (lf 3309923) (lf 9003002015344788996178) (lf 3309923) (lf 3309923))) (node (node (lf 1564823) (lf 1135030259721961512) (lf 1564823) (lf 1564823)) (node (lf 972888033719779464) (lf 666607512983797768) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7852679219) (lf 1062947375842476068) (lf 7852679219) (lf 7852679219)) (lf 79169132494864))) (node (node (node (lf 10134560903) (lf 131948911853592) (lf 10134560903) (lf 10134560903)) (node (lf 92487031319405306755432466) (lf 9298122885732774887482) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135158341) (lf 8560235080896750436360) (lf 64327135158341) (lf 64327135158341)) (node (lf 8658067577) (lf 7231952437086679138354) (lf 8658067577) (lf 8658067577))) (node (node (lf 1140957193) (lf 1008892084880736284) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558553) (lf 1080977168320561230) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139091) (lf 118753161871372) (lf 138003542139091) (lf 138003542139091)) (node (lf 3359031) (lf 1062968266563715132) (lf 3359031) (lf 3359031))) (node (node (lf 10537361547) (lf 100059853537320) (lf 10537361547) (lf 10537361547)) (node (lf 11953868501719538221060) (lf 882810540257738772) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1908933) (lf 972858889278554132) (lf 1908933) (lf 1908933)) (lf 3252619)) (node (node (lf 303139) (lf 1135002771931168814) (lf 303139) (lf 303139)) (node (lf 893003) (lf 666607515668217864) (lf 893003) (lf 893003)) (node (lf 2023543) (lf 891820483057057828) (lf 2023543) (lf 2023543)) (lf 8264952072126085890064))) (node (node (node (lf 40134926016521) (lf 100059853537304) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325524299827) (lf 117653516222528) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215151126) (lf 891794094777597964) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 909828284765143096) (lf 3260675) (lf 3260675))) (node (node (lf 14161207443) (lf 837755296893321244) (lf 14161207443) (lf 14161207443)) (node (lf 12416630964) (lf 8855446079352376918102) (lf 12416630964) (lf 12416630964)) (node (lf 51133398294557) (lf 972888576092618764) (lf 51133398294557) (lf 51133398294557)) (node (lf 3260741) (lf 8117513256112264724548) (lf 3260741) (lf 3260741))) (node (node (lf 51131384569877) (lf 131948912050216) (lf 51131384569877) (lf 51131384569877)) (node (lf 1646665) (lf 107764957872188) (lf 1646665) (lf 1646665)) (node (lf 13282160193960348811304) (lf 7969939277134040809492) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3383707)) (node (node (lf 12215238823) (lf 1080962874132135988) (lf 12215238823) (lf 12215238823)) (node (lf 7315431437) (lf 1044909887320260616) (lf 7315431437) (lf 7315431437)) (node (lf 8389615707) (lf 990910671452045348) (lf 8389615707) (lf 8389615707)) (lf 7600959357463881646096)))) (node (node (node (node (lf 1106053) (lf 963849493148254224) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 8855419039062914973748) (lf 11745452171) (lf 11745452171)) (node (lf 794697) (lf 8117396129536604045320) (lf 794697) (lf 794697)) (node (lf 139105067180253) (lf 972868784883204134) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2885804043) (lf 1135017065582231576) (lf 2885804043) (lf 2885804043)) (node (lf 134152768102578) (lf 8855365006862502707272) (lf 134152768102578) (lf 134152768102578)) (node (lf 66526963769431) (lf 134148203511820) (lf 66526963769431) (lf 66526963769431)) (node (lf 3490073) (lf 9002956965054864048184) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 9298059818845317169180) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 105013292728332) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232520860) (lf 828743699055018004) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3359067) (lf 8707809069770579001418) (lf 3359067) (lf 3359067))) (node (node (lf 188431) (lf 8053751848) (lf 188431) (lf 188431)) (node (lf 57730333745161) (lf 1004421477716131914) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194287) (lf 1044926379994693668) (lf 16175194287) (lf 16175194287)) (lf 1134986279256260624))) (node (node (node (lf 4630683653) (lf 85769960259608) (lf 4630683653) (lf 4630683653)) (node (lf 96218744414351) (lf 1080966172667019322) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222074355730) (lf 8560172030501967134728) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2105591) (lf 9002983976757023670310) (lf 2105591) (lf 2105591))) (node (node (lf 5301739535) (lf 123153356161048) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418983) (lf 9298167929425630068808) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509769) (lf 101159096745996) (lf 123709622509769) (lf 123709622509769)) (node (lf 3309863) (lf 1062957271447273532) (lf 3309863) (lf 3309863))) (node (node (lf 48932092846089) (lf 95663149137960) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564859) (lf 115461539381260) (lf 1564859) (lf 1564859)) (node (lf 123709890961569) (lf 6789203541226405904404) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309929) (lf 8707854113463434182744) (lf 3309929) (lf 3309929))) (node (node (lf 2214830097) (lf 819750795330633774) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 74770817318920) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 945857082320945188) (lf 2007157) (lf 2007157)) (lf 963849490866176016))) (node (node (node (lf 13355835527) (lf 95663149137944) (lf 13355835527) (lf 13355835527)) (node (lf 102816619585683) (lf 1135009369001230394) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672078421) (lf 8707836055084459556872) (lf 64327672078421) (lf 64327672078421)) (node (lf 8658034801) (lf 990889780730888242) (lf 8658034801) (lf 8658034801))) (node (node (lf 87970662170760) (lf 783712102706954268) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524279136281) (lf 1080981565829988436) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855819) (lf 134148203708428) (lf 138003407855819) (lf 138003407855819)) (node (lf 3506491) (lf 1098999263142838332) (lf 3506491) (lf 3506491))) (node (node (lf 14698111123) (lf 102258876825640) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768226848834) (lf 107764957872164) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 134156258181316) (lf 1098959680723976212) (lf 134156258181316) (lf 134156258181316)) (lf 3449251)) (node (node (lf 1315079681179164706) (lf 819754096281436212) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 5033730061) (lf 8117233999950018412552) (lf 5033730061) (lf 5033730061)) (node (lf 16577650871) (lf 990899676335603748) (lf 16577650871) (lf 16577650871)) (lf 837748699823554576))) (node (node (node (lf 79791760605869319544422404) (lf 1008908577555300376) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538930286629) (lf 8053751872) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748119) (lf 990873288056143884) (lf 119311441748119) (lf 119311441748119)) (node (lf 3350935) (lf 1044936275599523896) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 8264979100320919928860) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 9298167939321234718810) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 1098989367538040844) (lf 6510321749) (lf 6510321749)) (node (lf 3211591) (lf 8117540277710028996676) (lf 3211591) (lf 3211591))) (node (node (lf 85837127663781805736280076) (lf 109956800512040) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 891820484734795844) (lf 40136939708425) (lf 40136939708425)) (node (lf 16108036296) (lf 9002956945263654748180) (lf 16108036296) (lf 16108036296)) (lf 5637668899)) (node (node (lf 22542605918217) (lf 8265042163909842763828) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717255) (lf 747672308961034248) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980598971) (lf 1044956066809085988) (lf 16980598971) (lf 16980598971)) (lf 8855337954478412857360)))) (node (node (node (node (lf 1204359) (lf 9298167898639304491024) (lf 1204359) (lf 1204359)) (node (lf 1933482) (lf 9298167918430513791028) (lf 1933482) (lf 1933482)) (node (lf 794641) (lf 882780298319200264) (lf 794641) (lf 794641)) (node (lf 9445872513900345131228) (lf 7453367402570055188518) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11476787339) (lf 113257751363608) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796967) (lf 1008916274136907848) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882073) (lf 945847186716147724) (lf 66526426882073) (lf 66526426882073)) (node (lf 3490077) (lf 8560280143281303289912) (lf 3490077) (lf 3490077))) (node (node (lf 5838675991) (lf 1080949679992766492) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311925) (lf 6375637004) (lf 68723839311925) (lf 68723839311925)) (node (lf 794719) (lf 972858889278357524) (lf 794719) (lf 794719)) (node (lf 3318163) (lf 8707908148962381332554) (lf 3318163) (lf 3318163))) (node (node (lf 1319063) (lf 117655797940264) (lf 1319063) (lf 1319063)) (node (lf 128107668906183) (lf 1044953867785855064) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129856946281) (lf 882798990016725028) (lf 62129856946281) (lf 62129856946281)) (lf 702640711002193936))) (node (node (node (lf 13221666949) (lf 100059182333976) (lf 13221666949) (lf 13221666949)) (node (lf 1433745) (lf 900822185693216826) (lf 1433745) (lf 1433745)) (node (lf 14631461010) (lf 7969885227341442498568) (lf 14631461010) (lf 14631461010)) (node (lf 2056439) (lf 9003074048749571244070) (lf 2056439) (lf 2056439))) (node (node (lf 13892722831) (lf 138546787581976) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925142) (lf 1008919572671791182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866687688) (lf 945857082320945164) (lf 123159866687688) (lf 123159866687688)) (node (lf 3244331) (lf 990902974870536252) (lf 3244331) (lf 3244331))) (node (node (lf 84628054252200188107210760) (lf 900818886352863272) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11806492703664705601592) (lf 122610042732556) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564941984) (lf 828743699323617300) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375473) (lf 9003074076237361938520) (lf 3375473) (lf 3375473))) (node (node (lf 4362346521) (lf 900815588623450158) (lf 4362346521) (lf 4362346521)) (node (lf 120410416439435) (lf 945830694041518088) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528305913909) (lf 1062950674377408548) (lf 66528305913909) (lf 66528305913909)) (lf 1134986279256391696))) (node (node (node (lf 7305658333200028598407) (lf 98960341893144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102266796662930) (lf 1080973869248479296) (lf 102266796662930) (lf 102266796662930)) (node (lf 64327403610133) (lf 8707908112678497615880) (lf 64327403610133) (lf 64327403610133)) (node (lf 8657838145) (lf 9002902918560800620594) (lf 8657838145) (lf 8657838145))) (node (node (lf 3422773267) (lf 7379508363183486566428) (lf 3422773267) (lf 3422773267)) (node (lf 31339638497305) (lf 1080983764853276756) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956933029609626) (lf 990899676335603724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408193) (lf 7969885260326791331908) (lf 3408193) (lf 3408193))) (node (node (lf 8043618171440365453450) (lf 1080966172666970152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 882810541465698342) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 8117450179329202356244) (lf 1908841) (lf 1908841)) (lf 3219847)) (node (node (lf 1368103) (lf 8264979113515059462196) (lf 1368103) (lf 1368103)) (node (lf 761925) (lf 747672307484622856) (lf 761925) (lf 761925)) (node (lf 66528306077753) (lf 1044943972181000228) (lf 66528306077753) (lf 66528306077753)) (lf 927820693310537744))) (node (node (node (lf 110510650499205) (lf 113254932676632) (lf 110510650499205) (lf 110510650499205)) (node (lf 64325255864357) (lf 117655797940288) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 91262015537164) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244301) (lf 7453367412465659838520) (lf 3244301) (lf 3244301))) (node (node (lf 46732801155093) (lf 900805692213428252) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550600218) (lf 1135039055815180400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321693) (lf 1098993765584617484) (lf 6510321693) (lf 6510321693)) (node (lf 3162451) (lf 8560280149878373056580) (lf 3162451) (lf 3162451))) (node (node (lf 121506840682645) (lf 109959216431144) (lf 121506840682645) (lf 121506840682645)) (node (lf 57730333745223) (lf 945863680263340100) (lf 57730333745223) (lf 57730333745223)) (node (lf 8255266859) (lf 9002983966861419020308) (lf 8255266859) (lf 8255266859)) (lf 79167521751056)) (node (node (lf 57727112241161) (lf 927840484922605620) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998050958) (lf 8560036922513145774088) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727732019261) (lf 1099008059235991588) (lf 68727732019261) (lf 68727732019261)) (lf 7896134284241535614992))))) (node (node (node (node (node (lf 90117) (lf 963849490866536464) (lf 90117) (lf 90117)) (node (lf 10920940896786378440712) (lf 1008905279020630068) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 925775) (lf 7231925392399170682888) (lf 925775) (lf 925775)) (node (lf 68726792364093) (lf 7231952430489609371686) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 109960827576454) (lf 8053587992) (lf 109960827576454) (lf 109960827576454)) (node (lf 64324987297813) (lf 1135030259721961536) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 107756703219724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178773) (lf 8707746009480191049784) (lf 3178773) (lf 3178773))) (node (node (lf 99516339626131) (lf 1080949679992602652) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126004372998078634) (lf 882810539452432392) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389369885) (lf 1044956066809085964) (lf 8389369885) (lf 8389369885)) (node (lf 3539285) (lf 9003074065242245660740) (lf 3539285) (lf 3539285))) (node (node (lf 120956816408724) (lf 1080977167783411752) (lf 120956816408724) (lf 120956816408724)) (node (lf 4899512329) (lf 1062957277017636932) (lf 4899512329) (lf 4899512329)) (node (lf 1974509) (lf 9003074038853966594068) (lf 1974509) (lf 1974509)) (lf 927820693310210064))) (node (node (node (lf 1409359877) (lf 810733698323546136) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 8855337975369133785142) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7584096273) (lf 1062924286098374664) (lf 7584096273) (lf 7584096273)) (node (lf 1153060609204256988) (lf 9002893904764476096550) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 909820593553129611) (lf 8053751832) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 101717107957927) (lf 8855401035659521736776) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972287513) (lf 828755793682972684) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195173) (lf 9003074058645175894072) (lf 3195173) (lf 3195173))) (node (node (lf 14429642887) (lf 9298140883638609985564) (lf 14429642887) (lf 14429642887)) (node (lf 11658900734477227950108) (lf 12818284556) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1827035) (lf 7231871355800711905300) (lf 1827035) (lf 1827035)) (node (lf 3539297) (lf 9002984000946279481426) (lf 3539297) (lf 3539297))) (node (node (lf 1564827) (lf 1135026961187029032) (lf 1564827) (lf 1564827)) (node (lf 128106595131529) (lf 1099005860212703295) (lf 128106595131529) (lf 128106595131529)) (node (lf 17248952553) (lf 882803388063301668) (lf 17248952553) (lf 17248952553)) (lf 9297861653864642740240))) (node (node (node (lf 2617368583) (lf 5637472280) (lf 2617368583) (lf 2617368583)) (node (lf 92484965266054652776169490) (lf 1080966172667183162) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 51132995625029) (lf 8560199052099731406856) (lf 51132995625029) (lf 51132995625029)) (node (lf 1958079) (lf 8117540263416377835562) (lf 1958079) (lf 1958079))) (node (node (lf 13892968591) (lf 85767544438812) (lf 13892968591) (lf 13892968591)) (node (lf 31339772813337) (lf 8855446074954330406990) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357961242) (lf 1098979471933243404) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309875) (lf 1098993765584617532) (lf 3309875) (lf 3309875))) (node (node (lf 6107389979) (lf 98964099989544) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 129749620613132) (lf 581699) (lf 581699)) (node (lf 13060808272824844697634) (lf 8707691946493453205524) (lf 13060808272824844697634) (lf 13060808272824844697634)) (lf 3277173)) (node (node (lf 15100813469) (lf 1008901980485746734) (lf 15100813469) (lf 15100813469)) (node (lf 119860593516682) (lf 1098953083653816328) (lf 119860593516682) (lf 119860593516682)) (node (lf 13724936103172250435636) (lf 127550328635428) (lf 13724936103172250435636) (lf 13724936103172250435636)) (lf 810727103401459728))) (node (node (node (lf 13745036271621) (lf 1080962874132037656) (lf 13745036271621) (lf 13745036271621)) (node (lf 64325255864371) (lf 1080977167783411776) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 828743699054886924) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3162371) (lf 9003074055346641010738) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 8855247889082935050268) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 131949449314388) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057755) (lf 1044943972181000204) (lf 68725987057755) (lf 68725987057755)) (node (lf 3547567) (lf 8560199085085080240196) (lf 3547567) (lf 3547567))) (node (node (lf 33537319477269) (lf 5637668904) (lf 33537319477269) (lf 33537319477269)) (node (lf 113263121064070) (lf 882803389875388466) (lf 113263121064070) (lf 113263121064070)) (node (lf 62129453998121) (lf 9002902902068126203924) (lf 62129453998121) (lf 62129453998121)) (lf 3506557)) (node (node (lf 88859811120682653817520134) (lf 927840484519837748) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 892941) (lf 891787497707962376) (lf 892941) (lf 892941)) (node (lf 113643491687329514818043960) (lf 972892974139195428) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 1080943082922835984)))) (node (node (node (node (lf 155655) (lf 79172890951696) (lf 155655) (lf 155655)) (node (lf 10994736874783047434250) (lf 8855401024664405458996) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7584096335) (lf 7231952413996934955016) (lf 7584096335) (lf 7584096335)) (node (lf 114852675792889672121417788) (lf 8707691956389057855526) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1812045835) (lf 1008916274136809496) (lf 1812045835) (lf 1812045835)) (node (lf 134702322573461) (lf 927851480038883400) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426882133) (lf 120952453365772) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326229) (lf 8117477220718175928376) (lf 3326229) (lf 3326229))) (node (node (lf 98966046916740) (lf 900805693018800156) (lf 98966046916740) (lf 98966046916740)) (node (lf 35738222026805) (lf 972852292678778888) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218653) (lf 1099008059235991564) (lf 139103322218653) (lf 139103322218653)) (node (lf 3490135) (lf 8707908146763358076998) (lf 3490135) (lf 3490135))) (node (node (lf 221207) (lf 119852807913512) (lf 221207) (lf 221207)) (node (lf 7047159881) (lf 1044943972181205062) (lf 7047159881) (lf 7047159881)) (node (lf 7584210991) (lf 945847186716147748) (lf 7584210991) (lf 7584210991)) (lf 1008885487810838544))) (node (node (node (lf 2483134469) (lf 85767544340504) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 900822184887844922) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020456222141603906) (lf 7748515291257270468616) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 974959) (lf 9002956955159259398182) (lf 974959) (lf 974959))) (node (node (lf 1171471) (lf 117655797940248) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 9298140907827865796680) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769369) (lf 882803388063301644) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326245) (lf 972885277557686332) (lf 3326245) (lf 3326245))) (node (node (lf 31337759285257) (lf 1134992876326813724) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 108858027065356) (lf 516155) (lf 516155)) (node (lf 6510321753) (lf 8707610881700160389140) (lf 6510321753) (lf 6510321753)) (node (lf 3342691) (lf 9003056058540317540434) (lf 3342691) (lf 3342691))) (node (node (lf 1564815) (lf 131949449314344) (lf 1564815) (lf 1564815)) (node (lf 1044945627757707400) (lf 74769206706184) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986896947) (lf 1098976173398310948) (lf 7986896947) (lf 7986896947)) (lf 900799095143464976))) (node (node (node (lf 11208302727) (lf 8053391384) (lf 11208302727) (lf 11208302727)) (node (lf 102816619602099) (lf 9298167921729048674362) (lf 102816619602099) (lf 102816619602099)) (node (lf 46734814781461) (lf 9002956938666584981512) (lf 46734814781461) (lf 46734814781461)) (node (lf 8658067569) (lf 8560118010396182773810) (lf 8658067569) (lf 8658067569))) (node (node (lf 10035172900632860393480) (lf 1080949679992406044) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023607) (lf 9298239990318203011150) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439131) (lf 120952453562380) (lf 121510733439131) (lf 121510733439131)) (node (lf 3424567) (lf 1098997064119550012) (lf 3424567) (lf 3424567))) (node (node (lf 12550643867) (lf 900819985864507432) (lf 12550643867) (lf 12550643867)) (node (lf 13490495621) (lf 882786897200971796) (lf 13490495621) (lf 13490495621)) (node (lf 2007277) (lf 990873288056471572) (lf 2007277) (lf 2007277)) (lf 3375481)) (node (node (lf 319523) (lf 1135002771931463726) (lf 319523) (lf 319523)) (node (lf 614413) (lf 7231790284410349322248) (lf 614413) (lf 614413)) (node (lf 8121147495) (lf 909834881834975268) (lf 8121147495) (lf 8121147495)) (lf 8855247882485865283600))) (node (node (node (lf 40134926082057) (lf 100063611633688) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140480991253) (lf 119852807913536) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215052822) (lf 909808493555515404) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3285391) (lf 945857082320977976) (lf 3285391) (lf 3285391))) (node (node (lf 12013756563) (lf 7379535384781250838556) (lf 12013756563) (lf 12013756563)) (node (lf 12416630964) (lf 1008923972329013334) (lf 12416630964) (lf 12416630964)) (node (lf 8389369947) (lf 990902974870536204) (lf 8389369947) (lf 8389369947)) (node (lf 3293509) (lf 8560235113882099269700) (lf 3293509) (lf 3293509))) (node (node (lf 51131384569869) (lf 8053588008) (lf 51131384569869) (lf 51131384569869)) (node (lf 4899528773) (lf 107758515421244) (lf 4899528773) (lf 4899528773)) (node (lf 13282196222757367775272) (lf 8117513229723985657876) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3408255)) (node (node (lf 11678310534) (lf 98964100087860) (lf 11678310534) (lf 11678310534)) (node (lf 7315628045) (lf 1062924286098178056) (lf 7315628045) (lf 7315628045)) (node (lf 8389615675) (lf 1044953867785797668) (lf 8389615675) (lf 8389615675)) (lf 900799095949033488)))) (node (node (node (node (lf 1138821) (lf 9298122862643030704144) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 981883682867068980) (lf 12550758539) (lf 12550758539)) (node (lf 925769) (lf 8560117987306438590472) (lf 925769) (lf 925769)) (node (lf 141304224719069) (lf 1044926379994873894) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5033287691) (lf 113255335444504) (lf 5033287691) (lf 5033287691)) (node (lf 134152566751380) (lf 927851482454802504) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287348761) (lf 828753594659684364) (lf 53332287348761) (lf 53332287348761)) (node (lf 3522841) (lf 8560262128882793775160) (lf 3522841) (lf 3522841))) (node (node (lf 1677910035) (lf 963856087936303132) (lf 1677910035) (lf 1677910035)) (node (lf 68723570860085) (lf 81370235961356) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553297944732) (lf 81367887282196) (lf 138553297944732) (lf 138553297944732)) (node (lf 3391835) (lf 8117540281008563880010) (lf 3391835) (lf 3391835))) (node (node (lf 516111) (lf 138546787287080) (lf 516111) (lf 516111)) (node (lf 119310502125765) (lf 1062960569982378058) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040714415) (lf 1062940778772611108) (lf 16040714415) (lf 16040714415)) (lf 702640709391581200))) (node (node (node (lf 4630814725) (lf 1134992876326060056) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971431) (lf 102262634971194) (lf 131403384971431) (lf 131403384971431)) (node (lf 14631485651) (lf 8707745983091911983112) (lf 14631485651) (lf 14631485651)) (node (lf 2105583) (lf 8560280133385698639910) (lf 2105583) (lf 2105583))) (node (node (lf 5301985295) (lf 1135030259721961496) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418967) (lf 1080973869785677896) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866687688) (lf 882806686598234124) (lf 123159866687688) (lf 123159866687688)) (node (lf 3326247) (lf 1098986069003108412) (lf 3326247) (lf 3326247))) (node (node (lf 84626873552489231146975240) (lf 95665565057064) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564855) (lf 115455096930316) (lf 1564855) (lf 1564855)) (node (lf 1153045214564942040) (lf 801722101559345172) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3342697) (lf 9003002018643323879512) (lf 3342697) (lf 3342697))) (node (node (lf 4362346525) (lf 837765193840148526) (lf 4362346525) (lf 4362346525)) (node (lf 6107553867) (lf 882780298318807048) (lf 6107553867) (lf 6107553867)) (node (lf 68727597867123) (lf 972878680487821348) (lf 68727597867123) (lf 68727597867123)) (lf 1008885487810969616))) (node (node (node (lf 11208417415) (lf 95665565057048) (lf 11208417415) (lf 11208417415)) (node (lf 102266796671155) (lf 927851479636181056) (lf 102266796671155) (lf 102266796671155)) (node (lf 51133264076821) (lf 9002983960264349253640) (lf 51133264076821) (lf 51133264076821)) (node (lf 8658034785) (lf 1098976173398392882) (lf 8658034785) (lf 8658034785))) (node (node (lf 1204243) (lf 6715425576528734748700) (lf 1204243) (lf 1204243)) (node (lf 35737953542185) (lf 117655797940308) (lf 35737953542185) (lf 35737953542185)) (node (lf 120410684874907) (lf 909834881834975244) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277117) (lf 1062977062656868412) (lf 3277117) (lf 3277117))) (node (node (lf 12550627467) (lf 900822184887795752) (lf 12550627467) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 107758515421220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274567) (lf 7453367392674450538516) (lf 7047274567) (lf 7047274567)) (lf 3506553)) (node (node (lf 1315073083908046852) (lf 9297978767246163886132) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 7315628107) (lf 8559955857719852957704) (lf 7315628107) (lf 7315628107)) (node (lf 16577642678) (lf 1044942872669356068) (lf 16577642678) (lf 16577642678)) (lf 8264979093723850162192))) (node (node (node (lf 79791760605869320014209030) (lf 102262634922008) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 33538930286613) (lf 138546787287104) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 1044916484389896204) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211529) (lf 1062950674377441336) (lf 3211529) (lf 3211529))) (node (node (lf 15944596496389) (lf 8855274910680699322396) (lf 15944596496389) (lf 15944596496389)) (node (lf 33539064487979) (lf 1080983765390327898) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 972892974139195404) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293511) (lf 8560262135479863541828) (lf 3293511) (lf 3293511))) (node (node (lf 85837127663780156267462668) (lf 963880277192015912) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5973286983) (lf 909834889686761540) (lf 5973286983) (lf 5973286983)) (node (lf 7315742795) (lf 8117540251321749930004) (lf 7315742795) (lf 7315742795)) (lf 109956800512035)) (node (node (lf 57727112241189) (lf 8855337974269622157364) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813078204559) (lf 7231871349203642138632) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846119099) (lf 1098999263142838308) (lf 16846119099) (lf 16846119099)) (lf 900799098364952592)))) (node (node (node (node (lf 1204363) (lf 1080943083460100112) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 1080962874669400116) (lf 1433647) (lf 1433647)) (node (lf 925713) (lf 891787497708158984) (lf 925713) (lf 925713)) (node (lf 1153060609606975724) (lf 7748515307749944885286) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 13624270987) (lf 1135020364117164056) (lf 13624270987) (lf 13624270987)) (node (lf 30239992635415) (lf 1080973869248577608) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 972868784883023884) (lf 53332287332425) (lf 53332287332425)) (node (lf 3359007) (lf 8707854095871248138296) (lf 3359007) (lf 3359007))) (node (node (lf 3691175955) (lf 85769960718364) (lf 3691175955) (lf 3691175955)) (node (lf 68723839311901) (lf 105014500835340) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 990873288056274964) (lf 778331) (lf 778331)) (node (lf 3408225) (lf 9003056054142271029322) (lf 3408225) (lf 3408225))) (node (node (lf 1319055) (lf 1135024762163740712) (lf 1319055) (lf 1319055)) (node (lf 119310502125705) (lf 1062968272133914712) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584194665) (lf 945849385739436068) (lf 7584194665) (lf 7584194665)) (lf 7379400270195359711248))) (node (node (node (lf 107762072748165) (lf 102258474024984) (lf 107762072748165) (lf 107762072748165)) (node (lf 1974447) (lf 8265042167208377647162) (lf 1974447) (lf 1974447)) (node (lf 51133264076883) (lf 8560181037701221892104) (lf 51133264076883) (lf 51133264076883)) (node (lf 2056431) (lf 9002812842170206535722) (lf 2056431) (lf 2056431))) (node (node (lf 11745222795) (lf 810733698323644444) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 1080977167783460942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034163400) (lf 972878680487821324) (lf 15034163400) (lf 15034163400)) (node (lf 3359023) (lf 1044946171204288572) (lf 3359023) (lf 3359023))) (node (node (lf 84628054252200188107194376) (lf 98961684070440) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 96718788228421268288241696) (lf 120952655151116) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1153045214564909216) (lf 7231952420594004721684) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457393) (lf 9003056064037875679324) (lf 3457393) (lf 3457393))) (node (node (lf 6509830169) (lf 8855337970971087274030) (lf 6509830169) (lf 6509830169)) (node (lf 14631420107) (lf 972852292208394248) (lf 14631420107) (lf 14631420107)) (node (lf 68727329169461) (lf 1098979471933243428) (lf 68727329169461) (lf 68727329169461)) (lf 783705505637187600))) (node (node (node (lf 1122313) (lf 900818886352863256) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 109959216431168) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 9003056017858387312648) (lf 64327672045637) (lf 64327672045637)) (node (lf 17249050865) (lf 8117513246216660074546) (lf 17249050865) (lf 17249050865))) (node (node (lf 5570256915) (lf 7600869292068403839004) (lf 5570256915) (lf 5570256915)) (node (lf 66524279119913) (lf 1135026961187029076) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956382669815962) (lf 1044942872669356044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440961) (lf 8560181070686570725444) (lf 3440961) (lf 3440961))) (node (node (lf 1286173) (lf 102262634922024) (lf 1286173) (lf 1286173)) (node (lf 118211393167559) (lf 1062954526560845862) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642343) (lf 8560172037099036901396) (lf 66528037642343) (lf 66528037642343)) (lf 3375485)) (node (node (lf 30239724216359) (lf 8855274923874838855732) (lf 30239724216359) (lf 30239724216359)) (node (lf 892997) (lf 801715503818375176) (lf 892997) (lf 892997)) (node (lf 66528305946681) (lf 1062958370958917668) (lf 66528305946681) (lf 66528305946681)) (lf 79170474868752))) (node (node (node (lf 79174032212100) (lf 5637668888) (lf 79174032212100) (lf 79174032212100)) (node (lf 64325255864341) (lf 1135024762163740736) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571270) (lf 93461307228172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293453) (lf 7748515317645549535288) (lf 3293453) (lf 3293453))) (node (node (lf 46732801187861) (lf 927827290380304412) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 12818571276) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057693) (lf 990910671452045324) (lf 68725987057693) (lf 68725987057693)) (node (lf 3277139) (lf 8707854102468317904964) (lf 3277139) (lf 3277139))) (node (node (lf 87971467575444) (lf 1135017065582231592) (lf 87971467575444) (lf 87971467575444)) (node (lf 48933166964745) (lf 972885284470063172) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181262891) (lf 8560280123490093989908) (lf 7181262891) (lf 7181262891)) (lf 810727101253746704)) (node (node (lf 31338833158153) (lf 8265069185507607035956) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998018190) (lf 8707610875103090622472) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926889492541) (lf 7231889380094826070054) (lf 70926889492541) (lf 70926889492541)) (lf 8265069165716397735952))))) (node (node (node (node (node (lf 155653) (lf 981863889644453904) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 1080962874132299828) (lf 1400875) (lf 1400875)) (node (lf 647185) (lf 8560090965708674318344) (lf 647185) (lf 647185)) (node (lf 114852675792889672658419804) (lf 7305739406784581795878) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 109960827576452) (lf 138546787123224) (lf 109960827576452) (lf 109960827576452)) (node (lf 93091568025198314593337364) (lf 131949449314368) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 111055640756236) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 9002893914660080746552) (lf 3195157) (lf 3195157))) (node (node (lf 99516339626117) (lf 85769960554524) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998078618) (lf 882780300131205128) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218715) (lf 1062970465587003404) (lf 139103322218715) (lf 139103322218715)) (node (lf 3359063) (lf 8560235114981610897478) (lf 3359063) (lf 3359063))) (node (node (lf 120957017759892) (lf 113257751363624) (lf 120957017759892) (lf 120957017759892)) (node (lf 57730333745221) (lf 1062957271447494724) (lf 57730333745221) (lf 57730333745221)) (node (lf 16980517101) (lf 828753594659684388) (lf 16980517101) (lf 16980517101)) (lf 79170474541072))) (node (node (node (lf 2483101701) (lf 837755296490422296) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 1080963973643927606) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396716473472877395984) (lf 1098953083654209544) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 1056887) (lf 7969885243834116915238) (lf 1056887) (lf 1056887))) (node (node (lf 1946263563) (lf 138546787287064) (lf 1946263563) (lf 1946263563)) (node (lf 101717107957911) (lf 963880279473832008) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865689) (lf 882798990016725004) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227941) (lf 891820483057057852) (lf 3227941) (lf 3227941))) (node (node (lf 14429905047) (lf 9298167905236374257692) (lf 14429905047) (lf 14429905047)) (node (lf 11658900736126696718364) (lf 6375833612) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1827031) (lf 7748380189865518874644) (lf 1827031) (lf 1827031)) (node (lf 3162467) (lf 8560280157574954451026) (lf 3162467) (lf 3162467))) (node (node (lf 1826971) (lf 1080987063388209192) (lf 1826971) (lf 1826971)) (node (lf 128107668906121) (lf 1099005860212703327) (lf 128107668906121) (lf 128107668906121)) (node (lf 1153054011731837160) (lf 990889780730806308) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 810727101253877776))) (node (node (node (lf 4765048839) (lf 117653515862040) (lf 4765048839) (lf 4765048839)) (node (lf 92487031319406406334308386) (lf 102262635135034) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327672045651) (lf 8707773004689676255240) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445859000902036996286) (lf 9003056036550084984874) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 7600842263877932630150) (lf 963856087935942684) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136309) (lf 1008919574282502222) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357895706) (lf 107756703416332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326259) (lf 990910671452045372) (lf 3326259) (lf 3326259))) (node (node (lf 85232590957988797898440714) (lf 1135006070465789992) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 680003) (lf 134153237331980) (lf 680003) (lf 680003)) (node (lf 1941737) (lf 9002839851673342902292) (lf 1941737) (lf 1941737)) (lf 3309941)) (node (node (lf 15100813457) (lf 1080959575597416494) (lf 15100813457) (lf 15100813457)) (node (lf 614469) (lf 666607514057605128) (lf 614469) (lf 614469)) (node (lf 16980549813) (lf 129749620326436) (lf 16980549813) (lf 16980549813)) (lf 7896017190651223769104))) (node (node (node (lf 22541666230281) (lf 98964099989528) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538661834789) (lf 113257751363648) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 81367887151116) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 882806686598266936) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 810733702887145500) (lf 14161191059) (lf 14161191059)) (node (lf 66524279021593) (lf 1135039055815114836) (lf 66524279021593) (lf 66524279021593)) (node (lf 6241869909) (lf 1098987168514752524) (lf 6241869909) (lf 6241869909)) (node (lf 3178821) (lf 8707773037675025088580) (lf 3178821) (lf 3178821))) (node (node (lf 33537050976269) (lf 117653516058664) (lf 33537050976269) (lf 33537050976269)) (node (lf 117661167575174) (lf 882810542673657912) (lf 117661167575174) (lf 117661167575174)) (node (lf 66527500509225) (lf 8560199058696801173524) (lf 66527500509225) (lf 66527500509225)) (lf 3539325)) (node (node (lf 88859811120685952352403462) (lf 98961684168756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7315628101) (lf 972852292208590856) (lf 7315628101) (lf 7315628101)) (node (lf 113643749955258445145505848) (lf 990907372917112868) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 79172890787856)))) (node (node (node (node (lf 155659) (lf 1134986279256752144) (lf 155659) (lf 155659)) (node (lf 10994736881380117200906) (lf 963869284357554228) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510206993) (lf 7305739390291907379208) (lf 6510206993) (lf 6510206993)) (node (lf 114852675792886373586534460) (lf 9002839861568947552294) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2885787659) (lf 1080973869248479256) (lf 2885787659) (lf 2885787659)) (node (lf 134702591025301) (lf 8043708267617806041160) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603545) (lf 127550328438796) (lf 48934106603545) (lf 48934106603545)) (node (lf 3375385) (lf 8707773031077955321912) (lf 3375385) (lf 3375385))) (node (node (lf 810733704834072708) (lf 8265042150715703230492) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738222026781) (lf 1044909887320743944) (lf 35738222026781) (lf 35738222026781)) (node (lf 138553499295962) (lf 747678904554389524) (lf 138553499295962) (lf 138553499295962)) (node (lf 3539287) (lf 9003056051943247773766) (lf 3539287) (lf 3539287))) (node (node (lf 221199) (lf 123151745450024) (lf 221199) (lf 221199)) (node (lf 5973286921) (lf 1062958370959122502) (lf 5973286921) (lf 5973286921)) (node (lf 7449731119) (lf 972868784883023908) (lf 7449731119) (lf 7449731119)) (lf 1080943082922508304))) (node (node (node (lf 4630618117) (lf 1008892084880637976) (lf 4630618117) (lf 4630618117)) (node (lf 11745419407) (lf 102260219052090) (lf 11745419407) (lf 11745419407)) (node (lf 102158438002440724053245970) (lf 7969876220142187741192) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 115457138689183988937637950) (lf 8560262118987189125158) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1140973575) (lf 1135024762163740696) (lf 1140973575) (lf 1140973575)) (node (lf 135802102669463) (lf 8855446071655795523656) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426767385) (lf 1044932977064558604) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162407) (lf 990899676335603772) (lf 3162407) (lf 3162407))) (node (node (lf 48929945329673) (lf 837765192095219752) (lf 48929945329673) (lf 48929945329673)) (node (lf 516151) (lf 111063492804620) (lf 516151) (lf 516151)) (node (lf 106390194929471084095537184) (lf 9002758786880050085908) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3178857) (lf 9003074072938827055186) (lf 3178857) (lf 3178857))) (node (node (lf 8191210140627507527822) (lf 1135039055815114792) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1044953874296258696) (lf 747672307484426248) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8255332403) (lf 101159096746020) (lf 8255332403) (lf 8255332403)) (lf 927820693310341136))) (node (node (node (lf 13355786375) (lf 138546786926616) (lf 13355786375) (lf 13355786375)) (node (lf 100617462112403) (lf 1080966173204283450) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135158293) (lf 8117540244724680163336) (lf 64327135158293) (lf 64327135158293)) (node (lf 8658067553) (lf 9002839868166017318962) (lf 8658067553) (lf 8658067553))) (node (node (lf 9731956873) (lf 85769960357916) (lf 9731956873) (lf 9731956873)) (node (lf 31339772715033) (lf 1135020364117508174) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003542139083) (lf 127550328635404) (lf 138003542139083) (lf 138003542139083)) (node (lf 3359035) (lf 1044956066809086012) (lf 3359035) (lf 3359035))) (node (node (lf 14698127515) (lf 1080963973643681832) (lf 14698127515) (lf 14698127515)) (node (lf 13423386756) (lf 1062930883168428052) (lf 13423386756) (lf 13423386756)) (node (lf 1941701) (lf 1044916484390223892) (lf 1941701) (lf 1941701)) (lf 3408249)) (node (node (lf 352291) (lf 6863008549512073887796) (lf 352291) (lf 352291)) (node (lf 6241738821) (lf 7748299118475156291592) (lf 6241738821) (lf 6241738821)) (node (lf 8121147479) (lf 945863679390810148) (lf 8121147479) (lf 8121147479)) (lf 810727105817378832))) (node (node (node (lf 79790579942186610048679940) (lf 102258876825624) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 64324987412517) (lf 123151745450048) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 945837291111350284) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293443) (lf 972878680487854136) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 837755298235498524) (lf 14161240211) (lf 14161240211)) (node (lf 1515702) (lf 1080981566367072342) (lf 1515702) (lf 1515702)) (node (lf 6241869853) (lf 1044946171204288524) (lf 6241869853) (lf 6241869853)) (node (lf 3342661) (lf 8707809066472044118084) (lf 3342661) (lf 3342661))) (node (node (lf 85837127537679366701088780) (lf 138546787123240) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 48933166964805) (lf 129749620613180) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196226605859799080) (lf 8560235087493820203028) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3441023)) (node (node (lf 12215181446) (lf 1135006070465888308) (lf 12215181446) (lf 12215181446)) (node (lf 1695823) (lf 1098953083654012936) (lf 1695823) (lf 1695823)) (node (lf 8255135803) (lf 1062968266563715108) (lf 8255135803) (lf 8255135803)) (lf 8043681215233716191248)))) (node (node (node (node (lf 1204357) (lf 8855446040869469945872) (lf 1204357) (lf 1204357)) (node (lf 102266259726474) (lf 8855446060660679245876) (lf 102266259726474) (lf 102266259726474)) (node (lf 598033) (lf 8707691939896383438856) (lf 598033) (lf 598033)) (node (lf 141304224653533) (lf 1062940778772791334) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2885902347) (lf 1008919572671741976) (lf 2885902347) (lf 2885902347)) (node (lf 134152768102548) (lf 9298086864632337252424) (lf 134152768102548) (lf 134152768102548)) (node (lf 66526426882121) (lf 91263491948556) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277083) (lf 8707836081472738623544) (lf 3277083) (lf 3277083))) (node (node (lf 1677910023) (lf 981870486714220572) (lf 1677910023) (lf 1677910023)) (node (lf 68723570860061) (lf 122605478772748) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553499295900) (lf 882786895388770324) (lf 138553499295900) (lf 138553499295900)) (node (lf 3473755) (lf 8707836091368343273546) (lf 3473755) (lf 3473755))) (node (node (lf 86441664369572614215221262) (lf 1008923970718318632) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 128106595147973) (lf 1044950569250971730) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957436039342) (lf 1098969576328445988) (lf 131957436039342) (lf 131957436039342)) (lf 6641530507245635469328))) (node (node (node (lf 10000343173) (lf 95660598951960) (lf 10000343173) (lf 10000343173)) (node (lf 131403384938639) (lf 1135009369000771642) (lf 131403384938639) (lf 131403384938639)) (node (lf 119861130453138) (lf 9002893888271801679880) (lf 119861130453138) (lf 119861130453138)) (node (lf 2105567) (lf 8707908129171172032550) (lf 2105567) (lf 2105567))) (node (node (lf 9731956875) (lf 131949449314328) (lf 9731956875) (lf 9731956875)) (node (lf 7010591510958326464662) (lf 9298239987019668127816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034163414) (lf 891813885987192844) (lf 15034163414) (lf 15034163414)) (node (lf 3424553) (lf 1044943972181000252) (lf 3424553) (lf 3424553))) (node (node (lf 84628054252200188107210772) (lf 837768490630152232) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564847) (lf 118760074313740) (lf 1564847) (lf 1564847)) (node (lf 1013431976714764448) (lf 7231925398996240449556) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244397) (lf 8707908156658962727000) (lf 3244397) (lf 3244397))) (node (node (lf 6509830173) (lf 95663149285422) (lf 6509830173) (lf 6509830173)) (node (lf 7181295691) (lf 891787497707765768) (lf 7181295691) (lf 7181295691)) (node (lf 68727597867093) (lf 990893079265738788) (lf 68727597867093) (lf 68727597867093)) (lf 1080943082922639376))) (node (node (node (lf 13355901063) (lf 819754091852234776) (lf 13355901063) (lf 13355901063)) (node (lf 100067639189650) (lf 109956800512064) (lf 100067639189650) (lf 100067639189650)) (node (lf 64327403610181) (lf 8560280116893024223240) (lf 64327403610181) (lf 64327403610181)) (node (lf 8658034753) (lf 8117450195821876772914) (lf 8658034753) (lf 8658034753))) (node (node (lf 3422724115) (lf 6862999529118679597084) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542169) (lf 1135024762163740756) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003407855771) (lf 945863679390810124) (lf 138003407855771) (lf 138003407855771)) (node (lf 3350935) (lf 1099005860212703292) (lf 3350935) (lf 3350935))) (node (node (lf 14698111115) (lf 102260219002920) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 129749620351012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 7748515297854340235284) (lf 7047274535) (lf 7047274535)) (lf 3539321)) (node (node (lf 10773132748219717271556) (lf 837768491032854580) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6241738765) (lf 8707529810309797806088) (lf 6241738765) (lf 6241738765)) (node (lf 66528440393833) (lf 1062957271447273508) (lf 66528440393833) (lf 66528440393833)) (lf 9297996761853464100880))) (node (node (node (lf 79791760605869320014209028) (lf 1135009369000722456) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 64325524332597) (lf 1008923970718318656) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311441649815) (lf 1062930883167813644) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 1098979471933276216) (lf 3293449) (lf 3293449))) (node (node (lf 29139004497941) (lf 837755300651417628) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558541550665770) (lf 1080987063925211232) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555767837) (lf 1044950569250865164) (lf 53332555767837) (lf 53332555767837)) (node (lf 3342663) (lf 8707836088069808390212) (lf 3342663) (lf 3342663))) (node (node (lf 85837127663781805736230924) (lf 1008916274136809512) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7047028807) (lf 909834883244310596) (lf 7047028807) (lf 7047028807)) (node (lf 7315742763) (lf 8560262109091584475156) (lf 7315742763) (lf 7315742763)) (lf 131948912214083)) (node (node (lf 31338833174537) (lf 900818889574252596) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998051014) (lf 7969741112153366380552) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138555311210682) (lf 1062977062656868388) (lf 138555311210682) (lf 138555311210682)) (lf 9298059812248247402512)))) (node (node (node (node (lf 80273610948740) (lf 9298239956233342550032) (lf 80273610948740) (lf 80273610948740)) (node (lf 25841409253391) (lf 9298239976024551850036) (lf 25841409253391) (lf 25841409253391)) (node (lf 7584096329) (lf 972852292208787464) (lf 7584096329) (lf 7584096329)) (node (lf 1153060609606975708) (lf 7969876236634862157862) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11476885643) (lf 117653516222488) (lf 11476885643) (lf 11476885643)) (node (lf 65424633258023) (lf 109959216529480) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526963769429) (lf 1044926379994693644) (lf 66526963769429) (lf 66526963769429)) (node (lf 3440927) (lf 9003002001051137835064) (lf 3440927) (lf 3440927))) (node (node (lf 12282159251) (lf 1134992876326518812) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810909) (lf 105014769303564) (lf 68723570810909) (lf 68723570810909)) (node (lf 778327) (lf 1044916484390027284) (lf 778327) (lf 778327)) (node (lf 3440993) (lf 9003074068540780544074) (lf 3440993) (lf 3440993))) (node (node (lf 1564833) (lf 1008926169741606952) (lf 1564833) (lf 1564833)) (node (lf 128106595147913) (lf 1062968266563772504) (lf 128106595147913) (lf 128106595147913)) (node (lf 13577380161132323242088) (lf 1098971775351734308) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 7600761199080276983824))) (node (node (node (lf 1105927) (lf 4295295000) (lf 1105927) (lf 1105927)) (node (lf 1974417) (lf 8855337977568157040698) (lf 1974417) (lf 1974417)) (node (lf 48933972369477) (lf 8707754990291166740488) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023663) (lf 8560118005998136262698) (lf 2023663) (lf 2023663))) (node (node (lf 13892706443) (lf 837755296490520604) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 113257751412814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 990893079265738764) (lf 1794139) (lf 1794139)) (node (lf 3162419) (lf 972892974139195452) (lf 3162419) (lf 3162419))) (node (node (lf 1946378251) (lf 963869282075574312) (lf 1946378251) (lf 1946378251)) (node (lf 11806492703664705601568) (lf 127556167467020) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876647) (lf 7748461254658811691028) (lf 876647) (lf 876647)) (node (lf 3482023) (lf 9003074078436385194076) (lf 3482023) (lf 3482023))) (node (node (lf 4362346513) (lf 9298059828740921819182) (lf 4362346513) (lf 4362346513)) (node (lf 119860593516682) (lf 990866690986311688) (lf 119860593516682) (lf 119860593516682)) (node (lf 13724936103172250681396) (lf 107756703416356) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 810727102059282448))) (node (node (node (lf 13745036271623) (lf 98961684070424) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538930286643) (lf 1135017065582231616) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995510293) (lf 9003074032256896827400) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249050849) (lf 8117540267814424346674) (lf 17249050849) (lf 17249050849))) (node (node (lf 5570453523) (lf 810733700471226396) (lf 5570453523) (lf 5570453523)) (node (lf 66524279119897) (lf 1080987063388209236) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810525) (lf 1062957271447273484) (lf 1810525) (lf 1810525)) (node (lf 3473729) (lf 9002902928456405270596) (lf 3473729) (lf 3473729))) (node (node (lf 15944730714125) (lf 1135009369000722472) (lf 15944730714125) (lf 15944730714125)) (node (lf 113812943986823) (lf 882810541734133802) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500754985) (lf 8707745989688981749780) (lf 66527500754985) (lf 66527500754985)) (lf 3391869)) (node (node (lf 30239724199943) (lf 837768494790950964) (lf 30239724199943) (lf 30239724199943)) (node (lf 565261) (lf 828737101985251336) (lf 565261) (lf 565261)) (node (lf 66527500640313) (lf 972888576092618788) (lf 66527500640313) (lf 66527500640313)) (lf 963849490866372624))) (node (node (node (lf 900799099506311300) (lf 117653516058648) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538661720085) (lf 119854821228608) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 97859890610188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3457297) (lf 7969876246530466807864) (lf 3457297) (lf 3457297))) (node (node (lf 83417800140907063963435012) (lf 85767544635420) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138001260109995) (lf 107764958093380) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369941) (lf 1044953867785797644) (lf 8389369941) (lf 8389369941)) (node (lf 3293523) (lf 9003002007648207601732) (lf 3293523) (lf 3293523))) (node (node (lf 990879889489084564) (lf 113255335444520) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729259986953) (lf 972885278027612228) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 9003001981259928535060) (lf 1941613) (lf 1941613)) (lf 837748699420622864)) (node (node (lf 57728185999397) (lf 8855364995867386429492) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092016033906830) (lf 9002758780282980319240) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329366109) (lf 801731997163995174) (lf 68727329366109) (lf 68727329366109)) (lf 8855364976076177129488))))) (node (node (node (node (node (lf 286725) (lf 1008885487811330064) (lf 286725) (lf 286725)) (node (lf 10994520702000933650442) (lf 98964100251700) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7583948873) (lf 9002812823478508863496) (lf 7583948873) (lf 7583948873)) (node (lf 114852675792889672658419772) (lf 7969822193439333613606) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1138699) (lf 109956800512024) (lf 1138699) (lf 1138699)) (node (lf 101716973740181) (lf 1135039055815114816) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348821) (lf 115454224138252) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277077) (lf 7969885253729721565240) (lf 3277077) (lf 3277077))) (node (node (lf 85771907383428) (lf 1134992876326354972) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126004372998013082) (lf 891787499385962504) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709890977949) (lf 1062977062656868364) (lf 123709890977949) (lf 123709890977949)) (node (lf 3408215) (lf 8560262136579375169606) (lf 3408215) (lf 3408215))) (node (node (lf 270363) (lf 1135020364117164072) (lf 270363) (lf 270363)) (node (lf 48933166948361) (lf 1098986074036666436) (lf 48933166948361) (lf 48933166948361)) (node (lf 2072813) (lf 91263491948580) (lf 2072813) (lf 2072813)) (lf 963849490866044944))) (node (node (node (lf 4630585349) (lf 85766202163224) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 1135007169977679926) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 7305793433487435923464) (lf 1728595) (lf 1728595)) (node (lf 1007735) (lf 7748542329347709157414) (lf 1007735) (lf 1007735))) (node (node (lf 1946296333) (lf 1008923970718318616) (lf 1946296333) (lf 1946296333)) (node (lf 135802102669491) (lf 9298122893429356281928) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769417) (lf 1044928579017981964) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260709) (lf 909834881834975292) (lf 3260709) (lf 3260709))) (node (node (lf 963870385950048390) (lf 1080949680529866780) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 107764957872140) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 7969741118750436147220) (lf 1827023) (lf 1827023)) (node (lf 3260771) (lf 8707854110164899299410) (lf 3260771) (lf 3260771))) (node (node (lf 1237135) (lf 123153356161064) (lf 1237135) (lf 1237135)) (node (lf 1044953874296258756) (lf 1099008059235991647) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7852679251) (lf 1044932977064558628) (lf 7852679251) (lf 7852679251)) (lf 837748699420753936))) (node (node (node (lf 9597689991) (lf 123151745089560) (lf 9597689991) (lf 9597689991)) (node (lf 92487031301390908245950482) (lf 1135009369000935482) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995624981) (lf 8117513223126915891208) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105473) (lf 828760191998033970) (lf 2105473) (lf 2105473))) (node (node (lf 1187857) (lf 981870486713860124) (lf 1187857) (lf 1187857)) (node (lf 35737953558569) (lf 9298167932724164952142) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439179) (lf 115454224334860) (lf 121510733439179) (lf 121510733439179)) (node (lf 3424565) (lf 1044953867785797692) (lf 3424565) (lf 3424565))) (node (node (lf 10537361555) (lf 837769590141796392) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 134148203995148) (lf 1613893) (lf 1613893)) (node (lf 2007273) (lf 882786895388966932) (lf 2007273) (lf 2007273)) (lf 3342709)) (node (node (lf 123156108116112) (lf 95665565368366) (lf 123156108116112) (lf 123156108116112)) (node (lf 761931) (lf 6124985639985762959368) (lf 761931) (lf 761931)) (node (lf 16913440948) (lf 134148203708452) (lf 16913440948) (lf 16913440948)) (lf 8043591143241168617488))) (node (node (node (lf 40133852274697) (lf 1135006070465789976) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538661834773) (lf 1135020364117164096) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106587207) (lf 882786895388639244) (lf 48934106587207) (lf 48934106587207)) (node (lf 3219847) (lf 891813885987225656) (lf 3219847) (lf 3219847))) (node (node (lf 12013723795) (lf 9297969746852769595420) (lf 12013723795) (lf 12013723795)) (node (lf 12416630964) (lf 138546787582036) (lf 12416630964) (lf 12416630964)) (node (lf 68725718605909) (lf 945866977925742604) (lf 68725718605909) (lf 68725718605909)) (node (lf 3195205) (lf 7969939303522319876164) (lf 3195205) (lf 3195205))) (node (node (lf 51129237020685) (lf 123151745286184) (lf 51129237020685) (lf 51129237020685)) (node (lf 117661570228358) (lf 882806688410271800) (lf 117661570228358) (lf 117661570228358)) (node (lf 13282196226605860044872) (lf 8707773011286746021908) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3359103)) (node (node (lf 100617059360903) (lf 1008905279020466228) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241689613) (lf 990866690986508296) (lf 6241689613) (lf 6241689613)) (node (lf 113643749955257345633878072) (lf 1098993765584617508) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1134986279256588304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855401004873196158992) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 9298122882434240004148) (lf 12550791339) (lf 12550791339)) (node (lf 7583948817) (lf 7969822176946659196936) (lf 7583948817) (lf 7583948817)) (node (lf 139105067245789) (lf 882796790993616934) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5033271307) (lf 109959216431128) (lf 5033271307) (lf 5033271307)) (node (lf 101167217918100) (lf 8265069196502723313736) (lf 101167217918100) (lf 101167217918100)) (node (lf 53332287348809) (lf 129749620129804) (lf 53332287348809) (lf 53332287348809)) (node (lf 3424537) (lf 7969939296925250109496) (lf 3424537) (lf 3424537))) (node (node (lf 98966516703364) (lf 8855337961075482624028) (lf 98966516703364) (lf 98966516703364)) (node (lf 68723839311931) (lf 1062924286098661384) (lf 68723839311931) (lf 68723839311931)) (node (lf 123160135155868) (lf 801722100888141844) (lf 123160135155868) (lf 123160135155868)) (node (lf 3293529) (lf 9003074066341757288518) (lf 3293529) (lf 3293529))) (node (node (lf 516123) (lf 131948912214056) (lf 516123) (lf 516123)) (node (lf 7047028745) (lf 972888583004946506) (lf 7047028745) (lf 7047028745)) (node (lf 16175194319) (lf 990883183660941348) (lf 16175194319) (lf 16175194319)) (lf 79172890460176))) (node (node (node (lf 2483200005) (lf 1080949679992307736) (lf 2483200005) (lf 2483200005)) (node (lf 16040452263) (lf 1008908577555349562) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020455122562727954) (lf 8117450172732132589576) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2105595) (lf 8707836071577133973542) (lf 2105595) (lf 2105595))) (node (node (lf 3154255887) (lf 1080987063388209176) (lf 3154255887) (lf 3154255887)) (node (lf 100617327796375) (lf 1008916275747618888) (lf 100617327796375) (lf 100617327796375)) (node (lf 103972048137830297584173128) (lf 1098976173398310924) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3211559) (lf 1044942872669356092) (lf 3211559) (lf 3211559))) (node (node (lf 48932092846101) (lf 95661806960680) (lf 48932092846101) (lf 48932092846101)) (node (lf 516143) (lf 111057050353676) (lf 516143) (lf 516143)) (node (lf 141302345474265) (lf 9002776801278559600660) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211625) (lf 8560280160873489334360) (lf 3211625) (lf 3211625))) (node (node (lf 2214830105) (lf 138546787581992) (lf 2214830105) (lf 2214830105)) (node (lf 1044953874296242312) (lf 828737101985054728) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7718199347) (lf 882806686598234148) (lf 7718199347) (lf 7718199347)) (lf 79170474672144))) (node (node (node (lf 11208351879) (lf 95661806960664) (lf 11208351879) (lf 11208351879)) (node (lf 102816485367955) (lf 9298239979323086733370) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133264076869) (lf 8560262102494514708488) (lf 51133264076869) (lf 51133264076869)) (node (lf 8658067521) (lf 882803388063383602) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805715081) (lf 1134992876326158364) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136297) (lf 1008923970718318676) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733373595) (lf 129749620326412) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391803) (lf 1062970465587003452) (lf 3391803) (lf 3391803))) (node (node (lf 12550627475) (lf 100063611633704) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 105015708942372) (lf 1630279) (lf 1630279)) (node (lf 2007237) (lf 1062930883168141332) (lf 2007237) (lf 2007237)) (lf 3424633)) (node (node (lf 417827) (lf 819754092523339828) (lf 417827) (lf 417827)) (node (lf 7315480645) (lf 7969660047360073564168) (lf 7315480645) (lf 7315480645)) (node (lf 8121147447) (lf 972885277557686308) (lf 8121147447) (lf 8121147447)) (lf 9297969740255699828752))) (node (node (node (lf 79791760605864921497911300) (lf 102260219002904) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64324987412501) (lf 131948912214080) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415315) (lf 972858889278226444) (lf 135804250415315) (lf 135804250415315)) (node (lf 3326211) (lf 990893079265771576) (lf 3326211) (lf 3326211))) (node (node (lf 14161436819) (lf 7896044218846057807900) (lf 14161436819) (lf 14161436819)) (node (lf 1515700) (lf 1135024762164019286) (lf 1515700) (lf 1515700)) (node (lf 68725718605853) (lf 1062960569982205964) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162439) (lf 9002956971651933814852) (lf 3162439) (lf 3162439))) (node (node (lf 85837127663781805736280084) (lf 927851479636181032) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259987013) (lf 891820491177246788) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145161) (lf 8707809040083765051412) (lf 16175145161) (lf 16175145161)) (lf 3506559)) (node (node (lf 31338833174565) (lf 900818887158333492) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302214727) (lf 6789149491433807593480) (lf 5302214727) (lf 5302214727)) (node (lf 16980599003) (lf 1098997064119549988) (lf 16980599003) (lf 16980599003)) (lf 8265042144118633463824)))) (node (node (node (node (lf 1138823) (lf 1008885489422041104) (lf 1138823) (lf 1138823)) (node (lf 1941675) (lf 1008905280631341108) (lf 1941675) (lf 1941675)) (node (lf 925793) (lf 9002839845076273135624) (lf 925793) (lf 925793)) (node (lf 139104664527069) (lf 1098969576328626214) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5033517067) (lf 1080977167783411736) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 963880277192114248) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 882796790993436684) (lf 48934106505241) (lf 48934106505241)) (node (lf 3375389) (lf 9002983986652628320312) (lf 3375389) (lf 3375389))) (node (node (lf 3691192343) (lf 1008892084881096732) (lf 3691192343) (lf 3691192343)) (node (lf 35738221977629) (lf 12818087948) (lf 35738221977629) (lf 35738221977629)) (node (lf 1826911) (lf 945837291111481364) (lf 1826911) (lf 1826911)) (node (lf 3490139) (lf 8707854105766852788298) (lf 3490139) (lf 3490139))) (node (node (lf 1319067) (lf 1080981565829988392) (lf 1319067) (lf 1319067)) (node (lf 110514274869385) (lf 1062964968028889170) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974385) (lf 828755793682972708) (lf 1974385) (lf 1974385)) (lf 6862891436130552741904))) (node (node (node (lf 13221568645) (lf 98959536488472) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 7600959380553625829434) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14363025554) (lf 7748524298456525225992) (lf 14363025554) (lf 14363025554)) (node (lf 2105535) (lf 9003056034351061729318) (lf 2105535) (lf 2105535))) (node (node (lf 9731956871) (lf 1135039055815114776) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925158) (lf 1135017065582624840) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564376776) (lf 909828284765110284) (lf 14564376776) (lf 14564376776)) (node (lf 3162411) (lf 972888576092618812) (lf 3162411) (lf 3162411))) (node (node (lf 84628054252196339615170568) (lf 98960341893160) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11806208975238779568160) (lf 118753631862796) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9445746397716005191840) (lf 9002812830075578630164) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3285391) (lf 9003056061838852423768) (lf 3285391) (lf 3285391))) (node (node (lf 2214797329) (lf 95665565204526) (lf 2214797329) (lf 2214797329)) (node (lf 6107521035) (lf 909801896485683208) (lf 6107521035) (lf 6107521035)) (node (lf 68727597867061) (lf 1044936275599491108) (lf 68727597867061) (lf 68727597867061)) (lf 79172890591248))) (node (node (node (lf 13356032135) (lf 837768490630152216) (lf 13356032135) (lf 13356032135)) (node (lf 102266662445202) (lf 1008916274136809536) (lf 102266662445202) (lf 102266662445202)) (node (lf 48933972254741) (lf 9003001974662858768392) (lf 48933972254741) (lf 48933972254741)) (node (lf 8657969217) (lf 9002893911361545863218) (lf 8657969217) (lf 8657969217))) (node (node (lf 5570207763) (lf 810733699129049116) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023605) (lf 1008926169741606996) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029675162) (lf 972885277557686284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375425) (lf 1099008059235991612) (lf 3375425) (lf 3375425))) (node (node (lf 14698373275) (lf 1008908577555300392) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 129749620613156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 7969876226739257507860) (lf 6912794663) (lf 6912794663)) (lf 3187075)) (node (node (lf 1315079680977813508) (lf 7379535397975390371892) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7315480589) (lf 9002677715489687502856) (lf 7315480589) (lf 7315480589)) (node (lf 66528306077785) (lf 1098986069003108388) (lf 66528306077785) (lf 66528306077785)) (lf 900799095143661584))) (node (node (node (lf 110510650499207) (lf 109955995140120) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339638464533) (lf 1080981565829988416) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 1098959680723648524) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326217) (lf 7305793459875714990136) (lf 3326217) (lf 3326217))) (node (node (lf 46731190542357) (lf 9297996768450533867548) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 9298240000213807661152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402717) (lf 1062964968028782604) (lf 8389402717) (lf 8389402717)) (node (lf 3293521) (lf 9002983993249698086980) (lf 3293521) (lf 3293521))) (node (node (lf 121506572230805) (lf 1080973869248479272) (lf 121506572230805) (lf 121506572230805)) (node (lf 4899528713) (lf 945863686705791044) (lf 4899528713) (lf 4899528713)) (node (lf 7449960491) (lf 8707836061681529323540) (lf 7449960491) (lf 7449960491)) (lf 702640708586242064)) (node (node (lf 57728185999399) (lf 9298059832039456702516) (lf 57728185999399) (lf 57728185999399)) (node (lf 999912930287337614) (lf 8117315064743311228936) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2072701) (lf 1099005860212703268) (lf 2072701) (lf 2072701)) (lf 927820693713305616)))) (node (node (node (node (lf 1089541) (lf 1134986279257047056) (lf 1089541) (lf 1089541)) (node (lf 61026049810471) (lf 1135006070466347060) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510157841) (lf 990866690986704904) (lf 6510157841) (lf 6510157841)) (node (lf 1153060609606910172) (lf 8560172046994641551398) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 13624369291) (lf 123151745450008) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855638) (lf 1135017065582329928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332377) (lf 1062940778772611084) (lf 53332287332377) (lf 53332287332377)) (node (lf 3490079) (lf 8707908139066776682552) (lf 3490079) (lf 3490079))) (node (node (lf 14429642899) (lf 9298122869240100470812) (lf 14429642899) (lf 14429642899)) (node (lf 11658630518499585720348) (lf 105015306240012) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 778319) (lf 1062930883167944724) (lf 778319) (lf 778319)) (node (lf 3490145) (lf 8117540285406610391122) (lf 3490145) (lf 3490145))) (node (node (lf 1269911) (lf 1080983764853276712) (lf 1269911) (lf 1269911)) (node (lf 128107668906181) (lf 1062970465587028060) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194345) (lf 828760191729549348) (lf 16175194345) (lf 16175194345)) (lf 702640712344371216))) (node (node (node (lf 2617319431) (lf 109955994943512) (lf 2617319431) (lf 2617319431)) (node (lf 16107552912) (lf 9298059835337991585850) (lf 16107552912) (lf 16107552912)) (node (lf 64327403610195) (lf 9002902895471056437256) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023615) (lf 882798990016872490) (lf 2023615) (lf 2023615))) (node (node (lf 11745222791) (lf 85766202261532) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 1135020364117213262) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 1044936275599491084) (lf 51133398278219) (lf 51133398278219)) (node (lf 3227955) (lf 990907372917112892) (lf 3227955) (lf 3227955))) (node (node (lf 3959660571) (lf 1008905279020367912) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 127550328922124) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942183) (lf 7969822183543728963604) (lf 942183) (lf 942183)) (node (lf 3539313) (lf 9003074085033454960744) (lf 3539313) (lf 3539313))) (node (node (lf 6510092321) (lf 927837186387722286) (lf 6510092321) (lf 6510092321)) (node (lf 13826089098) (lf 1044909887320064008) (lf 13826089098) (lf 13826089098)) (node (lf 13724918087124272185396) (lf 118753161871396) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 7379508356586416799760))) (node (node (node (lf 22541666164743) (lf 963869282075574296) (lf 22541666164743) (lf 22541666164743)) (node (lf 31339638579237) (lf 113255335444544) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045589) (lf 81366276538380) (lf 64327672045589) (lf 64327672045589)) (node (lf 17248952545) (lf 9003001997752602951730) (lf 17248952545) (lf 17248952545))) (node (node (lf 10134659219) (lf 7896017197248293535772) (lf 10134659219) (lf 10134659219)) (node (lf 35737953443865) (lf 123153356161108) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555817045) (lf 1098986069003108364) (lf 53332555817045) (lf 53332555817045)) (node (lf 3506497) (lf 7969903274725300846660) (lf 3506497) (lf 3506497))) (node (node (lf 33537051025421) (lf 109955995140136) (lf 33537051025421) (lf 33537051025421)) (node (lf 118210990497927) (lf 882798991828877354) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642313) (lf 9002893894868871446548) (lf 66528037642313) (lf 66528037642313)) (lf 3416479)) (node (node (lf 88859811120685952419553314) (lf 9297996781644673400884) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 893021) (lf 74770817515528) (lf 893021) (lf 893021)) (node (lf 113643749955258445950943320) (lf 1062960569982205988) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 981863889644290064))) (node (node (node (lf 900799099506311300) (lf 123151745286168) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325524299813) (lf 1080987063388209216) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798002144061571222) (lf 101158828146700) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3490065) (lf 8117450199120411656248) (lf 3490065) (lf 3490065))) (node (node (lf 83418980840614172431630340) (lf 963856087936139292) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001260044443) (lf 105012487356424) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241820701) (lf 1062968266563715084) (lf 6241820701) (lf 6241820701)) (node (lf 3342675) (lf 8707908145663846449220) (lf 3342675) (lf 3342675))) (node (node (lf 990879889489084564) (lf 963883575726948392) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5973286981) (lf 990899676537126980) (lf 5973286981) (lf 5973286981)) (node (lf 8389533805) (lf 8707908119275567382548) (lf 8389533805) (lf 8389533805)) (lf 79169132363792)) (node (node (lf 57727112224777) (lf 927840487338524724) (lf 57727112224777) (lf 57727112224777)) (node (lf 647241) (lf 7231889363602151653384) (lf 647241) (lf 647241)) (node (lf 68727329366077) (lf 9002812839971183280166) (lf 68727329366077) (lf 68727329366077)) (lf 927820696129224720))))))
set_option maxRecDepth 524288 in
private def p24184 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x512007c66f001d19b6336800e8cd319a400746638cc6003a17bc32b05ed0be619582f88987146c26144698a3a11a2235c51d08d510be1a2842e8a5b14642964ff3837e3fca7f2c3311fc9042629181088a77148429d4fc986623f22800c6591f2d3e4e1958f929f1f0d0c7c74237866a08da1fec52707f90fde29383f687eb149c1fa43fb8a4e0fea15bc333056d0aee19982ba857b0ccc15e430986620c22181c33106050c0619883008907149424144818a4a120223fc52508fd0ad619982b485730ccc15c447b8a4a11ea23ec52508f914de290853689b7148c26d44d78a46135a26cc52309b114d629085348a67148429945398a4214e27b6c5251ed93dd61998f749fff04d438ec71d0d1f1d443474e319b5e11846dd4d279a4e34b471884571c45315e0808c5706911ad63a886b48e171c8438546cb8ea21b2a7fec20f06013fee0a5817a9fe30d2437587449c573fc471542358c8a08d40d64ff980ae0d9a7fbc5f104b13fd605f80bb00390d261a083489fe7146432c852c9e9b054c7a64d699ad210fc22c84551aa935a66b4844d0892355a6b4cd6908c23b9a693cff31c3a11846934ff388b211546914ff19fe234942308e1a9fe311342248d229fdf06cc186813f02dd3fb62268ee89fd711842268eea9fd3055405a81ac929f06fc4a74fe7828617b421484c29fcb17c41814bd1894a127424588a692931c743a7c7510e9d21a628c81b509ea14b241cc869129220f4165883892930b8c168894890d30b9416782e110d105ae7f28bd102d205ac5d44bd197a205945de4fe597922ec40b38c1e9fc7012c7f0c03500f53f7e6af8ef708823bba166cd7d1dfa112c79442c7859a0b1a7eec14902f53f6e32d85850c3538ae6968e2b0896388a7ecc0ef086d3f5e44780650fe528866638c65089633124a7c5190cb214b438f833c860b0cc4182486b809601ea166c2cd05be0b244a742cd92d60b3451042c790d6212c16388829fab039421c4fd3806a041c7e8c01900f53f3e29285210969091e0e782469f9b246c522830d14e13f2e07284369f9317c418247318e6219d638c86749f8f00d40404fc585760484040430786620c1a7e1c3310be20c1a7e0c14b03013efe32485b70c113ef60e6808d041914ee32f853a9f773eec779837d1db13eee1c483711e0d2a862568aa09dc312642498497155d27464e88131025a318a4e8ccbb025631ba42ac3e107ba0f2c77042c1858221547dd89cf05c627427ddc2c905a227aa42ac2c110ca215416588588dd71c643754fb981ae00bc141844d1ede3ede7b480fe8d131c64344459f8b46167c3224c578dda1a2e36a868a988f311c62b8449185d3ed607d816e9f67127429643f98a4202e41fc4fb18c9e0cea7d7c0251ef9082e2ba81cd011a075c1058fad8d6e1a827d5c12d08b203fa04bc09704151af63ab86bc9f5302e406846e78dce07ec0fa8d888dcf380c0f88dae853f0cb414f46738ce61b9a7cbc3291f2d3e9e02880c306cd3e9602b822f03d53e8e1518f569f43121c24988a49f3f1b5c35dc7690d753e760ce81ab01a13e562e78f949f3717bc284861e8c47149c06186229f331424310471f8dbe1c8438f4f97837e0cfa7cac32d03b6162c112819105413e4e2f6814305ed3e4629183310be619120c2c0ef04a9060e0c1819703093e3e2ab804506ad3e360f88f8b83a63e2603787598d4619ce3ac86729f070f6c74a46e583921a84372872d03aa0d242dc856a9f033e047c18e7c9f0f1c143b4868c9f0b07fc0e94f83997615341f18e949f030f7465d4f7f8bfa117c2e041d1839207420ebc1c90056075a7bec1c904fe075a39ac7490e693dee13f8f798bfe17027bbc59b0ad13dd62e8812505713dce0e481d69ee3113406b81009edf0a0c0eb4f6d8ba2049423f4f6b82023da635386878e6e1a1a7b3c1190b9a04e42f28f658d221c843a94f63874a020a087c32d022e173c15085e50d921da43a541098bde135a042c10f002a0422041c0850022020a7b0c5210a753d7e1548f5d80a607b2379c0a1077d001e00380050de5038607080df0359188e2c983f88c43188431786228de716a412346b38a4e0fe2338c6710d651bbe38c86f28ccb199437746fb8dde1d5c39646b78eae1ada335c66b0df51cbe2a983548ccf199c39746c18cd61b02378c6670de11abe3ac86ae8d7f320c2a48c8c8d5b1d5c35646b98d7e1d2435c467d8e7a19f27adc11f024600727acc121023a00727abc05703d9064e0c9818d0bd60be430586cd0ed21d6a19ec32906790b0e04c822904290b0616082c305ba0b1443442c385822884161888285830b5c16082d510d53d5624f849d090e22aa7a9c0e304a93d460cc819f03013a2e7a88e7f07a23a2a7a8c3d507ce39e27a7c149029a0f02767cecf1d1a0fa473c4ecf87ae0f4474146358c6e18d40bb81790359332e0cd81a103010f961f28ccf07ce3b3a1f2c3e907ca332a7a5c36f07120e1461c41d38392074a12ec25d1e963d3c6e3825f1ca53d3631b862f04260c1a12ecf4d04ea09741388daa9e9f098c13c8da09e973d2c7a6cf4d04d209fc6cf4f4d9b7609947264f4b9b5a391c1368e749e932ab420c87f09e8f104420a83ff0ff53d16209841708062a3a7a1cf431e8a00840128c5e9e8b3d0c5e2802b17513d0e0118029005e2eaa7a0c1bf0675) (q (ReplayFast.packedGroup 6 0x12642528ace914f2a84458888b092a229a550cee115422baa24dd0611146126c447448f891e4192835c55f135d123e254848ea0d304942415067837604e2832d065154a12ac44450658922124c447448f894e123c45540ed8b9a1782074c0ed01d206b2831c4a9093e2a72830c4a7093a221a82fc0e1006a041a82ec4f709f213c448e505b83720c6432782d50675416632785e909d6409282bc331029606b2824c0c10b1e412282ac14b060d2a4e82a90571566103c549505788121084564505590361ffc20387f2a09b13cc24f894e958b2b1457a881b081a2b22562d04d0846103c562504d902e102c3ff503d8b26030c1fd50178072042a367c6cf0db13ee6200841908221fa27dac14b1f913eae0a084e91f69287e0a586689437083c18346958d2a285e3478132942700fc0f14a0d81ea06bc0b749ff8bd2182a4fac6390ba23f2c26b49eb806a01f24eec11d05691db609284808e3714b438d86088da31a6436846e98dd21db2432c183199606044ee80d08f9b070c813476d943621943b6841b0f9a070420189ff0172105c50b85390a6a18cc1fd89eb07363ea24f5c41313e9277601a8077207d250e01a810a90cb250c374c8650dd1250e3b688650f9a286c20b84130806285c4fa89ff0a421b0450f8943017207047d489eb00f20c3c4ee83311f55250e3b68a1b082e285c3608a1f0a0e284c2f4857f0c96137430587650dc227ac81e833890cb1db420d8419082a286c50b89f5038614ec2588865141a04640db84850eda1b0450f894313d63ee416f864f200b405c19f4fab829641340bd4f97806a3d0400e4a079d9635242308eaa91cb3d0403d476d8eda281c4728a17038a14e432e9005143d23964728fab13d619647cb5053806e0d32503d05320ae1db44f58657082e104c2018a1713ea27fc0e2865d1ec2281c43284b1141a04647d488e513d606cc82a903d202b1a3c36d833e9f2f281c47289eb0366405429687230dc23e5c81ed03d1285415e82988e513d606cc50f900d0db61a3c327831b09ba1db420b84030afe285c4ff90250a42071405c85eb0bd22774509833102ae06b450381111f5241560d9805b1286219416f80f70265414e50d823d0edb1f343b6841b143610144ff858f0832285c32f841513ea1614828c56f0b491db63e689eb11ca287c18d841b0eda286a827c035209b0384085504b829a141c0c0425184260942824c35d07f5411e36a84c4a08b08b415d5043867a05c4820c6990dbd3e3680e83488d8319747c6425184a20072334c20f1f85044e08a8113048e1b0433442f9827e0be281fc1470292007217cc31505f140f616f8864a077045c09c5039835a0abc11b50378c6218e430f5035842a0862111c58d044540ce2b590318cce1a8a817c04d00f940b62f785050c3d403618d900ca057079c15d90298c7a08da17cc5eb05f1409e32f8538a04b0cf4811c60b20431cdc36c501f84820bda80ec6ab0dd9406e2f683b30989406619d90178d2204e2388cf5905751a5e3888696a02b127c4325013809607aa808c5910b49403e08c8138a01b193c19e476d93d6287c32788e503660cf436f86990cfe140c4a18865047a1f3405380650eda032a805c14d09b140260d080d0a00f17a4262500591ca27ac4a1886505de021450382df01ee14046a050038daa1d8a7fec19102653fa60ab85f309b13f9e07b816e9fbf0d6c1fd863d09013f160d9865706793ee603288649f67141c29c4fb18cfe1b7a7c6c50b1f193eae27a8a068e7f1b8439f4f95838a14e27c6c1c30a711a4634886de8dd308f43e642258b1a0892335c66b0dd13dbe2f484c28e371cdc38d4f6783863d827a0c047009206b241cc1950e511dbe2c783fa8edb06340b8476b8b1e16923b4c35b09011d9e0778256821b004400c810c8c1b1cdc3064235866a08d23afc3331f890b3e1678f948ebb00947c6475789323d9a3a8cd691fbd1d260118faa8e87194c7d9410f85a2043a39ec3311ff91cbe2918fe88e43146c7f342c790720b1a38cc3291f6115ee0e48fb8812f15ec04b471786861cba1abc02f1edd090e0e78242867f0ca419f4223865e088a104c1cd041108360e6820c86a30d0c1a8432d86860d5a150c32d0541078e0e581e283bf072c0ef41e1839607820f2c1cb03c90896197822484430cbc11042f586560bd20eac1c903a9081e0e682068493073c1244245839e0912371c3291e810cee194833a86730ca419c433786520cda216c34508590d4e1a1835286ab0d0c1aa435986860d62215c345085510c61a28430898b146c26246e18dc61b82349c6e30d251a063718680832b1c840ca46998e421a6236ac7210e2d19fe390867e8d231c84348400f8daa003a355c6d50d5519de36a86768d8b1b54362466d8e3219b2387c7190e1d1bde38c86f68cf71c6433d46fd8e321bf239dc73d0e751b1e3a886c68e131d4438447378ebe1d72389c75f0e251c063af87008d9f1d7c36747258ed21c92337c7690cdd1c463b487108e0b1da438246cd8ed21b32364c7690d91051639b81448e571cdc3a146d38e6e1b4a33cc7490cf11a7e3ab869e8cc71d5c33146f98eae1be2316c76b0c591ca63b7862c8e4f1db431647258ece18b22a1c7270a851a7e39285428d3b1cac2a1469b8e52150a0cac69f03291a5634e81948cdf1a6c0ca41458d2a) (ReplayFast.packedGroup 6 0x10bc3a48f710b82119425e815b0bee13bc28984b719f505a634e8c8f096605a410081f918fe31e43a3c2a303d912ce3a38f79190105a664785a70d3a035c34586710e923dc407f8c8902b604ac63f8f7704b232047bc81690e82322c37c842d085e119425e84b30a2614bc2f8861a9eef0a5c1518c7914271554509469d85060a0464043b7876e09bc1418c7c876f169c06b834506a207e40ff8c7918fa323c0f681eb039e0a5c113824718f61af436285750e821a742ae85be814b02941db8bc299c7154c1be856a8d7f0e3c7bb43b7992207fc1a8c38f12e1029606b801f068a0f8c6fc8c5d03fe029413e8ed6814b37e40e48c5d00c30754354868901fe02940308970801f007c00a801300220ff41a8800f1e7e0f8c684405f84fa3b52007c0d7003e169c0078f351bd60724141877306ae10bc35486a7097a1a243958f710b823dfc0ad85f70a263cba007c01f0026004402f8df518b2341c0e483530b4e035c00f8013002210b42178465097a0d941e08f0b1e320104047800e80bf169c06b83e30d7e2efc141805f001e1dcc21784bd07820edc676477383920d4a02fc0d70082338c1b28465085a1bfc34586ab01fe017c0ea400f8392169c06b8345001e1bfc3b94da78b4e035c0e483570d421be43b9c42d0af7119425b43fd9afe0f8c6394351890a109c1a8836508ca3db41fe8d09177e04b42bd43fd81ae1dcc09683fc8ee7035c2bd8df70ee63edc0eb477384b609ac12a8e608af7035c2d3842d0dfe1a2c07f825b04de0a0c12a8da686a30d446ec8f0d187604b42bd435181ae119c1a8837b07fb316c5f485a7039210b41a9cf4706ad0d462338485084e1dcc54b8887025a316462d8be9177e0f5c1a886a906ad0d46233847b08fa18f40d38351077e221c6b2812d18850d4637e86ef07da0ff41a983510782002c29f84bd0861430631c863120d3171430d50438ba241a25a0c36106ce01341d745ad805600945d9425f8426054c180424381ba099412485ad1ee5087e0e886a10d6e1af41214145963e087c12d825f0289087e10f8b2285cf1abc351421f80663dcc35086b70d7a087c58d82f304860a64590828d05cd2c762638fd4848709141218541001a083257dc0331ee520e632a833b0ea71d542f045f98b52075412385ad8d7a1a8214dc39b00f9058e0d99042812b2c8c58b8093033a068c5938b1f162205ec01982651ee61a8435486a70d4a1a2439a8163051e0a4c04a854b1681025635e86b715f602541e78b1c843f2c742a583cf1681058e58d88d3053205161738b20812b1b4c15f80d516360c9c179857502c609241218209041a17ec2fc85ab0536076c10f821d012a1ca43a98195035e05120b1c0d516360c9c17985750412083412483210646090c2c0821f043a02542d585ad0cae058c14d8838828b0bcc369831f0372193c19f86df0dae065439280d9012a17a40a2475384b60cc43a980fc8eab1b843aa50bf84921b1434e50bd8caa17843aa86e1067d024632a833e8087072c0488043001d234e1988333139a273c18688d2a17711b41b24b31862a28b2049c093162d277e35681e08ea70c6c4a84093a1222c9c85390bb16222c6c01989df03962bec5988b21098a2d14141809306ad131619883330512094a049c5a7089a035c1a28b1b03960c9c35086a90d4e1be4344872b085a10bc7b880ff0b7e170424c85cd023217a42778141035e19242f287570ea600fc36a81950cc6024c2624f79889a169c7bc50bba14e2c4459390bb00662c6c0f981d50d521bac4ef8b3108960e041a450bb86620ccc12d8252a1730cd411f5097871e154c0209096a16b010485a50b78aa6166c1ba85688e6301bc3988568a16b0fbc1aa4b2d825e03fa001c2f300052c7658e9095165942ce2a98568a1630cd47ce85a5047d42be19a8f9d047d42b6046808f16ba42545b94673804e0d24339806e8d371bbc34d50ab852a429c14850a98e661aac0e850a786620ccc852c0e304b1428e08c80ed21433d9409a4b4f86660b1c1768b4ea13f131c219509d83aa1a8435186650cce0d542018568a1370ccc16082e916c942667c681d4a12f1c5c037840f0ad14256198833516b3028410a4b1b96b22c6a849d0310ad1424619982c6a06740cc0ea47598eb2074a7dcc51f01660652052c6a10d52198c34480a502013d1e37e86a896b719b43544a8f9f723d1c54784050fdd2d66199833503d12c6e5ad8b5907ba2c6a847c55306a12d6e2a68b5b07c62c6a846c04d06c9291e186831b148d422e1cf8570a113175c22c85bea10f0ccc17649df86620ccc35cc0ef04b1001639a85808007000c002820d0d720922473c30d13bd19e633c86a491ab235c46a830f11cd0cb61be855300820cb2842c02f01fe3da40ea508388da3f2a840c46d07320d9283fc0e5021541f639586a685cf0ccc17350658932419283dc3190e3141e619585eb0e49275e83c89e1061e275a83cc313063228aa80ed01d03a541de2f5860a82e3029c0d88170a0eb071429d507380ca2542838c0710eb2075238dc1570be6135a05bc64d0e3502d605a80b700393ec67d8833e827b029409e8170a0df04fc17bc5eb05ed14de0e18536a0db07147b05065823217342345061848216c41494ee19eb2007412682b8849f093c1824acf959e3a7c2ed8f3e959f175c2ee8ea29543))) (q (q (ReplayFast.packedGroup 6 0x2927a5cc4f1e9630b2823cc3f18b60dbc61a502580aa11d41b244a9895212ac559449b9eee126a80ecd5b18be3602807c013002e02027f9c04b00920af2358c6b10dde3e3a38fc499201d008e0118be08dc73fcc38f86e2a037176479c500d8b9e1792804c28702f53ffe2db82d71ce93ee66e583d719053ede1ed8fb387c6320a7d6c1c102f53e16026836296ab16a406a82488dcb03545aa434186821b92036c02500d92e8e3278ba2848716bc1214ddb8932428a0a2c0930289003e015800e8bf309b42fc40a58c9202925e8c4551bb52bae5e88aea9eff00ac0e94aa1805e2a8202fc02900bd3de61978fb89eef12ac83141438286406a509c1f9142516b601985ac9e0b0c548374e4583863eca6eec1b3201907360e1904a812f073404b46e38cb21b8a6edc387069136a626383c090cb07044324da7809a0e6c7e3476d8ba21db2052c49d01490a7e2e7829e9af7083c0c947cd8a0e1f3226bc14d09ad31260e18534986f31241c78375186d312678283771891322e645838306ee3b62645cc3906d630b263ac051035931c620884150826205262fc45b08c235ea3accc5f18e21d641ba8c3098e331c462fc38318bd31c63ac8c2698d30dac1c08f0c98bf0e3c1bb8eda8eb30e041b58c3a80db07c43ac806c828b05145934bc98a4e02e40d64bc3837204d25dec1b3037a06e43bb4bb786160c344704aeb9eaa22c47aa848d15d52ed6050850907812e9604f84cf07812e8e27585e913fe41643b18187208d2d562d48246965b0a2412a4b15a03a0d22588c7050e952a8613b81d492932aec56e840d10110d5e0e483571f5a025a3aec40313011d260128f848e8f15942df474581ae1104596474383fe075207fc02f01fd1bf63ac80708d7f00cc84c46778cee1bd234fc03f20e1159e39685668d3b04d4348833a8d1716e45724687807e1d72341c27f03ad193601a8fd10215182e0df8659067e1c7c7f945fb8d1a04e22eac0350a87012c040453f81c6095a25fc0e30516095a1fec5df0e9e1c9a1e1c0450aae0d521dbc4ab15410ed608c81bb092619347ff852c86a70b943ab435181420f0a191c417112d0c7e8108606844702cc11142a18cae0ce2105c65d0a1614da0f0c46b06fa17920c9c5f302ae0c1a0b4c31b062a21b2003c7410e8a1af43758007069104a632785e92049036e02b8364814b146427985b50e8625242f0408f832e4022045c6f90d05022631e85a480bf0a040b28f70808707241ab400fa16e002e81881d2801300dc01c801f002600441a3854f0a9a0d2c2a4800f001611340048c5d07c62f0a004c0110026007c005844d00860024685844d192207fc0e986a30cce017c29f86be80bf07fc0e986a10cca1aa433a86a30cce425c672836508ca1be406b8431097a0f041e48cf080130044009801f0016113400483e31bf100260088013003e002c226804303fe074c35486750cf60e3c064807500de002407b805d0151010e79f8df71a12316c02f8011014a075c35386d30d521a2435086f90d5a072406b801f00260d140458e37007e010c331808d011e02247228f1b078212f406d821b03c214fc2ab84311e1a11941b240db974a2e8c00f8013042a0bc476a8165063e03f419181b9025204ac2fd81950dbe0cfa045c011011502960f88e37011707ac10d822704163912005c00b07f9010e1a280db0116198a005c00b17aa0f8c5d4400b80860f2c1f1800a80c314340a685148017360c68f8d670b4e07fc7c283c1077e1a8435484bd07da199437c867502ba35841b2846508620e3c064800b00dd010e63a8c5f18ee07fc21f8f85088a31bc35086a90d4631c433286750cce010c84b8c6880872c54588836306ca11d41e48c6b0782133c1f981ad0a6212ea007c01f00260044007804300c2029463a8c5f18ee169c7c286a10cca1be40b483c918d505a61e083bf097a0fb4215815d08ca0d9463440a5868a0f8c6c18d1f0b4e07240ff80a51ac205a435081d282d3154c332869f02ba0ed41f683bf1acd02960ff85a706ca11940e983cb0d42359c37c83c1097a10aa030cbd5178a2f5c5d485a700c2075c353872b1ef62f22030c27f1791010e00f801500260044052804300c22eac1f18bea80c3169c06b834503920a0c0308bc10ee610b42178465097a0d941e08bb5176e154c2b984bf0a862ef439586870b823dc40b0c5f702b6144a030c1c906a601842d380d7085e12f41e083cb1889018614185a701ae369c0eb86a10d521a9c37c86890e5610bc7b885c121123dfc25e815b0bee144c62640438b4e035c0b4806100860a0c0ff81d50d421aa435386f90d121cac216842f0e923dc42e08465097a056c0b385f7096e0f042898f3107ae3c4a021c3e3008505762a9837d00820d52021c5a701ae0d145ab8b551b5209bc1a8824704921a743a285c1211216fc32485eb0baa0edc37f868b1ee203fc0b2816102ba059c094860b0ec21d8c36581950326010c2ec82a08d3b169c06b86ef0dfa10b42178465097a0d941e08ddb1bbe154c1be90b486a3035c36186890dfa1d241db406180c20d4410081f907c636e43a38d9289670a047bc81650e8a1a247b843b78b4e035c216842f08ca12f41e084b71bda0f5c6ee406181ae0d140e4828303fe01820b4c5a701ae0edc34e816903fe075435086a90d4e1be4344872b085a) (ReplayFast.packedGroup 6 0x377a714c3c51c512fbe0f98beea2d315540f99032a2cf459c230844b1d21459e742844d1cf52f368b38bcb179a11245eb5167a2ce11842258c4aa2cf30d42268c2aa2cb112c6f35163890612d28b0c5a70b81457e8af8c2117be07cc5f8515fa2be370c0fc8d86a2bf07c40ff8e12a2bb373468a844d1bad456e2b08754a2b30af41765157820e0a4a8aac977080625ba8a9cc0f1b6607c4703515192ce23241868956a29f104c1ff8982a29b381c74981f9181d452e4bb896f081625d28a4c4011521451e4bb841712e944fe6ad838317a5300689f8bff0702300289fc38f227d45168a28c21070230628a2c38f07063aba88ac3f10b2920b60778482894700bc5e544898912128a0dac82d03693a3666083cb1d1930e625d8c38954b0e041ba8e7691130b4485041b5836a44523aac6550eaa0cfa251c4a311122a742468aa49e8b3d145564d6b9ad611246ac4aaf89362abc445889f094222c28a1c657067d45060718106a27f0e0c720513d851a060a89dc73b0b39436632b859c95a72b4c24988a2913b227444f4eb98332069c0684a5194a20f641e38ea694a33ae41e28eac905b06d40dc81b31059292e525830f063623c2525ca4b061a249209dc587027524ae20b90d891eb24ac187831b11e924ae495830d14a144e63e887e68c83190c3208215224202640d640b78b6a127427980b6a26f12247a547558eaa178a86ac04503c503b608c90d501d93f9e2808fe688f7126423d47d18f2e1e6418a87d09cd315fc83b490786b6120a189c3110626241a1e7ce651ce60f3c7344adb8a0613b427f8ada8f2f0c3c18d8796a26b10145615133837206bc3cc5131882e1f8a077c0ef087144be2828618a25b44b489787e505ba1dfa897c2d505ae1e3a896c6e90f7a0b8c3bd5069a0d23d82895c63b0c66186a557c49b155e12b42528a98a2530d7402c512783320aea892c10302f53a1e7438e9306de39f2891c24b04bd40260a590090609448604e8214a23f00cc0178d56a18f195419d4eb7920228bc18a8a8295d3039408348eb99923adc1e88eaa91530c3c4754491a18e22a424888ae915312ac24c8ae889231244454511d88da0eaa888c3d11ab928c688889e914620c44481511b8ca6195453f511980823e2e0128f8aa0c719548314c39a2320e3c1ba8c38a233313c1bb8f06836b06fc0da81bb104d426684c83850722306284cceaf070e308254bcec71d560e2460e4889894a126454b44a3910e2224245888e8913122424b84ad09462b4a244d0991146122445550b7a16e27a288bc2671c99391e5438903062a28c2453ce751a7209bc723448f891e229a47bc30b062e0c6447b4e258aaa389288ac87f035e240223dc11908f5444e32a865715653ffe18c8ffea2234444471830d13b5444618b830b11e5443e20c84010f59443600880130189442e0288362913b124444e4f77905a03ec4304aaf9eee2b7c2518aaea2130e245dd51078036041a881c2d122051b8e17184ab09f21b8a0f0c2e303c1441617184a521fd1c2e38586de8d3b04642e684a505ba1a7224ac4951089440e32481af094a03dc2da90a0a203171c79c4b4196820e9a83dc1930a1d3efe0d9831b0e321d5487c471d83721954252907b09fa0c6438e86d90c4e1cdc7df462d81ea0c5c86441e18232173425681b90caa0c6c38c90190db61c243a781e08287147c0a185ed0c5943260d790c9067543fe07b81b90636140438c90c98db61b7c34786992191428608b85cf2141416e16a86e88ea704fc7bc471d85c6416c2db87528a5b1c7429650fd829643ee1258304a193432409a462d8e2618b27c4c0251f121d2287cc6490b6a178287bcd6f087a357287ac2d508f53d967b28bc288f706e423d469d81f216e4850447b81ea0c5c34e412388fe11ec0918362a01b0b2c8064dd9850237ba312cdd906e2374a2f3cf5b0901178e2f386250bc543ce18785eb21e316d430450ef80ae0eaa86dc48121b611ea876cab7153e16e44fb50eb8b761ba2306c64920b60c642db860c98d331a478083751db905ce07b81729f773eec2f050a1a1421782874c24b1ee9439e09282bc8cef439c33b88e2a1cf03d407b8a04a1cb03dc2da8dda8cef03e448c406f8cee01ba871c24b052543862148468a1bf437c55984a315c5437e25684a5153512a62548aad095a2bd25e4c1c117913e1e7c3813889f713ec18d86e2a1bb12c43b650db823e10e214fc117053d4366564840115e911ae2e6846a9f771cdc3a64f4b9f763d2a86bc38906fa3722306c60d0db143567b281389d9f3b3c6608cb3079e32da301c6030bfe3a72869cc5918860f5c5df50d182ae053c21c50cf804a1d241be80411f11433609c8f650bc1432e09282ba93bf277c350407d803201f2002c0050d4941a60cc8480821f12b4087418983660c6c38c41759e6a33f41f48ef282e705cc0c38174827718ec3199068826f04ec0c48136a193062c0b750c795ea22d42498aeca18b1ed43d690c388161eca85bc88105ba2a1285ac2e51101428e42489690592253284cc4950942227280cc1b9203142260248482a0e321244d58499132d3ede7db8dd507ba323a825d04b116a2b8c24f8af48613055c184506f80ae07aa40ac7fd08022052831c1b906761d542f2504ba09622bc24e88a0a09712ac2528adc8d1716dc34540a58b9e)) (q (ReplayFast.packedGroup 6 0x2d2c21580c701922c14026839b13d510ae28e85a716a615145c08b6b0d061a8437c851b086203745b186a90d12017c5a580d3001a10ac353872b0cf61adc13f808b005616f42fb85b50152056c18a82170a262d7c0c98fbd04ae14f4143903303fa2d9a2dec51b0a3a169c218805f0b7a003406e8b4b0bb202a45b18b6702b62dfe14380849627147428c85d7095e116421f8b4b163a2de23a3c01300f51d0e28b8b7f07c22ca228bc51707ba0f6459d474185061d0a28bc3dd0a2d19ae263846d0865145e58c851700e2022c019866b07ba0f143a082830e8d1d06019866b15f63e34350845508c2199484787408e8f2ccc5898b1d165d1d065998b131656420c59b46ff8b5209b4122451787b6145a335c4490cd5145e1ee85168cd70d24335842a8a2f2d0c2a28b3e8857146c28e85a70855022e8e7808b07020f7459f408ba39e0da45c0838f160a020c1b491cf17020dd45b8838f160a0e2c5be908d08da2de47c2804d204a02e404580cf16522bf428b8b5300561bfc226905f16951bfe2d3851b0a3a10ac37f86f90d561d043a38da716951d1e141874703a9022e2d38afd0a36145c28e815b038206b481f801f006a2d2c5a9844d050610ac0458f70a39f15148e791d5970a474e1f18b28a3a31ad408351cf8a8a0f741ed8b42a11f147c28e908e954307f45504ba781ca0072196c66506592e2632f8532968f197c3b54071968e01c45c483e30a9a2e9a038c3dd168d01b60f8802503a61aa433a803f00e2108403642478b5e091a8e6c6ab0e9116062ff8580843f07bc14c821e86a706dc0328352a1af02841e04be380ae0d8a312cbe321ae18923d2c7a500ce20da876c85b00ca1efa5f1cbe917c20dbc5f146d180d601a43bd4171827e0be4368817093df43b487589ef0b6e2a72414c8c100ca20a2875c5b521d537962248de48e2f17a42738604844b040c0828ff4816702cc11246fb8db61c24235840d21661bec38b469185be1a428e5c5cd093217923b4c35b0ed2069c1fd469180ca419c3489000a39304642e68655067e1b6c34787090e9e2f0c832844d0bc111ae08c849908d53de634891428e4b0d6c81e44c185c6400203ac58d065e146c36d86df0dae1c247bc8725098211a2039cb2107ba2d92000c075000201ca091c12321b610e400c8362a37b46f44b84f6993ae3da28e3c44308b63caa8e2c55f128140a681482bca38711746bc51c1837a0cf27b4ca5d061628fa07ec02f03aa3da407e51a5a34a3c028dfca8b0fd6103c54d407f80fe011c02683faa37b26442af898ea2b70b848ad51bb833606847d69125020a02d28dcc0390699043e2b2810e96b718ec31785a4839307240f8803f16b607528dbcf4b1d0e1d7c16351b5861e22f2030c0611f5a1452127c0a116b2093c00e4eb7917e25b418a895092530c3c4944a4b94963ada119c23320252a962308f8c89672a94740836b1d1100a601484b2a347084c8d15133836e44ca88dc65122350a7e168829e97a3009c5e84743804a1d0a865c5d1219542fe0e790bea0730cd481c4113822e044a8d9c2c71c1946c61df8ceea1130134844518785be0b844514f1387c60f2465b4e0d9c1a0f6c772c3e31965383674183dd19810f467788cfb07a23c4a575c4491f192b4e22a8f8c913b38340f98dba8d6b005400c8080876f2bac1db8ad315bd0ede1db889c8407080c35a86da99df461c67783cb07ba3b92677ccdd078a33ba17dc09d05f603ac0ac51af88162af42558892a35b06e48c251ab86b61db28d4c54d074d469e3a88d6908ae10f46b84e119d8e38440f98dbea2cb459471551a186d60e0475a4ac3882610441ff8ac289a7134c0ac519d889a33524d9c9b3136a0c344685165a34246748d281f322c932161e28c84a34b3cac2258d809c7f38fc75383571a8d468e0a98306a33b1124230919d03e635b28d0ce2b22ba465c0f98feb1e01467e8ce9165a2ca34828cec44908c2345a8cdce0f1b7a07cc757519983e636028cbcd151a4607cc6ad5189992e320c0f98cda8ebb462420b875c9c670dfc1c68c0a91630b844584a37946e100c51e4d8f838a3ea25fbcbf71b1e07fc0f88e32a30b46148a14c1d9c2230740f88dbea32b380460481f11b59464e4af897905c620fa8c8c4131349463e305918d882e25a28accaeb10862644255898c97f70a248ac4beb97f636e48c68bea97f7463c8c681ef17f5463e60a81f11c1546360fd81f51b25462e6278bf503e62f926f6cc511c5e07c46f65189930610044d2518787920f8c1ed8cd2a2df0f8c1e48ce8a133426471a8df503e2316284cd09917d607cc5fd509983fe45ba54bd099152d461639f90d8a30726ac4b482e3109146060358138a2ff0e241b88f0ca2fb15942b18ae2a2f715942b188b49b3b11645e54d9b9b3a36642248d9a9897116c2218c4a97ef2fdc5f381f318a945e609284b4a2ef32340f88c9ca2eb07ec0f88e0ca2e707d46ca4bad975a07cc5df5171991a07e463c4d8f9be207e46c74f8d95f600cc7c64d919b220bb28b7cd9303f237d27dccd3b1a8a112469e4ddf9bbe3ee46ea516d852a4504148516b852a3646151829297b336445f78be917b207dc5ee4bef97de07f40f78bf897df2fbc6094d91a2d608040fa81fb1b2145ae7048d8503f236da704c1ff03e23822622c3c507b631126efc3c507b6) (ReplayFast.packedGroup 6 0xf740e18f6102861b04624854b0a9a18bc5958dd7019a085c2a290551ba619b42eb80ef0dd20a4414982ed024a18d20a1c1c31ec218dc319862f16561b04063815b0a42050c1b48077053a15342a582390a8a0e9c8378367086602e41fc90d7078241540438fdd209e096c2c8867907ba19ec7c68c8d192232042eb86628cf710f422a8cf88cf319b40548cdb19aa337c8c4843f0bae2642336cdd31bae37346de85d7087e198e5738a71061e29122c8c0c702b6164466b8dcf015300ac0eb8679015116461ee8d0119122bac67945799cfa3a3c2258d3e898b0f8c1ed8cd6868b0b8485a4329916a0b7c542429d96560a74193d0d704310a760a1829d072e33ba14ec14303863d84319907516561bdc11c83bb053a33bc2a783a3202610cc1938329098a15e41a283cb1e3115e61e58f10898b0f2c78e43458bae10fc571840315790ca66838d0b19ee327c64785d7087e07cc4c8432787c60f246738ced19e210fc2eb859b15c50a760e18f610c661bdc59583bb049345bc67f83cb1e29087e10f848b094a22b210fcad5093222920eec2df1171050e62490530246070c7b086330c62191c26e907516561b04290823903ba152c24485710d6a02042a18435016a0124026863520ae1bdc0a1875f236e0a5416389ef1d2d083686b8cee83bb070c7b086331656414c677908d0dee403c1de41238472070c0098f610c662cac09183c107f1048e0e18b2b1ec218c403c812320ea070c03c8571006e00447b086330c5e18c43238c4909ba2cac360848906ca1bdc10681dd03d20b1c7038db31d263a1c0f99154841b01e400a8435006a00dc17782ed21fa3eb40cf901302870bbc244857117f6050c6348d6907fe2c1a0a1c571043e050c52a916512bd050e194820d0285087e708915482872adc4de8aab152a28fc55385cd0b1a050a106c30f146d077601a801103d60aec0cf817a83931db483790ca82370cd432f85910c89036612682b48117195408c8f65239501b681f817a80bf2da4198833500be2d745ac821716e62e0c1eb8b2680bf426c12d8b511636072c198833300da0bcc5b086b901262ddc856802b068a017c5c384c5097e2d945a4825903de059406b8015003207540e486a10d522c0c33186890cf601143a280a916de022c5bd405f80da0bcc5b0809316a200ac19983310d722ddc7be86a90d12017c8538b4880db421c199833100da2d8435c8b77068a2d44049802b215a426c12d8b1b03962d940f781d50d421aa435b820701b2077433680d304b103665a88b1b16ca07bc1988333128d01b684d825b16a22c6c036908716ca07bc0e8406da136096c5a88b1b0d421adc35e821f16ca036403685410492091400681db040d01b6350806d01b31af435b909b04b63ef41068095001a0a345ab824880db0afc35086bd0d6e426c12d8afd16360cc419385410aee15e41248245001a046c06a80d9053a081c10e895100da20ec0dc869480db0cc44a88b2716a22bf458d832700da256411e80c90f4d01b632b8729032a06e40364b5f8aaa15a25abc5a9170d2d4e1ee83d91a092d365a68d771dea112c7904b4da1ee115c2208eec8df706e40de878a8ca712ac20f86db0e9e1c2434782e30846194c235811923961a4483380410df52d2e2c3861a8e8f005c3a34b4388462602217c0d7089a169c2174b3f83fe1d248188ce293bf277c0e94b3ba0de030c5f1417f829a070c283817e8d2f13a47d586970e412cde3898706966707040c04b2f8ace0efa595c50718912ca632e85050a6505460aa81508e8712ec25a835b0e852c960e285349633182481090c68e871d0c1fd4b1381ea280a587c2cb1f7d187e2a5861e961b055c2f983048a331d94370833c800300042a5854f0a31147e0cc817a8a33146428f4b0b8f66106c4d24b0988361fda583ca8b08262aea3b4c6330c621da20a8c15100392c160e08fa89603408c19d49eba0820cea3a1c1a709051c3e2c786b28df31114300827f22c11bde05c83fa8b7b027c1e0456d8c7a0fc424145678026441a28fcb8507ba2d0a28cc3db23a512be113906e853708e4837408b818e0a6a038c65d20d9000604580010a9201c42578b99071a2c341b490528a2f197429944af80e20da42a484af172a0026004834c895f0da41a69053002a2c3421b837708da2e2a038c38b071e0dd41b48071069a414c0088b07161642ec584407180120da41a64001811601c40008516884b00640834001884a166c2b684250b3615345a18b5700022e3484786f50d561be2000c54d084a166c5a18b570a3a14641cb8393161e2e7406481ff0bae0f841e58b9f17261be435486750e1e0004257812d087e2d3458e8b96884b15342de842507c62c642b3827f1649109628f851916ae2d0c37c86a10d52199437b908f084a2e340648397161d1be63418b6c8b7b15b41f183df07922cec597834d002600246d48b328adb15345a183e107962e7c5c985bd0699159e2b38b01004a07fc0ea86a10d461994333908f0ada2cac2eb8393166d159e1cb83a116562cdc2a9908f0bae19942b345bd8a9a004c0048da9172d146e01b8397205d145e0458549167e15242a683e3174110c61cb834c885712c4624408b80e2145c3a191d5011615145c08b5316520f2c5ba8b6b0d061a8435486650d121c3c8478b1316e22df43358b7900be)))) (q (q (ReplayFast.packedGroup 6 0x31d20abc1570be643ea810c1570be61c6c7ec8304a02b3e5c0be4fb9a07e05f24cad0fd04963d647dc450b8a1640544ca4da19b8e09bc6d0501b8182007280ac419082e1ec411e8996a01b13e43054ffd8b0e43027f8d06f0c462f8a7f3c40f21853ba63b68254972f08ec5ac469b8d360d523a6c5ef0c351ac63588cd48e03178c23187010e9916ae2528429172d044e2d5811297df03542d490be97272d5c176492b992607cc65f41a58346069237dc4511dd111ee3278b92848b09a4122431386262fba0dfc65508f504760df86fa8237148408d40d9823a03620e7c5291255044e0e78112868300cc1a04f4595863d1223dc2e308f53f6e0d78fe69f8b0b8c831471d85ba1c72316c2d50c593e260ff8f889c13193c879431383f63822185c30b0625051e0a391249f7f03048944fbd8caa40327dcc63905793eae05c86b29f0f14245994f8580ca032a7c1c65d20593de624f860a8b5f034411f40038b5e000c1214f658afa08626c6c1f51b193c865ab84b49e3f382c74f873f83e636e2150d0d90e7e0a82647cb57096d2eb66478bad17553c7603281369ca33b446e0826d1ca13c560db80650265178670b8dc703e2309209ac5cf022e1a3c365874f026a0a7c2f080f120c135a62c983be8b7f11b406d40078b52001c2df4cb9836e3ff40654b11a3962c442354b518aaa07cc2b547519ad21d445a88cb89917322c1bf8f149e3316846774f15871a0dcc6134ee988aa10fc774443b88a2113c21d8eee95e313a428084f515e127b618a89ec9dff1da43b548dd91ba0c6418b891c91bb282418d88dc9d7f2634461896309f6264a1b8c41b08061e0a1b7c36f18320df4757436f86e20dbc6104ebb811e05ea74bc65713793a260dc8f7917853a1e1be8e76981b30341b78c129cf30dc41c48e8888d310a4234818b1edd215642a8ceb078a3362734c5f11fb50b2e2e782cb0bc1391e7458cbc9b973ab42248ebe911306dc44440b78bd606fc05b4da9832e18bc29c4d378372450a687c2d905ca1ba2683c24b051d3406171818882c70c6c0b1438b87163b6a0b7c1b3028205ba679c5e90c9e1822367c6cf1e0906960d2864499d3052c180436b86d60e0478348f784fe09f46bc48e79f0639f21eac8f711cd0f461e88ce91dbe0f5466b4ce9879a0f9c6744ce784960adc15a863909dd338e71681f11bd5138e0ff81f91b190ed627183b48d7f09e422486be99bb06e43aa4cd58aae435265ccd7908963c8a64fc6390c352d4624291a696932d445a44c99855607b2647d17103fe45da634c6510ac20d4a0b5c06502d52fee1258290974f3b0476684431d5d2e8678f8ef108923cca5cfc58f07e92e76242860a973716d425290a0973346e40be4b978b9a0b8c8328b110bc123de18d88d491cf235447b88e68c2b0b941708884816f0c3c05b426784ce09fc5a4426784ce34841348d0e84cf099c1408daa89a3191426884388c2318543088644972b092c1774b93861e41da5c7c4f709e2264a5c6c3d907c2335a5c5c2dd126d2e1e20d84030f5924a624e8928905f19dc41780fb10c5293e48c8a6f15ba13ec5724929908612ac4c848f39c8e24a4479831b149d24a61868928970b260c20689a49707040c1494b8191422df624c8ad096f7373c6f1844b1a312c560198b1496f3285420c87ca96ef37ac2ec8dee96eb406c79a4a07940e2dd46a384551aa12dd622b84591d6502ee19a80bb013e06b251ac31d14692dce6af84511ab12dc65b88d7708aa360a5b8c45708c23ce233dc67b19e611246804b5f8cce2d7a5b7c6791a0e19e41ed8cda8b833fc42e04b6d9ab611647804511898e14425b5c631057929862028a60930310144c04b6987ba32fa5b3c3dd18fd2d966db85d71b752d8e1e28b628e8b1d146664b6387ba33a25b0c40d112d2d7624c81191f0e11aa5abc5d121cd2d4e26683c096a309b413f82831a652d265a4826b04fa394a5a4cd5104ca34da59aced108c23ab2593c30d1f890b26164903a91d307fc86748d591aa23dc18988e8960f2c9c583805f0a9a0862593c33506622d645c7821717360f5c59a4b0787ba2cd2581c22d03d52bf601a8ba686470c8c457840311290c8e200832289df067c18241638c9e0504277816295d7192c7344673807e0e2433942458b520bcc1224433899210ca553d1671f71043e0ed810e8d2b1a5468583db19bd29161d09052946f0a1c17749bd826e251e0dc9014915b0f841ef8cdc848f0374123475f8d8a1bd23a2c3cb1d751ca61e583dd1b951a561ee83e31e0519e61ee83e31dfd19b664c8449194116460dc91c888ef3abc1ba8ea4828b051458b43f987f232cc1e28cb687f30f741e58e78853b16d479d414387b62d4a091c1c31ec218c409181430c6e148423b829d165631240e18f610c62048c0a183f90c6e14840bb8f410b22069c092904f04b6020417682c706d232cc65d8c7f1f1a10f47ea8cb88b2311fc0d680e501690a760e18f610c6e148414e825b0b22070c7b086310286048c31b852108ed198e1f48db888ef3eb47ee80cd033e179c23b847e8b230334827429d853a070c7b086310246050c31b80c702b6148405480871eb6179c23f80cd08ed0a7659581c31ec218c40a183f9053a164223bc04d207e11dc0d6459187ba0f8c6ea43f9a0a60e5c86d429d8a9a0a741ee8dce853b) (q (ReplayFast.packedGroup 6 0x269c171884696cf2d9c6d7518ba07624e2883ca73063a23f258cc64916310b7616e8a709d6f0b5c16a88a2945f441c51783e1196539fe74d83db1cfd2ede07581ac92030b7c0b4890092bb25748da4a2fa20e39fa480c2df231621d2478c8f11202279c1888a2e92032edc18b89d891e324045db88f092bb3adc18d830d12b946d646791b5117d3fb627f850315c128fe0d98a3e960326a4423898d12ce43fc4644a3f8c9e2c0251acae114820c3c536431f8c9e0c7c38c49ed99f60f7477849d593da2752185c30b1469246e1868a3e859b0b3448d8fed1aa9236646c89e1063627da074c0e90871462e1868832a0cf01840c1500580a607aa7cfc3c9185106960a681a483b7076c7cf4eb58382033403b807920cd338e08181050039138e8c584e319c530fe32a81b9023240125f8c375187d06960d2814b0be92f7e5ef81fb03ea361a5efcbdf03de2fc2610ceb5239e370c0fd8c20a39f07f41008bde9d6b39c46d681ff1811384e7098dad1b0e07dc6e14e139d6a07f40f78e128673195419c51cd87b60f8c6624f9f9f3e02ca39fc73f1c1546de3738c0aa34f36cc74981ff181d468601a91d0a2ef00147b9517183f607bc5fa516f899a1432774cee916ad296e52d887705c2223a884ceaf183207e47074ed9838a034275ace0103e639c274cc181030600d481f44f79b82307c0ff8ecc86e7067c0518f5882ab13dc1b941459fb21d4204ac1450129054e0aa81530be9334e1998f59003a06b407582bc8a4f33146688cc70a4e3202642cc8107c23702608c293054a06b25d4c1510b791ca63948c85190529ae6088e9903fe36d21daca6914da21ec53983b514d52ce60478f9d1f522ea21e3c3e1078e0f64669459196723ad21c5c4f909e2230a1bfc9af109a25b44c9899b05c616421b9c50311910dae1b9836b1db20dd4779437386fe0dcc1c542db9a1e442416982db1105442688486e889f713ec5384431806e10c28b3ce031b5e44a60f98e80a24b07dc0fe8d88a22307bc71b510985ca0b8442c4c858e523212883c3d907ba32f2495c92b18fd43ee31b86430b4943de87b838f07063a02044c631011143de6058381182543ce15d8b95057933b61e48ceca1e33d64176473183f21cc2785c841130a0b8c4b04c3da1e23c2c1c78c3ca1e30dd41bb8c589c5338a47104a5b85ca0b7c52d50e7a19612da789c1c9076d22c6458887e9d1b3c4c74650d9813a0072287c50f0e9a145217fc333024a17440d682ff0c8943565ab8be30ed9433e41b883d05ae212a6f5cdeb04022f9285fc1250ba2092c15e483382d220ca6bec059207d27464e890be940714e425c44ab8956280a5ddc9570bd626a2254d0a71af9129e25488b5111a129c45743098be60c22093c017024d2ea629083668cef19dc41788a080ab01541f981ac961f14841b246e38b9e2c3a0c2c8cf12da21344d786e31351047e0c2811e95bf11746aa491b9aaa118416644fb92362b7c27d8ae6825704ac5ea812f18a12dd65678b7493a327445d4812f1775431e225846119f1430e0748436a183319c63b844918d942fe4e88baea17732ec2eb8cbe9acf44446b350b5a16a117422f8e84a16b39fc2308e9c9a83116c6a050ad88c2117c77850a788ae11642298efc9d4b105c20c881499cb2dc477a4ce199ca112467041278036049a23cc5f50c89015602a84789837429c60d8ed50bb63b1a60dc5d90bba3b2a23bd1a108ed0dbe1b78c1b1d49335e67e910919ad429e73a8e710bae39b2098c6f319dd04ae098812b1aed42860f6903f1eb206b284dd09b17c20e3c6e9509b87020e0c5f4508f9b220bba842c27721093ad609381ac98373ad41c48c1aa0eb39d41418d388e6300fc2aa87309b8f09ec6e35067a07e06b23cad0670f2a1dec07d87768f2b03dc07c8794a0cf1e143e180f50f3d415e051801c8e371c6c5ac4f5b9eb611f281cc2831d95135626a81a48407080c19f50038b4215c20a7c14f003911e623c83649b43064c0774b4996923684689407f8dee01fa4ffc9ff20063dba80acff5046d014e029804f03593fbe205878a885b169c2164d71a1963f62372c26f0dc935ae00d810a9aab35ac7f78d7108b635527f7c443088a357a6b5cd6b1af931d604e81ac8bc7158417285e2954b0a0c55245218a4231d2472c52111c93f3e29090148177148405d44d18a421342308c5210c21167e290859e9f2f148482b40e98a4203a27a0c5211f2d2e462909038967314847a042358a4208d2070c52101c119162908644835b14840d64a8f8c9243c24f5c1b3061a27ac7f748a582ca02a2437c23d151d17064f9823d0f7d149e2d385c08a4721ec452830f10dd14867e785211672148c29383cb07762e42831c6a30cce42ca82fc22704311a7e01281f10d3d1e5e3eb87970fe9413e8e68732a07740ec16c82d310ed40ee41f82d512bd40c61868a7a80070bcc001446788ce3e3a3b1c55f0ac62332292c763122114862908525076d40be2078ab891530d340088362904b14147ca42a185c215841504763915223e20b4c169104a0c3c41344698ec61b543b0870908d140b681688510956271a816c49d093e214a494d02d1252264424f884aa05b211c4d384a513193ba6837876c885b035c225842c8b8300cc22485c0823f3ba408f847c8d63045c08c86b0a047029c0b14c7580aa) (ReplayFast.packedGroup 6 0x31f40038c7b05e6290a397c2ed05de43641339156820f01e403b80cf019a046c17682ef04ce007408381251aaa478c39780ef0525041e03c8077019a033c1778267003a0bb408d82bf020e0a4c152824b1fb206b4397809f0b0e15f411e85450a2608e48d483a1059a2944257c05b12ba23cc4d9858b1f9a20ac29186510ac206bc8c2875714d1111e098821884cf03840738292849f099c5a44247992e4714394415395c23e8456a411b82a60e6c08d906d0c5e08e403c8431095e0bbc0268219049e33ba08dc4af02a6046c1cd8431047e0864107824716520832123c43107360e7417682ef047e089c223804d1fc23f4412d829706d21544144843716d62dbc7db84790d421af46088b4d048e23cc4ae857f0ac223d45444247848e0fa45104c119f1a091c479895d0ac23f32123ce4f048e3aa25b5c1c302f63d9c0cf8b6a86af3c047718e4106ae356a257c1530736013410b84af00f208e4091906d164a41bc318865d019a033c1768cd300360bbc0838c10800f0f746468c9118fa158400345f999020f746de40dd9d52393c759919b198a037401585f89823334c71f8ba90a96304271fc3730e5e144a6a6cea707963312257c21702a6046c1ce839b0862013411f87471fc2161c2574b4191ea2412257c21b05de096c1768369232212bc6a682370c6635a4853854b1ec204945a0819723b1353610d82ef04b60bb40d081a701863e9c8ec83bf16ae0a245a0c729168225748ed8b631f1a115422b91991a592d065038f8d1c7e3aca257c1c302f63d9c0d08633046d11e66a68f7282a710c41ce8153095e0bbc176839b203a111e2238b5682a7161c76f823900f2033c0668217073a046c25782ef05da0e6c218804d0cc2054c31e8cd30b2a0fc41b990570e5e144c1e3415380f2054c7748b411f56152c5d48293035a0c040708f41055a0ee423c4153854a039c15381ad003a054c3224edf809a3f8408d839d095e0bbc1cd83690b0e3b7a853c59306cd3b7e11f8747042e096c21890a7046e164c6b491e916862b1419184a516c63b7c1e59188a3d32d0c8f3c72923bb3e348edcc97238b46240f983cb1dc5429e11f8747086206840cd80c302f60efc85344af85de0bb4026906f095e08e47f082192323152c8b5518ba1ae188a86cc2a501ce43640d650cf849613be27790f2a0772d64677411b873640ec29d81990cbe08f43a382ed073a160c0448b5b0b4a046c7d2905ba1e640d281dc2ef05da0e6c218823b20760a24774905a8a3f067c28f503b8476013411e8fe10e8e0bbc1768293049640ea82dc3b70b06131281dc583206940761db84c49d83188c7fc4e8b877e0f1a26dc411232105460a884da96c319042118b609c8f09f457d4d67903a2bdc2068aca98af00c462b4bb7803a039e0738bb69aab3db41cd9042888f0a242a842cd859a355422f8446996f0fa464d43cd9d16391c76083cd196d354e2528d3e89ab359c1eb83e91aa503a626a80e898bf1ba462f89390ac227ca62fc56523892c2e2aa81e493fb407462f91da826f26344c784230f5d03d607a8136886b131c21a47c193fa106c20187c093fb1f2c20289fc8a5b2c2c20c84170f6906ee09b81bb0a59002e0058b50942b285420089fc90b7462c81d885b13c13fbe7af82349e8f0b6c8678b8b97163b56171905a97172e2c4b546418f1a3fbc3c143f587ee0fd481e819b034e1902675c3e3079233aa31acfd31ece18d46244ec19d1632ca6a6c03323b910b66a68dc31daa3b0475780431e8e10b28f2c5eb147d317e80e8c5f08ba3cea82bc147207e415a86dd0db076d478e5749042a30704ec3084b538836263a1a2cb530c8908ce64c82330c890ca68c183450651150e80785430e2107760ee8a88a3c340f437951df9de635d42308f36a3bb00ac0178c66a18b052c8904fe79fce2d62817d0d7161a2d627f3cb0d06a13c8e2218f22834b20ec187884c834707040c1817b034618440d24a2b92aa258c18789929227258c4c9831b118523b618d8a2a905723b448e830f11f9124e48b8913092620aa5c2c949170a108c8174b858fb6182c40347638ec6249c2b288ca968743145c290c51fce2d0a8c9ca5b2325476e780845f1df1476612583050c7243ca8ebcf6d01de3ba255ec5611016103c55e4fd1802a3f4251bcfe3146d47567c68ef2946f1d1c01a807b0e2228dc7f948a584fa22922d5c6550b5511a62738468973719245cd51c983724722856c45921590b2e32a82ca81170b8c04541718a0605c2412c65d10490d260198348a3a7131c1e0801b08712e6e1688b9aa393122c8e4469786221a5a045c499011505c618a8170a3a3188c8374c979c320f2c64b50a78a2a0f1a7f6cfed09fa249277ad05d1fda245a5b4cb691d0139ee17287e499ff09f413f8d44898b131477a83dd19fd12a622784a8849f2ea41274b739cf6429c5b94e7b9de23bdc22f8d569a7b34f469d84411cf539fe8e88e7e895311542544d3d887a115c69e51b59fe6334a506c13f1419369613f82691b493bbe777887f13ce0b644b34eef9dde0b5416988469ddf218416f893e90b70b7c42d4adf950613f453648b1916246d242ac3e107b233121e3c3c710a9111e2238adf1ddd47461ec83df1d05473e4c8896305c6210a429c2e105be214a44cc2e105be2262458c8b105be0b9454051b592ce))) (q (q (ReplayFast.packedGroup 6 0x53c18041a39aaa12d20acc8dd220e279208dc72f14ba0c7447c40dd8c6a2a62003d087000d01fe1358e4e80c312a45b9400d90662d0458888ef123e0c3c47f4007801a153c177800d05120bb40038083047201842a582190106404c5ab84b7211a41b43198cef0dee1bca030c00709762abc262854b001b0bbc17680070106033c06686b5201e0afc0068035050e3d042ea801d236a2d5c02686310c7218f45a5807f201e1ad401a801d009a03c4041823d0ae208e48d084b7091226540a68f6701ba01841b540dd810608f402d8233023613ba006c2ef05260bbc1768007057e0a9c15282a321c6020c11c900f001a01862a69034801b020c8718239001a40ec10c400d8106033406781ad21c608f42b882390d6a403c2be800d00c241b45928071024618cc0ac84cb099e3db43a88fab211a12bc1b5810080c3020c11e8571155e01848c18b8d1e6635cc7788f2f1bd20e045524061955e020c11e85710d6a403c8338061034613ec1508b8d1d99003604184bb001a19748c18f94801b12dc2328083019a033c0d6825b047a15c435a900f001a060c0d182a101ba11dc236842d10aa0e0475640dd81ba25c2150c44710562cc453941a3859a134c1e3410195162a744b88a9b14aa1624150400d896e119425d8083019a033c0d6825b047a15c4297800d02fe132c26781010ae223cc209875e801b12dc2328083019a033c0d6825b047a15c406386b5201e03bc0ac84832112056c0d18363010215b400f800d020310b43948d4d02020e047c6410186ae3532006c5710ebe1ca423c86a90d1221dc5158247078a040400680d7114a0e0467a43c587020f146b24877a2ca104c4d68959061e25a23afc7290eae45948ee475792f6257c18789528e5f0c6418b89108c6b182c52a4551863628fa277ce112295102e4eb8f6913ed08ce5458a9908162a6a0ddc3c1078d046e08d887714b2297452b864b09e606ea08dc11b0c16137c2798aaa823728ec1878ab081bb32147c6919a800f037411e800702360bb417782890c6a085c11984ef0a9200dc0448ff300f513be2b783a68467085c177828905da08ec11e87471ec602245ad8ff30aa212d432f823309de08522a8d01316ad0376003811b01ba1cba21ac95d11e6158447a40dd8236154406680cf00f20bb400382ef051218d411c80dd0eae085c21a47579fce028437b863d23691cbe2a78547074d037606780cd05563d7c06e81ac8c6b08642a580068aa3001c08d823f207a074410b854f026107462a58218800f0bbc003811b03a218d42a8414382861d5a2a8c2ed0eda3d8c1d085508c6b160c31a431f8b6a0c7a31ac2ed000e07442e88a3702361db41d08f6321ba1d1c1b4823f207a0efc8b585870e5e2b145a186c5048e16d41ee83c519e1148e20d9134888f291c41541d183a2148c2d185a1074a0e8c08d86351ec2066c3b784468c6b074429185a1074a0e8c80e452383a2001c08d85230c6a1d7a456c8ad083210043ec48ad94c21f823e9c819061e1f4a3afc2ed01121d1c3af803700f63d64025905a8ebf1d1c1d38cef0e8a197c25a4757915a3bec1f18cd88e8b1dac1df46af84320a4c1258b968c6b08ec0e845238b0607420efd19f22b90746003811b03a20e8c0ef823f207a1d1c8d841df8a8a074608d8007047e40f41768fd10e8e1d7c0ef8037074201ec7ac8ff5007a012c2a683bf05da3f4421b8635047e086c14b825b0432083c291820b049207443ab86af0e8a250c5c08fcc8a4708fc10d824903a21d5c35787450a46250c5be8ae29287100c5844757970e41c2357c6af0ac22e02357cabd15c507463ab888316161abc35181d111ca37841e58c9091cb10fc22c8d1683a307cc0e8488391063cac2208d80910710fc22c8d6c8eaf1d5c71c83e319411d5e21f84591a49077e08d8007047e40f40ef875710cb1bcc10c475799de077e08d8007047e40f410d82ed052e096c3a38369042e1d5c8b58293077e3f6439484790d421ab44328f8d03be325a432ce2b03be0d5e1e283dd218e31aa0efc729048e0d5c2aa81de8ebf001c08d88650ebe0e8411f903d0e8e0edc1df82488ebf046c3af4865823615343afc4b5074d1d5e7e88747006a3f8c1438f591fea40a2397c2ed04b645ac8f446c59ace1b1440c840f158d1b162058423100119b601a817902ee239227dc4fb149e158475f45f987c63cc2293c403157110d61d08cee855b0ab421a848b093221ea21ac883091a29c2156ca7910fa12945344267894a2112122cde31a3211346f7410787963c5a003c00705dd03760cf82bd044e404a04ec417080627ea003c0dd000e01e403b80cf019a046c133801d013a06b408382ed024a033405083f7048a12d41db8248848b048c1d08130820f033c06680dd00f201dc39740dd8432001e10b807900ee033c066810700da038400e808710ca153481f8eb502b608f4063811b06d2028c2a283a7090a250c12d828706020bb414b82ad024a0aa48c184b5086a07341dd83ed000e17e406e803301523e346668cd10a4e32540f985550b6a40ca003c0070cda1d5c1bf86c5015207446558cdf194a1a8435e82448d8b366c6eb8da305e616d44ad466d87ba338433683c30dea1b143558afb1b3631f41228c90800f28ac0038757a31202a46e48dd71b4636646c483c30ebe0912003c3dd1f1a) (ReplayFast.packedGroup 6 0x37a43058e5d011a0bcc054907310d90c8615f82ed0fa6390c799860b1cba0c8417985b514651bee3638183050e03a427d83c5042e0c7c00386fb155e211e2a283ae8df7151437d47d38936127c7aa91ab06451bee6268e431bd2397479782f303fe255a190ccfb1c8637a4799860b1cba1a0c17986a70da60c82363c21701d213ec18f83c50d8e161c0b4849f13d91b1e10b80e909f60c7c1e2858714950c7e0c980ef063d13ee5d086fb1dfa10f479443c59d8a3b4422a8eac863f4344180429d966a352a074c58709f6121410b857d057e03a40c1829d050a0c7c8c6429d89f6121415f829d063e0bb419980e91996060c003821705de040c0828287096a198467485d116ae303c11f81e7045e007481f8645014617d41dc88ac853b03a40c180f109f612140038217057e0bbc143854519d20a74607811d10321b1c1e284f70db60c3c3e9868f1e3a21c214ecadf150629fc540856105391b1e27e8818863f13c430540e9890a0afc0748b010716463a074c00709f60bb419982ef096a12ec3308545063e13c45fb916b0ace1094074431f800e0bb417785450cc212ec25a8333063e159c212828716ae03a60f58239045e08b40e380e906b63a2a18fd0e322d6292c8af4285857e211c4d489a512ce06e469b86db0d8e0a14674895717760c3c18f89a6850b03c415f8241050e24fc2dd8319050920664598af71032019474b49259e420bb2490ca4b03262bc449284e7124113ee2c3866105da12d42e884bb06d20bbc12d8485042e0afc2a284fb0306040c6658105050e2d5c674894904722ccc837814d1faa410a4a4c333047e079c117903f003a191405185f50772252227dc4fb1dea3be47c68df09823438c8b582a122bd303e0478b32981b01944de4bf59bae30d40f88e2297cb30b470e81f11b9d2f8e40c841b15ed2f6e1438b3105992f3e04282cc8ecf1d9c0774b8183063f0429f476783261d9a5b5cb6b1ca1110e2218dbc96fb2fb46fb81f91b29110e22d84431bcd09a65f6826917b52de60778d7b0ecd2dae6d28df304ca397a5a4d03d1eae254a5a0c4451dcd2cc66d086b894cb281420d87c2890f108c243849f0f0d111e2238b789293250c4a448999756080464640e9824a1744074904290f3226453282e510f12c2e0fd82011be122ee49a88bb061a24da4c0d1a51fd635b42248d5a91f3411c8bf8edd06fa3c02131d0c1218e467466f426184c209ec1318d3284c335441308e528dc7257c4bc894b12f6230437189708133026463a41f58b0607d2451c8a310f60b5c42e474b99ae1d2c5df838517651d2e1c3839119b507d65858369130207d43a5865f0ed61d6447c82c6961707d43a5865f01121dac585919313012c2e4c081f50e960ebc25883ab06ce004400b8711058d2af666183dd1d0926060fa8abc91df192487247c98f9239e460641f58b4238340fa82c7219615bc25b4603930223ba300c6031d46180474d4b098f721ea418787a685fb0bf42fa48d9979e118462947d38fa61f8208dc11b11b1298685a8d3b1a8235123e4ce811d0e302a3a5ca610f921d2c8c982c7219612e40fa85a111fd1d2e3a58abda1ee2af257dc41508221eca56acf471c1929863a58369075e298455ecbd90b2e2da45b38abd0b5a074a563c1a706e52af635186670ad2155470183dd1925026e04d81ac9557064c1dd43e587ca331475883eb1d5929861638a4fa19612d2473c269050234c23a5c5a103ea12d486591b28bbf1d2c2ef47c991ce168424287c891cf12140fac8e7149e07d411d906f09a6298489b919291cf2aac4734ab19d02302c0ff8dae955707d411d84d314c21222538c23b20dd07d65278597075e07d41d7823b058e464c0e4848911fd07d60fa8e3317b2291a530ca4f075d20f61738a1283eb07d47498c0f1c0e39f42aa83890ad2413c6d941a5834a20f2528c979107e12644b94a4f8a9208ec70682c7039213142b7848893a326244218499132123d68e7918710f60b94538412b91ea04aa4c0c98105be39ea4c0c77f05c21e3a43cc89910f123d61f189d090eb0a44852829490c300441b24833a21e26043d9449d8dd212742528860800b00140e9416982d220cc442830d10e909ae47a826a948f25c441f84a512f128fe881897891f32f8c47c4a3b81b6339a51bc65f2021288658a8e6494330e4461349fb86be01624ecc9d9175d27de0f78bf293b332fc0ff8c7e93af1c24235834f075903a607481ac93670fec060c0c103d5237646e8d3b08b23a124cac3db236d12be257915291f3432c1b041f5a29a07d447c8bf492a7164c061491f8f5610644ba48ff91fe313c1c08c2c91ff0e3c1c18ef283eb07dc0fa8c4e91f308040fa8e2c8c6b469c6f581fd0c69030e061823691df1de43db82e30f51174e2e98644884b004421248dd88aa115c6a2488f911a158444748a59ae21ae243bce7508aa3992415d06f07511f261d78aae8ebf07c4700472fa3a23fe2394d0bb198518d60fd8c4e8c5318a48c244afa2e212ba2b6cc1709df45d46dd447d9eda3d5c7ae847c89a707240f444af9b1a2f92254d0751b5911de0738256888f106c20b87c8886b257447984350ac209aa216cec907c633221e3c91714da0c3452043c5a2860cfc88d8af486c727641878a1886af0f74758431d8ac22dba135cb4114660c545444233a246)) (q (ReplayFast.packedGroup 6 0x1d4487180ef16562abc47f84e30ead05ae2b885150a2605ac0c98493140e0ed421a91de89270bb42b882870ace4354249435f85da0ccc15f835f02f205dc2448b0f09c63d2c4b9883f12f247244af4445801a01740ec8b1b046a085c176916b05560aa42228383084a159c2a2851303d6064c24d80db1fe22c7423e449b8eda40f4249c489077e2d8c47584351de50e0e0bc8382888b076458d9182870705dc26881ac85cf0e041c18c42846b01742b8825b001a001c10b8587046a124c7a18293088a0b9c17684bb096e0a9415381cd105911162498f430ae2096c22282e785da12dc14b846d179a077c715898114260b9c7b9444589260a4c01d8571090a1d6424d82a5054e12ec25b85310a5e05ac241844501dd126e59891650dc5111617684b70666093415282a72086132c26481ad0c8a3fd42ca42358b0e01740068007042e08d41b98d90846b15c42428235052645ac7d18b310eb22f340ef898103fe1b8a11ac1d916360bb425d84b7084a04942e885310a5e08d48218b3b088a3fc211ac51303d6132c264823489270a1c23ccc8f05d9110e2eb916886bf0a1c5c9405d80ba021e003884680bb001c006844306e60a4c2c3825b05da0a5c8b5824d00ba3f645e681df1c56151423c883d13010176003815b0962419c11f821b0a8a3d0c01d83ab06be11b400e8bcd04c6077c4c0849b1c56459404380a900ba124a1b9c21702f205dc08282ed066613440d6812505520dcc25a81cd02d60eea268d1bb044a08fa24dc1df179a0da41d58fa30d3e38aa221c00d0b0e001c176833306ce0a4c8b5824d0a8a3d0c01d82170756110c11f821b202a3fd428a84b10a62429c861803d03be26047159165092715544ef4443816a3b6428a436785da00340038425088608fc1b3854507550d9e10b8515096214c419983671f4e254c31182a9088b2e940d64443801a001c21dc5450a2a12c42988b3907550f1624584a510bd0ed60b484a504d50af67ac82bc86df121425a835b17090c0e3fa841b156903a62078a66801b03a40068c490a8a00340c180e903860c0c1438b80860700340c180e9038606046658f51000e070c17782ed020a40fc18184b716ae079c2d743038a7218c487782bc836b311c24d81ff092500362a2800d05dd05ae6c78953047d00360da800d000e05ac119c28704820afc1768c110496258c4c98913118626444aa86cf067105ae0da8287001a03a400382170cba187431d85391f2a066c11f82371f460eac3ac8971110e242c0b587ea836b15140748217046606d400682a1001a001c8a2885506050c86385846a860713dc6e08b151d590a7683589ac8487471c121428589fe13f44674153929625ec4608a3f107d00360748007042e0a14006829d06061d9c0a984fa86072f6c1258545003d0a7614e8767179d0a761438bdb049a092c1668437096211b42b889fd086a0dbc14e400d801a0bba00fc01f064210d4181844f08a23c0200fc3c5086a3cbc79d84551df100361428217001a007c0a98321063e05a41358435094a1514181cf3708b63bca00fc4fb078a0c7c0b4826b086a12942a28f2e801b0a1400f800d0375090e77584451e0108ce1818da9060106ee27e84ff09ca248a006c2ed042e064c00f8485050a03a400382bf076a08cc25b8545037600345d3844303fe13f41bf400d84d623cc0b484350ca20eac1a78b11001a14048188a48846712c45ab90430ae241bc11c8233174e13fc3b18242876b0a4c2128fcb042e064c00384b108da2d5c2b883b487a3246c52e43b583d608e4119836f86de090e27e84ff122108ce21a83d118b6116c618401f85da0ed4149842504b60a1410b82971faa10ec2a28493086a0bc4119801f09363dcc12186a10d7a1bfc72a84491cb5126e6f98de51ba1090e72f82431e510ed6176821703260a141da843b086a1514249cf3b1df21124792443b9b963b421e8c16912ba01ac0328796876b0a4c21285671f96420c5ab81eb207a3a2a142c0e90cba18742f781b501de2dfc16641b5836a0bba0ddcc4b1856111461a41b581d2197430e85ef0526159c0dd41538876054c22d8b4082a710ec7918ef681d30bbc0a9828501d20a1c0c185871de903a6142815301d2085c14985871dea040c0828ccb05da19841da81b486c7221c4b880650fd50a160a980e9050a0a1c5b9845b089e470a142c15301d2085c149858706c6040c082821701d2054c1b18ccb05da19841da84f1042e03a40a983630afa085c14283b701e203a40a982bf15be13f41e888191e9e2cca1dac3331eda17443b68b5700ae3e9400e903f09a2028a1b1c32109e22482190c321089e114475943219d96116c75541b5876e2e320a9c2ef064203a40038217057e096c1b1815302b6060c1438ce90b0e28d43e982ed076e126c82591ab235d054e00380e90642096c1b181530b0e05bc150419f9eda0eda0b7c24b05d9054e0da8217057e0a4c2c380f1054205bc0c9831f06060c0431c819f08fe0ed430581530636124a1b1cec5183e370475683871f1905be5368add122e450c32b86df13d61a6452081931fca2b5c570831b02dd0c86363815b042e03a427d831f078a001c15f858706421d9c5b583630fa6127c42b8867061e21621b1c36313cd0c863638183042e03a427d831f078a096c14383210df51f4e6268cfb1c86) (ReplayFast.packedGroup 6 0x1b2158c3191ce906168c5895281871064898409b8b7a026c1e0405d893a12ac42e401f90ae030c02e801f030a0a540e18147042e134411f8295020a21d482a8f970c763d7480a405d803e030c0c2829500ba0a42140cccb1ea235f40c0405d820a070c0a3821709a208fc140805d1e9e164c5c84281958e028c815801c8187161c1408185003e15340818105042e0b3411f80c31ea2332c051801d056240ac43a42b18522092c16383f881873d4485582910cc204147a7831f10ea030c4fa82bb03ce3b841dc844481870eec2fa859301860ac4322431f849641540c98aab0c760f0418f80c2859b085c0c290ab0502007c2a68103020a14340c988750a8a08fc7fa866d046645e41d74281852a061642b82cd030a007c11f836f039a02a4140436f859a111a18fc01703d90b3600f818504ba14fc0a58f53042e415431c863b0a8a153411f82cd03862e440d39044859b111409b8725096906160aa801f047e06140e1817f1fba0a061e086230f810616223815582aa05640c28dc71a25061613a82731a4105562548cff1b760a0468841499dde10648964137874e0ebc0268fe0817720d449982e3125d007e05d8857003e0a540aa813704ba085c11f854d0a2a2de40a441378176215c00f813682ab02ec42b801f052a3d1c10b823f088e1114254895306de03040c985bd1f8504de14a8446803f021411f80bb10ae0a4400f854d026e092c2c385150a8a0b340aa8185073640f42224185956227641f38a6a82ab25740c281551cdd0b3645883290846180a09bc0bb10ae153416381370a2a28ba09bc0bb10ae0a44163854d042e28bc0718ff710e2096200fc0850a9a02ec166813710ae0a441258587003d0c2e6d68f8d1cc9007e2a28515003e3bd41508e6e826f153416680bb10ae0a44125825b06d2161c2a28515003e04dc77a82a11b8207f427b42cd847e02ec21281ed042e21620b2ca211b5905261e882cd1dea05220acc27704e209e46a840bb8b0e0da405d854d1e8e021442b821702b236b47328d39154a39d20acc30b02b20c7c55340bb8b0e15140b284b110ae0a54148854d084a3f2c7e9823f036a0f34125881517b2308415782b101760a8240ac95d1cca0f7465843cd852a159c2a688751af60f041e641b58652106c30140bb817606d20b2c85f1e8e161c4238857102a1d1c7e8823f02ca095c6bd83c10a9a0f3628983cc82cb093c0b2485f908e215c14a426184c2229a423cfd3102b153442343c598361ba20b2c6e902ca1c945328085078a205405388e3081e236a0b2c08502ca299240ac7951aa61dea1e2ccc318c6116465d4165878a205465d8e6d02ca34fa3eac85f11ee376468c426784ce2664246884a84cf122c13347d1814e20223d1d1390fa21f5418687a2916710144c1489588361014565488791ca379c2208d208293352c6e082831da1028e0a480a290e3415483d485f9a9240e46df485992a6111242bc54d00190306311906f0181215640484070fed20f64118499105b20b420d8405159120b640d84030ffd208e411841b080a2b02411c80f08061fe240cc44108b23b0a371cc710dc5205646f88232392235a03ec01500f91ff620983ff082a1ff23fdcbe3082e106440e47ef87060fea3e9cd4705063aca3cbc65113791d8e1e286e88e97173c08b90cc8e172a6c2b08a9c8dff066c7b043f5928620242028aba818b2d641fa405180a2031237dc22502f512ae25586e88dc73d2420d84170fdd1b1e2dd897a8d3f0a1c5864243838606047e09120836b257421a8243036902ee29881d9163612c41d5869f214e02ec1a2c52f06891a7e76083aa840f0bcc1034641804e00c45e245af84661092292cf45082e4522060c0c107ed1116752844487a30564185831f05990dbe1b788f082f706840cd817a862b14941e888ed05e20c54292459594b22ad418d890e8a47316c0f88e3689f707fc0f98bfc89ef370c7c68eae87ab07cc5e3430b89ee23541ea830a89ef0f544ea88d48937107c20e87b48927190444a840f115d111629187fb0806205221dc3f107550e0e05e901a86e7383c0f88c1886df105c518436781ce0962173c5cf217900362a5800c848f021401d423382f205dc0d6410193e6106c3df40dd84fa09fc6af40a9802635aa006c00d05dd025e4ba87ab084625da043cbf303e630c202ec3bb077e07342b3400d810e15c40068097010e037402e8007042e161c12d810102b60d9c3a5909b1802023420a80a88203144c0c982a1152e0d9a06ec087012e01740068007042e11142c3857d0a2a144c76c8d8f0326442c1508c8b0201021e0438097846615c402e825b001a001c10b82bf06de161c222823f04360cd406e85310a0e0d9c3ac909b228a300481285ad1ee60e0c35082931fba3fec35b8fa3078228ac04b82e7048d037624284dd18e203721b7c2330ae2017400684dd000e085c2be82bf0b0e144c0c982a1228a242c52a8a9f23ca28e21b3ca9b08361faa119c545001a10ec119823f06d2017412d8007042e0eac1b385310a0e0bb41b98fdd22d60f044a991e7131e25f420787ae86cf0afc26e836e8467017400385870a8a0d9c11982928877001c222800d000e161c21d444583820d7e8dd80d0846b07c45ff416b988207c4713405d80ba15c42228235001a001c10b82ed0b0e05ac1af8293140e))))) (q (q (q (ReplayFast.packedGroup 6 0x39840688c07071e00fc65781e381923e22068c1e3000a37fc1628e610aaa36ac0f980d11cb201141ba82dd213a36ac0158cae85bb0b74003825c85bb0b1416e8e6081a303441c88e5685bb301c1c782dc87230b147308391071e10c4603439188620b766d580c7000a37fc3438c0681a30f746574005800a0b147304005800a36ac1c88c0703fe0b7411c838f01a2398c3f7829104ba24e2068c391180e0b741138e3b043636ac3a486a10d6e00140ff857504120bc4729829104ba1a6c06888ba800b36ac1c88c0703fe009416e82271c76086c11d874910ae1a8473186b70aea0824729859b12d20c3c002439185ba08e40f1c1e31cc61fbc04142dd858a398416e8c071b56001c726829104ba07f424e883685bb0e441628e611b560b743a486a10cca23a4207815c87230b147308dab072239340fe906f195e39647bf86a30cce0dd48594391858a39846d5906f1cb20e1c0038c06870f07fc3a4837d20c50c960ff837d00821bf216ed06f1cb10b1665783e30a8a398a15cc9131ec5078e1f18cae8357155437a86650ce21aac39681e303aa0b145a841a7834e316c61a838518a5069e0d3838707123cda0d3cf0107223bda07ec17b01f9060e47391171a8903462c3817b013a3b3c068862082f7035c7a3410b9146042c75b82dc82171ba417189e481af042c06b828e81fb02742c38e0c81af042c14a817b0c26183c360858701ae03f404e8219176a3b3a07ec4b5058e42440d340d782f6042c0c182950b62161c04e89670a1203bc12d86c102b606ac16388f51eda2d341db83db013a447c7b986a70da614244b385f702b63bcc7558d571dce07f419280d70a1603f42148707134106ae2bc81ab155e0edc494836908fa3e348948e02835715e469f8e6d1cfa3a3c88f8e4701ae3daa0c1c17b0a1203bc085896704b60274360815b035634446d78db11b6e060c06b8c5706d20e1425d8db2835705ec284810b013a1b04163909111ea03bc14a843d0c26183c5bd84b5034f174409d8644830734446d7844b1b6105ee0c1810b8b0e042c310828b206e3d4415c809d058e39fa085c09d0b0e33bc068cbb5043102d60e0807900ee01b204ec54d0a9e188404e8039043244ac4b3893f01a2069c0d582c31f6a038c05a897481a344ac3108219176a259c49f8f99013a00e40bb817913021b040bd810b01a2291421890db0491042e85c823f01c206b450f821102163d6443a417b82ee05e400380d1215e08fc0d6821121e102763108219176a44ac4b386c102f602740aa86b3127e111400388fe92670bbc499409da25608640bd8621176a259c36086b3127e111404e88ff1307001c14a411d823a0cfa4c0c631193d25d6114823e92e742e433649678a8a151c7cc85490a8a255e106821892931fbc2b847d3837a032a1acc359008201145f941df979a077c0f88e2a81bb03743e949458432435c78c4943810607d249fc65b0b4924ce7a383b7096a3e02430c861069924be23881ac8dff385c6c3826d1bf90d9e5b285dd0bb637da159c2b306cd00ee082803a887b1bfc22b843c8dff37342208d148ca7194c37f4727841e2d22389c23d01051c1e0dc84990b9a0b8c85e44978232125c8c046ff89620d6c3b486ff07f5063e2e685e90852419438387090e261c9c0c78f6e92470194076465386b618cc31e84b120d1130632984c092432ab43058a588417082c042491b9f6e1a5413f8356922715144898549000e3832489c5450a8e08e42a48913098a0afc48d89211e260b1a490d013057e152483682c70c62072415b814511e9246e8488549028633bc5d280cf019a03847a0891581420862489c23d074a15c2367c6cf1bb9244665b8e2e8a6f141c29b46fd804a1bf2137c26f16a913660cb84d891ef23dc7128f0686db0e1c1b68c3a80a7014c64c46f187d21bc2486c4bb189d06060e081810206041405a490b89d62b6c48a47d38fa636f247fc1c11d750dde1bb838f17e10dde786837718b523e625a911d097511c623890c285fb0bf432248f78aa6155c71640b5816a08ca200cabb08022b722bccd3d0af1186e2f8865d0c3521c6622887091e307f40fd8c3091db2a9c71581ef03bd1c2e8de917d0e1511267358e7508923992475cbd503fe347a40ac81514d523964878417121909a6134826504fe301a03fc07f1b79237e0f78e1e8c4b1f24312827911f10d8606d895306c1027604e8a14800715d400148db921e140c55a44db89b6451a46bc7b50afe1ee2415d013105523567c882a716190d5e8e6835690bf0f6c5e046f190be3332342c6f10d090d5e1ab8cce919f35fc1f48c72914f34ac1f48c6090e33e7c619411f8eda047a42fcbb103f23252413cbbd104d099e13389d0887b10f468b46058c92181242ec64901d9097e0de8fb10195053e180825f029d216677a905d1fd91fde3fb8807080a2ae23fbc40108321fda0b4c16900ca1e8a423c58310ad20d67658ebd089a35223f7c54b0fdd20565858c5503fa2f9a3f7c583003d1a6e49a8945061e24da2ded09303a91496854856a8a1b00e48b64061890a018227bcac30a4913463798aaa895705347c344a987be33aa24ecd0f17150f4617191c8826b0b4409a43cd86861a6a076c49901d90ed61378bee8007099400140558c7e01521b7c2bf16e90d761da82a0863f0d743f742cd8386) (q (ReplayFast.packedGroup 6 0x33342ff88651eca028486b801d056641243198593225608541978653040e4502197c7fb0a1e002c582432d84fe333218fc43f22c10bd63b9842e85e70f8c67640538c7e014a11ac65d0469013e0278b0282f70afc0bd42dd9226020a15bc26706fd0ace008831e851f106c2028a9084d7130c59b9064846b17bc897421d8b0a3e0a103c5072041080620c84170b8107e620084170a4d078e328864b156d074e0d781b103661dfa0e7cbdf232906565e98381179506164458781084622320bec8df1ba5023624d8096801f06142a48c77011a2f5c01b834d1b0202345eb854d1b0634841cb83a11ac6003c6bc408d9b020e3c6c08d2118ee06546c1808d057e055414a86e90bba35e43a486a30cce1aa433a86a10cca080401090971ac60e4c42d408d9a4235140be82170e92354469786a1011a1adc0e98d6306fa073a0e9d06f1f46086c1038004801f0d3c2428559001e0eb4696800b006e21aa0e7c1ff0082009437e81d31f162cfc1c381b70d4219446ed832c834b00dc040419587c631da0c2cd5f07ba31da0bccfd90532001201fc38f004a07e401f8f8902f2074a0bec38f1a5a00fc0f18c7682f31a8c20d8b5e82ef15542de415f8342066c0be414f81b23f4a099c7ef0431036606c854f0a96050a06cc54f02ee05e406c897300161ad48078f41012a048e1ee805e81b308f4066c0830e8e19b419a83310fde40d205ac00b0fdd027e3008e751cde17f473940799dda3c0c2268d5c80ef44948b3407380e62f746db8daf0ce63612039cb1518161a1c701406d9162105c194402b846a37ea005c00701b21534036891316d201dc00580d900e601b41b4802b195232d463f8cb3073600cc65d80790a96330a015c07700160364039806d06d22d9c1ee802b1c92027c2a580791579027e73e839b1ced01e6136844280ef002c05d806d1926381421880768017036405d806d0016324c2a6807787ba380a005c0d900e602ec036807700f2244c02d8369001624ac63f8ca9047a085c6588ca3029e0bcc13289591076254449a86b1037234dc14786db01e2285a005c34f01b201cc036891306d2027c725800b1b3d027e06c8217069e0364036891306d2027c6cb800b1c79027e1a780d900da244c1b4809f1ce236b4005c1850015027e05d806d12260bcc04f80b507ba459a04fc073000201dc03c8239029e24b4197809e816b153406c409f80da016c11e836912b224b441d8951043a1ac40dc8d370db61b7c34781950266057c07880b51179003e0f9800e80e7027c218807300da3832039c09f086201b4517823d07f2152c1cd80cf00e601e403b8ba9019a039c00e82390b0e44540d28f4d0cc211dc091916c834b01e403b80cd019e069404f839b1ec245bc0d68307056619120d2d09501422eda04fc369122601b405d80d9019e033403b8079034a24ac65f8c7f196a2c84649855301ce00742a683f91966027c2a58cc3068219943568f8f19aa119414b8590834b03641b4806d017606941ee81cf0a9a380c6d7800b805607cc00541dd82aa1ba20d2c06d122606920e7c06d122606140d2c54d16d1061603681cf07ba02ec0d281f30309073e2a68b66834b1534701418580da0f740c2891300b60da40d286f50d56073c24291a8839f01b47bf8b67074236ca0d2c23d07863e3c2018465109241c461f8968830b153473b40d9817601b4489823d06d238341d080d907c624ac65f859b0a9e1ca44d540d99c1a3a7c6608db91c161cfc74a8f7f0d46153c3338acf16a1035e0d7875280db01b405dc239202501b67a382c7057e01dc03c80d9003a448c05d806d01ae0b7c1728a3281af21cc170886c80db02ec03c82bf058e3d1c06c8077003a035c865823d06520cac03686510ac20b941708615000221f42f585cd030a23d415685b507f9061617082e50b12162c43c884f0c460ee40c2406d8176035c0ee8239047a0ca432580bb058e3d1c03c82bf01b201dc00e912301ae432c06781a514f226dc2c581cf04d601b474c8fcb09ba23d42bf84171162141c53e84290e420b7489d8714839f08f419481a5136e162c03c8077019e073c57584dd0a063a6448241cf857e0b1c8658a790a3a17ac11e83290c963d1c06c801d019e03343ad86cd20f2172415b824105ea3c147c98205120a073c53e41a58bd608f4194864b01760afc16390cb05be214c18788ab0b1614740d2875b0eca1b3483c86e10b920cf415b8187203d069605d82df019e01dc0d284dd1d3220c428088f4834b08f4194830f15d502ee1638f4700f20afc06c8077003a448c06b81a5135e256c11c896b047a0ca4325884b03720c3c19e86d70d9a17ac15f82c72196266428e80cf019a02ec2c590790b920adc12082f50d9e3e4c10288cd1342073e0518e990a0e0ee40e788b0834b01e415f82c71e8e036403b801d01ae432c11e8329019e19440d2896512da14742e68239224602ec4a8858b0bd641e439c875b0afe0e442ce895d0bb23a6426e8604872317ac32890790e721d6c2ce85d90c0d069611e83290ca201e415f82c71e8e036403b801d01ae432c17188450a3a17344268f47047a0ca416380cf0472448c05d81a51076162c83c86d70eb62c9c4108e9909ba2baa06bc079057e3d1c06b85c522d90b760fb81fd1b150b163f58419153103462018840800b36ac0028dff058a) (ReplayFast.packedGroup 6 0x7843ce41078952041a1a2ca0513d2218c1e88a0a81cf0a5414980e7054a0962008cb8f135213f44c64009872616041c785d5069a00440098009115215341b284730bfa33dc1e58f1107e20d122fec393097517ee13e827f001d17562a68581071e17542fd83e119ed17ee1c980088bab16041c7839300123c9a2c0c39308da21822b4c1c11f7114f657d891e871f0e4c2a7834d001246e42a48a4500220d94236838f0ad217ec29e456987c6321a29ec5fd0baa166c1f18cf918da1d0435286a30e6a199c2b4853d0b02331a2fec3e319e917ee00181ff0ba90e3e1c980090a9229141a6801106ca11b4001838f0bab0f8c5dc45c18b821fba2e9c65d0c2e14ca2e0c545001615341d740d181a221222decae91fb20a4a2d7c83d06e30dc444b84050f19031681e80c482e320843bc884d02e220ea2cfcabf11361294566440b98c6102c1f18d428817153469d83dd18c500b620585fa804f00b40138033175512f602b84bc8b3b0afc2ce823d0ade15244a1459d857e3d1c163823b0b4207ac00b854717f640d22c9c11921c1164630786130899162632a84ad137915f644e8ea08aab07dc6ca404992fa25844c2884107a225fa023c04700921422251cd1908c237ba012c0250945149e242906c80e72f64039450b88e6130a0cfc485033d130607e85c505dd063e47c8742800300040c74477800241e2205c0010cdd10061d091b8866b171c36084ba80c301845b98335080235ca162c2c508221054403411b881633a408d443d819a3f4a206c4cb08790e167cb847686f730541f18bae86f30d9c40c883486db1d640048c3685c33d2c170838506d90b86170837b06f230c2170ca191db5059e285807682bf0e641cf8409074a07d2065c9b505c215544e3815d0f7606f432a80cb13862144498833f00ca1b6c347871f1382194c20289be819740b442889c70caa05743dd81bd05c2149c2aa893120021304305869100ca303436f840d138213740c880f10cfe26fc065835b02ce1dbc0af88d085c30b844da45798b621c1a170c2e1138d149e4e288510a4e271c2aa815d0f7615e44df8653138231a4498457982ba103c3dd45559372057420a87ba85c30b844984527882e270a0aec15d047a08e42aa885105be271469b86dd0e761b6c3a78657037215e44e1857d138e15848ad91cb0bca3ef44e0862b136216742c489b90016149c25890dd0cba41bc4e485ff1839162611c823d082627122bec239138e08e4428823d138a12b424c89b91382194c20189be8af308f411c8417138915ae44f8b13122d155611c893083cf079c4fd42d9940a1a2c57140f580d60b6407a4311862228320aec239136901be0ae804100dd149e258906c8a431ba441b89370e0e24f2199c36906662152287c111035905f6003817d0a9a01dc1ee850f125501de03b916682fb001c2908527148a01de03b817c8a4f14840038a4522cd1486003850a8a3b14840f781fd1c69143e28e81ef03fa3272285c50f0a1614741f485219bea07dc6c9451d991a07dc63c450f9e3e0fa4495450b83de07f464e83e91c6900fe01f8bc8830300fc0c04471807e11c217ec03f05f9026e01f809a8a1300fc2d74345807e0d12119c03f046513de01f9004898700fc2e94477807e11da073c03f01cd12f601f90a0893b00fc290449b807e3f3a240c03f0c2111f601f859e81c300fc070444d807e19120d6c03f0359110e1179012887b00fc497440188ba100204cc2771ab5025e01f80990429023604b808d0f6610844d242c983720b22219c86f09ed0b2e14f9061059510be479841b0f45108e22a8457001d10262c7903d13650d9e1b38d4f07c63192200c45b001d0d9e632854d06cd0ff61ee8c6486ff029c460436787ba351a199c333157610845454333881e102454d433194e615fc5374299901a15fc404426d86ce2ddc6d941d38eda41bc85f41a9a29e45520cec54f0755048e2ec800e807f048c01f4095928e2f0a01fc095069a00fa091c19d007e048c0e9419d807e00dc85741238a9200fa04ac03f0c8618dc04a8395072e42c401f8095072e048a04ac643007e18dc0ce8095073e42c42a6803e812b02540d4863f06fe2c1a0cec03f074606740e9c54d21f5067600590b8812b18dc0ce8f61007e0e8404a81239f3a1fba04ac637007e06747b0839f0c8616941d090ae81271234577405f83a644cc413403f8126017c58d8123162e00fc59e405f80be02541ee8afe812b017c848800707ba2c82049cb4f16360cc41998123012a2d145918093163e09b48438b2105220a6446989cf139a0c3c4b389d287f3244c8b383dd12550fbe02585d500163f821e1cd15232e348c15c81f117950e4611e8848870344ac49f429d853a25ea1bfc481076d0d062198750836706cc048433596e642b4030845d1e650cbe005807a865b1eac202896e863f20a43cd4195a27e0e3c0ca42f587de15cc1e642f3840a064a167c6bb0d920b3a141c55306f215aa103c72b1ef505861518b2c80070f8c64682f307be340c00191d319e9000e001854f1a11000e0018c73005e0f7c681828305ea113425e80430d521a9c344872b1ee205848b0400387be340c17980390a9e46e4684832d23a633d41038cad199a17fc0018ca7205e1bcc81e8393072e33f45df831f20fa3eba103cd0907be340c179857d01c6))) (q (q (ReplayFast.packedGroup 6 0xa0e4d688cb0956267a0d5c1b9064202420d2c3690eb2020c05dc759000e12cc163875901760dac1b490e682f302e43f7404b8096107c21088ae80971e3420e878a808f0f8c661403d9bf205e401e81a50d2900f6023800f005e012c71c804d1e1e00f4141817907463c0c0038ea30a923cfc1ba81ab0af63e3a1d1c3470d29011e0238f3d07463c0c1f38d0a87471004141c17905060b7479f42839bf20a0c0fe80071d450a0e34a8549000e129a0bccdf90d2a001c751800b06d20e8428d83a31e720acc7878f3f03fa0a0c39687330cca1ab43558aa1001e0fbc71c8f8f08ce335423281791e59129e159864287e3136c6c781a884a721d412940b98a9a1514005884707560ebc1f880b9096a002c1d5829b219502e611e80b90a8a002c1d583f1108e3d5c5ec875c87e3002c30581c5167102e62a2800b01720fc41ad854d075e3b6425a43f18a8a002c1f841bb95b606ea240c3b71f0110ae11e84a6856f15243188481056e0bbc56a42b78b4615c41d2838b1d720e6432e8631056e458a1c5c23f044e175215bc5490c2618c4240838b056e45aa1c5c6310902168c2a3908b05da0a5415bcb1d19dd0a7644c81fd03f62efa130c0e3202d087642f8bb283070b443a5410983060982045c52316f900fe2a9803e8023042400886c101162634270898b095610643d7408b8212004436084dd09e213944ce858701fa3e6489e82ee802304240458011053a0e2c27e87b9043a10544bd421d8f9a26b415b865304390e2e14e81090022022c3d787cd16a50a7614e899309ca268a14ec4fd09d6262a10ec403130d022e008823d02121374045821d09fa263c385840300160a166c7897c843b08f414e8c4909620ada045c643047a022c27e815d131e210c4b188f50b1615fc8d6408b89ba08f40848993135a21344b684e51346022c4cd8413085625ea045c08b01e205fa084c109050a230c281899282130e2c10e84ff131a137432e8f95043a13fc08487af082a25c2084c4ed09fe13744c588430bde197428b84850962262432181190a72258c0cb865521ea042449d84271fb217148328fc90b0a1c344aa898f0dc22c9a10ec8c30716232432e84dd0c8608744608533104212c446283d1117d08761c588c91186139446388250f26108410e88ca89370b1c1768f8088e308f41c88969119644144d6443d8e36435a1b7c5dd0c85003610c858300190d368cb827d23350ace567836f1f01014e029843c851f12342c94275882a0a3a100c4110401060e13a81828067195c1a64025806600920fbc019056506ae0fb81aa8003139c000443d9fde13da199c51d1e3d06060c08fac86070ccc18142b59e8e0b1c12582b488670b1415c846100ed0b162be864503fa155215cc40b057207f40fb8d0c857334740f78d28829b153405a8083019e08f400382b90a96016c24282c501e200d46d383ef029a05f43218433087a0b1c31885d1140510ce259883f12ee1e5c4af42c582aa0a5462f8f4716d105360238fc6807f07f48498aa0802b0b143338529086618640a684710dee3eac1dc81c1093a137401f849b002a037c2b444718a5213742958667058a18640a6863b08e2135a24dc1c109362c12238c1c1086602e401f84dd173211c45c64619858a08f429484f908222392162c52909e20b122c2c65b0b0a1862333c4110832105c27087ed047a2aa2322d1111bed190e33389ab0c86199c4d58645134e106c20187b7130a0714292466d9ade166c6b646678c8a269c11e865f0f6e101420a898512f2163c3f79050823b196443487230dc214a408e41e7824a079a322c645047a105c4d5464588321eda321c41312f11906424884b0abe20fa31fd17b111d18de42487b500ce25da315c06b0f190a6614c90ed127106ee0dd890b123918566ee831b20823f6a308c00b01723ae47ef41878296092c39e41298252061c4ff460b89621702304cb150c0b3e0422b840a8c03102c13e8e7287fb09dc13883fc84f309ec13c8d1e8bfb42dc76a886305ae22d22ebc1bd036e22022eac545043116068748a3a84630aa411881ac8a8723747c0402799ca2dc46ae84591e05008601385ad17c20084641452580163ea225cc48f09723e02254c1191d11041e25481071a09146625d8f8089b3193c28c8cf2892719247dd8608887b150c163407b800e01ea0eec04b010101ee82983970742002c1b48549006e01ec0258e1303ba096c2a78c1b052a45b4249843d189224a20eec54920a6002c1d0864d0a9e306c0ee449391ee3b1c2928dbe88db011c040412f825e4212197c46d2102006421b4081865e0202239cbdf0ebe30221f8c54d07550f2e55e85d716d10ece25d8aaf1f010e3e2e390eb001d09d613a8273001d0dde5b0849286db1e14450840f112500c60198640804700c4017802286cb02141b3434d8caa193c57c42998da21e920f0ca450a9200241b4854f069a0db42a68377002a30f421c81e105322d1c25d429998e208d419982990b6a1054209881a8533105414c4333882a0d920f0c0150872004c1b48433077e08d40f08333152616d444a8365882620720f0c01508722d6c51b910d03c214c420641e189b2409a0b1c1e102c6294c20287d682c70d943f487ed0fea1e6c0b183b306360f8c5d14365880a242454690231529078620a83ff0ffe1f643fc87831002) (ReplayFast.packedGroup 6 0x373a0f7c1ef17f90b7621988ed0ae20be416e82f705ff10cc2a183a5236d0b7647682f905ee102c23082dc85f3432c7ec89dd086d0bde14a82c085bb10cc2a184ef074a305a16cc40b07f246dc230856c859738340d29192856f1bc488440b3810a102c059856a853f08f453f823d15ea0b8c457429d955a127c490425f88a61144007424191d635fa0fcc40d087107762af85630c85070632184ad092906ce2448f8083633fd481f81ac831700dc0ee418983120f8c1f08e9a831333041ef8cbc827b108c68a84591bad04ee14e89d882273e04205844108b23a42088c0251ee5043e8b984ee81eb18ac05240f39ad24452058c0b1168503b68f0843c8103005c009808081af0ea42b840cb8a6614d4318912681673ddc07b80f911c1008e0118d1481630ddc1728ac4815f1514057905f03d6005c81a40af8a8a39a4057912b0c4215c42a4838b056e08e441540af8be22d2a056c5490b42151c32d874d128901d629881c6805b04fc19582e500ca19240d885cd0232126438f835316ba03b4016868d0aca15742d980ad01621b3423b83cd0aee0be2023c047015e29ba023ca6f114202cc50282d500ea03d405c80cb0d820b642e382ef008e3a8a065c0f500ea070429281f8816701d40e080f500160d7a03ac13b14de24640598ad100ea032c56e84912019032e07a800b114201c45718ae5093217340c4831b1f8a1b6c2ac89d680eb121445080b315a224640d780f50172032c57180d715ca209456c8075061a290c2bc861a80eb03d457185cd0caa121445081190016057419d80751b1e2aea06bc8a1037e28142e68655023206bc07a8369018e140c0c4831b21921b6c80c8fc5107203c407987090d961d3c2d882cb0e6211ac512838722d6361a065c4b5016724640598add09f22e7405980f50c2207e2059c91901ea12c4065865300e213742898abb15ca0c6c45081af15c6340436f8699027a1b5c35d86db0d9605742c680330eea088c059820503b2043c52189eb06221b3c06b847701e6044a087cae311420c24120829f144a2e5486540f581ea2b94537864f114206e409d8a9b02ba029419f806b0db61b5c347874f0d9a125c5688ae321be1c2c0878139040617945128111031607642e490f316ae290c12082f682770c8453740f5914229bc17f8a9b036603d409d8a9b07fe01c455d86f70012363c003814d1c1903d654d8a6f04be2464502841115ba03d432e852681eb0c5c45081b9066e1b6c34780f50149097e36081b388222b720c8c0850cee102a0c6c2e50149032e2588b24815f0294450880905ba02bc56e904b0d2102be16e81911232202403282df037a1b04572864f067e1b6c36f868f0daa04e42028485157606cc0c680af01961b0457281c3165614d43118ad909ba0ec480341b385be20240c889190d822b9432780650366097a16ec80902322b4420c8add082a0fd43298a9a832320240538190836720243e8840515760b7c0de89190d822b94327833f0db61a3c0e181cd15b206cc1878319148628147fd814b028e03c408283830a1e3c520d9c1bd07c641620c8c2df032219f436e81b315c506464048191082a2a6a0c8c809037a0d8c06580650fa602c455d903d069e064416f865315a206ac571419180ca0b7c56e82dd0cb2097c0c880af01621a440658abb0e4a12421b1c0af1f090c8605282df11410bfe16f80a485bb2b7420f8a9a82ef33f464481771935068629e823d09b503ae2fb838e81c306840cb80e101d60a4a033c36300ce01ac034878480cf1ebc033884285a325bc3d5840f12ed0a0e264847c836f1d44085417f92261d1c0bf854919de0b741ce8913047e060e81e83be82ff244c4a4411d92721b1c4b840a585060294424898f128203e408e85bb0bee171c007864d0f6a06dc32186490d3a265c252817f05fe3b2c1b58c2482ff04740528941063225a2052c11d1092263c19088cb014a060c4a686430b6a12942e7817f05a2267c00885e90925060e052818312b20044194811d12d20a0c3da8849036e263c38c86d90e6e382432141838642232c1418182814b0c84465811d050625a41878959014a060e0c3823e814b0c8446586432146253408e89690c9e0a0c3da8849036e263c2da84a5014a05fc24d8183134a267c31b85ab06e905fe08e82830f6a21240db898f17360b4405280f102fe2692190c849131e047414189690642256430a8141133e35ec11f4321823a21244c7832112d10dae2588636823b25a4424898f135a0dac46580f705061ed432183290caa12941c882ed137a0f4408e8637132e46ac45943919092263c1948643094a3e0408ec8490506263c4b489ad06d6232c1948643094a04744d2865501ee26f41e8863706eb12c44cb436b8d820bfe4d2828308321ed2173c2ef1f010a0e4b4898f07220a0c4d2864306d61b044d682e70e3a2502173c2e7129a0a0c4d2864306d61b044d685b5038a0e441ba895921fa052c125862f0c7617cc180899f0b56265c8dd82fe86eb0a0c4d2864306d61b044d685b507220ca40dc85eb061e004458c42e785062694321836b0d8226b42da8391094a0ca40dc82e686d70e4414189a50c86129432a8329119611c407b865d002218b44f5894112b204ec2f88ffd08990a0e194836b09e613d426f828286d73de41c842f7861e0bda190c13f0c29)) (q (ReplayFast.packedGroup 6 0x464c86f80f707a2064404a840b1546045c51190e91eea28f48a084bf061a27ac01c8e6508b639d2046cab3111a06345598047002a223486f808d156a16d47c084b714b206e485e80ab0b9e0c3c18c8a23147a43a44f940ab808e16d44468339037242f436c86270e6e13f4547408d82f61b0428c401594b22234559808d156a0054360890f108e3e0c5548141008e13a407b81af018e0afc889809113d61b7c51e86990c3617c40b6828d0a9e468c1e084d4802b22345568047057e005414e408d911a0afc023808d155a127c2798920811b296402384fd111a031c15f81b90c9e0cfc36d86d70db21aec39b808d03862acc86f83d1026a38245518a23147a092c092814b217e33a47cb81d9040a08c405582211375031e06b80c7121e223419a8a59018e243c06689f281af031c48789f3111a035c52c80cd81b6033455a40db908e0afc02386c10c42137414e40cd8372011c2dd8319209a033455640d7911a29644f980c7121e035c18c84c11569035e0dc85b1008e031c4878847019a2ab424f842c819b011c0e686c115522ad427384d8818f27cc063831714b1031e02389f301f6056c1b2408d8372193c2fb8595067a1b7c34c890f011a011c051c50102e50236487808d1552050430a8046811b02340dc864f0bee165419e86d90e6e1b5c35d890f07c6236c05390770fe228f400582391b1e26ec54882f3044502362fb8595155a4134023405780e6015c2c1823e80af085c0bc8073045a02340418056811b05e42c181a880af40f40bc884700ae3d5c06d8581024a161c7ba85d1049a15342a580a30b7e031c04691450f560dfc0ef408d82f2160c01d81b103860232063c583014a1d5c2108b0881470a5423f80cd12ba338c05183b91fa9023e039884717b205e410b8583014a08fc4a980d680e7002c047823900e6211c10c80c70536060402781e903d60a8c00b8215060a18ec1fd81308303031c039800b04723ae404781810a9e07160f58425211d031e03981c5108e002c75c808f030208f417691d905560a0c05280c7082e4542063c8470016031c02e859b03ba308c6e286871c290aae11c821916b2152467741c5908e086400582391d72023c0e282ed23b2025a141c8470016069684c83e3175901ce00582391d72023c0c080c7050602e410b85870a8a01cc0a98c21062a15340d24153801608f41f840738a8a0c04125854d03d20b1c87b8bd902a601ca141c00b04723ae4047818105060aac0f481eb084a341a155c00b1d720ad40058eb9011e0604706854f053f143414a42838432002c11c8eb916b2025c1618215038a005c0f582ab05062f6415d863d0d660a7a155c00b0472086410a80131d72023c0c0854722d90a7e11e875c85070b1c74641a5847a0da42b8800b21ee08f40d240bb88220a7a005c2d91226002c05d8007047a0a0c16880cf88260292005c2d90016001c155891300b608f48c982dd014a20fc4af865703720cfc36d868f019e252c16483cb0c85033e16e800b000e464c16c8239047a06a47069013029a432c06742dd8472404c005800723260fe416cc00b20a50b4614d83f88557153c003854b1c1a0a0e005823d232606962098328819f002c846800b019e244c0d286f7232618cc7b084b884b318fc320405d80ba3b4c2a68eaf07ba333206cc2910789033660d864280bb0f8c666404d819a01340af823d01fa19342e38f471f02055402e40cd8e26160c1d08ad5009b013411d9012809b08f438982831fa21d1c11d82ab019a00d406c8ce3052201341688ce3209207247ad82591faa13447f442d1847a1d1c0af83b71f02126c2ce817d0e210aae14a854f052a151c155817d0a3e0aea155c2c70b063832141c28302be12d2141d0cb0b061c4c1d091b282fb160c044415f82be414c0af85490cbe160c2d2844301120e8429d8199057608f43a382c70e8a3a320afc65f0b0608f4389815f05060e9425885a5088605f43a380490e8a10143018ece85072e2432f8f670e26057c2c1823d0e8e383467783bd0e8a131c2a38fd30ea223d20afc65f0b061dac0af839d0a76066c3b742078b0608620e5cf7d03961a9c2a0820684df00d42364245852e0a5412a41df996233146638cd10d7e32020c2c04b0309035e168840708421eb2056c7ef0dc501f6220843f001d01864438244807b001c01e813d1a4e01f40ff8045015a01840f4823b01ad018603082ab0eda0d0423e80d6815b3d5c8b582ee80fb0be461a8bcb08b230b2022d1df08462db201ec2f7007a01f40ec81f1008a001c05641cb8bfe45da056cc2d1b3a2fd2022c84703e607c40e581d9000e0f0c0ef802518622fd4619832f08be309c6178557008a02b42b8836904de1194141426f9fb2427c60182f5185102b60f88c33015a427c43840ad83e207cc618832f184e155c0ec846508de11f426480ef180609bc17880ad0be90a0e7c78c190dea1aac7be426f86860ed413785750ae61b0c0158c290dde0d441f6835880fb00f40ec8aa70a86298421982dd05b20bfc8db807d050500f617b803d108e07c4003830908c20f6c5ea430987b6317201ec1d9081610cc16e846103ea16841ed803c85f3108c46c42f785ee0be44238fb31ba90bd62d482f485f3211c17c83db1bf10be6423846107b6347a17bce3108150a0e21b843908de0a0a09ec13d0946) (ReplayFast.packedGroup 6 0x17f4210832081b3160c080884713de03ec8c980d905622ada07dc583002a038e20d82b481b3160c4238fff0605026e4178421067100861ce82750029006600c85830b8215c200cc0190b0608fa00cc179010605e404d854d108e00642c182170042097406c86e918be09b47b986a90dd6038c2c3811a81c7069c17083611eea0b047c08e8117a2304a04dc5c70ba602b200cc09b04aa038c00c809b03d9038e04d8583108e05e4041854517b2126c0678a46813705e4056809b0386152c10b88470a9a1d9c091409b8a96026c42380832006160c7a381550532317c609409b81f60abc04d804f0709026e07180ad0416095c07d82af021a07ac027822f1af6026c7ea86b31eda058a07dc8472006432c2a58177029218c415d812102ce3f1c2a6814501f505de42390cb2006065c0cc82bb0c72059c35a8257042e0c1a0b3cbd91e8e3e040e08a5082933d8405641239eda122404281b71f0103ee08581b280af015c04740ad8b0602b2075c1c705f606b2073c0e70359037e042833901d5032620182d0811340f43ae404d8246102a01ac583009a15bc5a38eff006a022205ec16722b100d6026856f0b06001c1d682bf168e3bfc01a836905de096c7a1834f0b06165c1db8a7109c6190c0bb80a1019203ea050c1db05e606ac17b408981421202026c56f0b06163c5a38089006a01341c98b9f0e86153c8e98583014202f417786af05d902f62c18188809b160c5a380890b1e24fc25a874306b623e45cf8007009a14440a140a1916210641a940358762197c31885830b1e07dc01a80a1017a09cc3a18afd15d200e447c40bd806a0ec432d865f0a2a21642c18769076e17e467d40a18ace00d601a80bd0e1e028409940358762197c31885830b1e07dc671814901be00d401c82e704e6063a173c58f03ee338c1d8865f0ed20b9a06fc58f03ee338c1d8865f0c62007483f80df120e1d0c173c3b705cd0ec62c1858f20a10e961f98cee843b33bc84f8142832b065410e83e318650aae71483db07923862142c89112f6019415542738a9233bc11d827305de0864143902e84e71674706419587ba0872018c031032a36d41398dc0832b09f413b8e6e8063356468d83fd081500962a38194804700c4012802284eb09d420182848747099469a41b5882a104c0ef400b801606d206dc00b01b5035e00580d6818f002c063414f8016053a056c00b01590616005818481eb002c07a40b1801602c2028c00b00a10a660058298873b002c3fe4075801601d2025c00b0095058e00581628723002c2d741e1801607820b8c00b02e10db6005836c8267002c099437180160dc2033c00b00cd0e3e005842e80bf002c02f432d80160cb218fc00b063d05a600581688717002c46b401f8016007a1c3c00b0fed04de00581368187002c0614149801605221c0c00b10590dfe005882286ef002c1fa437580161b8a1b5c00b0ff50406005810086cb002c223430380160c0a1b1c00b090d0d7e005883286b3002c7eb43538016180a1a8c00b0d890d0e00584448683002c3e0433d80163f4219dc00b11590ce60058794866f002c5c3432f801614b2195c00b237d0c86005912c862f002c326423f801608fa0e3c00b038d0c5600587848623002c3c6430d80161f0a184c00b0f9d0c1600587bc8603002c3df42ff80161f1217cc00b0ef50bde00587b085eb002c3c942f380161ea216ec00b0f4d0b66005877c85af002c3c142d180161f62167c00b0f210b260058816856b002c3eb42ab80161fd214ec00b0f550a6e0058780850b002c3f442838016204211ec00b0f3d08e600587ae8463002c405422380162012110c00b0fb5087e005880283df002c40741e980161f8a0efc00b0f95076e0058778839f002c3f941c980161e2a0d8c00b0f0d06a6005878e8323002c3dc418d8016207a0c0c00b0f3105ee005877682e7002c3d0416f8016206a0b6c00b0efd057600587dc82a7002c3f0414180161f9209ac00b1025034600587e68177002c3e340b980161e22039c7df0017002c03982ee8167166c001407182de2c32036cdbb03fe3a82005c07100160da4209842b01761462005c0d1001602e410c400b80e63d1c03680d1017201c40c48e8d0de614540058b0480db02cc038823d00d902ce03980fd00e208f40598417032102be2a380ae81a3464c03883b2812721e4785407180e2002c0278ed880e301c40498141058e002c6c78643047a02940a9840301a204d425284b11f01050611e80a52196100c09ac00b1b1e0122049c23d008e01c4201800b050901c6038807305b501c60058bd9047a15c405c8beb00e2422c4ca407180162f6411e857102f22fac03884af021e04d404985ff039d024e10f88b901262b9a09ac00b17b208f42b8817917d6043c0e785ff026a41b43238071047212bc0e48653058e167c0ae81b902820cfc51481db1395057611e8403116d050611e84a50372011c0ae8a27067e0b3c36b413580162f6411e857102f22fac03884af021e073c2ff8a73110a1294544410f97b2151c0878c1703de2fb2087d175021d045e63783e31aed03ee1f18c508107002c04140cd819a30641ee8bb0819b03342a68c2281b7211c10c80d7844e08fa066c3e31761031e52b84190fad02ae16982d70c8502362c18380802b2acc52c8655011a243c00a8047111a)))) (q (q (ReplayFast.packedGroup 6 0x14c08f80450b36011c7ec8060808b347413d8df6807f0534002826d0305001601b814d0b82065c159804d06d201140028037029a0da42e082b3072e000c2ec859b007e3c22002c037029a065c2e082b3000a0f240a74005806e065c2ee8369029a17041598045072e176c786804d005e05640ce812f03aa034c06a86a1000a1ab40c58e37048a33520cec037032e176c0a683690b820acc022818b058901160ac819d0bb617740228f8d1e0106760ce85d907b63bda0cec159008a47520cbc03702b2060e14a86e8829f176c2ee888304be3c6c8e98f3a806f065c0a7814d0b8200dc300819d032d00de0fa805b006e065c1b4818306921bb4355814f0816391c1a3830b00ba151c0aa41f58306068e2cd8046832f31fc02d8037029a1704331414f80b6065c0a7419d86d2060c02d8f8d006d053e0a783690306016c01b814d0b8236e41a486ed0d563a8c73986831981065e1ed80368307016c01b814d1f02060c22a844f032e09bc74e419780b605340a78182809b102c007804d0bb635d20a6c007029a0e840058e0c82c707d420281e8826f05fc09b40e9824a03a4068412381f20b5424684a880ab015467740f38842107416440bd83ba029202ac2f704ea065c2e284cf00aa3f242a786690c2e184c30782f7098e058c2a3891504320efc0919013017a0e9c0d1833d04a902f62a783bf01e60d6c1cd84c311aa02f426241238a9e10ec1d7819d03ee048c123825080ab185c30982f7032e058c2e2891504320efc26780c501e6164402a835b126501560e3805485ef14140cbc617064d004e009819681eb004c07a41b5802606d204dc01301350226009808881b7004c06d40d78026035a00ac0130029002e009800a830b004c0c240f3802603ca058c0130161011e009804682ff004c0bf40a580260292025c01300950966009825885cf004c2eb4033802600ca170c0130ced0b4600983908597004c1a242bf8026198215dc01306d90ad600983708563004c19842ab80260e3a010c01300410aa6009838a8187004c061429980260e02147c01306fd09e6009837684eb004c1ba427380260daa080c013020109a6009836484cf004c191426580260c0a067c013019d095e0098434847f004c1a8423b80260d0a117c0130681085e009832a842b004c2b8420b80260c42103c01311c5081600989da8403004c52641f58026298a0f7c013116907ae00981ee83d3004c0f441df8026077a0f3c0131205074e0098862839f004c50541c580262a120bec01314fd05be009816e82ef004c50e417180262bb20b3c01315e505460098af48293004c4404145802629da096c013124d04ae00988b6824b004c543410d80262be2083c01314210306009823e812f17fc02e409380260cba046c013021a2212045c013065101c613280048093012484c405382b209e46fc40498bfe00d65be84fb0115004e01a80070026121404980710092122413383ad0e5e07aa024c0490cbe00d41768007047604ac00984850126160c0e9876d1dd2475c538828702ee14dc10c835d040a03348af8367025a05c2024c03505da001c009848501260edc494876d14e207aa009c0710b0633bc0388583049200d404980710b06001c0048145173e041c32f816705de0bb410c801303864024862809700a604940f580490c86101417b81db05e60f4411c4013806a160c049810704320bb417781670a9e02340388009173e05140be81e1000e05240f590cf00220cb410a80c10962004c00b85130b7a05420a4c1c50069041e049854f011a01c40048b9f028a00d4003835f020e07ac25a908f05da0aa48218fd5009e08cc805412b85de00d2083c0710a2a2164060c583020d024e2a480711e3100d6060803500e2160c7468353080a024a060c0710b06030467781491d190306038858319de01c40e780c10106160c8dc812b1d19073e041807103ea073c2a4858304923a340f5836f21a60e348c941cf80e2160c0418e8d03ea05260f0919280e3073c01a808300e205240f38a710812073a0a4c071039e00d4041814904022f640d042018476073c01a8071040212140a484d3091d08060e7814900e200d41058207042e46e42a7829502aa08044f84207839e00d4105814900e2020c0048206842f073c01a8083029230e2105c071039e00d404181f514e2160c16542078c6a0682038c2ef0b0608645cb807121ad031e0638411082a054a0f5c5830349079e2a481f4839f1bcc10341c184d20332095c58306a604ac20288791081060e302803682bf0a9c17e40b590e20aac0f88dde810303340ff805c806f06dc01b8083016a3b947414037836e29140e084311f02020401b8183047d00de2a4815f02fa00da0e0c54d1d1900de21880370102179c1db41b7836e302c2a6837a836f0f745d741b3815a050a0d5c1ff1c3d069e20d85b9039d065e0da8413082a16e40b740018c921734147800108d21c5c38285990bbd00f615f803c831f063c4f4841b0609063e182818f082a27820c7c305006a10144f140f580d203d20c4c2e3035502fe05f81e6803f160c00f4177908e3e0a0b3c583146d058e2c38f9a8293160c5a341458b062d6a091c50b08990486056813082370b8c2c4406f86fa01ba000c649000104362bf888081f705e406cc54b01b215142c180fb0a9a211c04190f681f7) (q (ReplayFast.packedGroup 6 0x144c0dd8bf70089006e1cc903d04f20e6481e839f0a8e05e42588cef07760efc00d84370286141c2b3804c807f23c4558402d820a040c7fa82331eb208440994001800200b4061817c805b030c00081531502023c19d802d10fe31a453a8725018100b60638001800200b420980e2805b000400a841503d10006002808f005a00fc32980470002028c5444001855a106c0a08073002e057411085b50001011e0f48125038a0b9c02385b500bd00fe0458162807b00f4013402d800a0734029802d0ca600fa046c17f0a9202d201fc08f007e026c7b68427011a0ad417280b301d2034c07b80a6816706040f3840f11f5029e27e85b50e02118c2b0870303d2079c340869300ca029c65c409b8936023605b82b48117106c064402d839a014c00281790059017e04781e901160524092814500ca2172016c03f011e0ab402f849b0ac2028c2bf8f350a8e026c79c81570b6a28b4110877111fa21ec0168a6880a700fc0478005039a12c402f856102f20304029808d16de153c1c98f3f207a09e42da80e880bf017c023808b0292079c09288ef02890236047839f0a8e0e6410e8cef207a0efc2b3804d008e088415d8c6914d1014e06084b1039a00140bc82b1011a0e7c2a3839900a633bc81e8b2e811b023c01f8005011a0b9415880c1039a017c25880b9072640f405980e9051e07a432485b5124502e6060814d000a05e46bd905f056e2eb412b8678816f129406940a3910a03446348a7a8137004c16d82ef0b6e3a8c2a38e9e811f029420d82f280fb211c1db8b5700f3417c060406f81ee43fc74481190269018e148825d002501860798151083e05ba02ac27706cd011619b80a4804f055414a8012802f005c167800500c1005e00b817b041615fc281801700be05b40ed817b041606a41a985610c52154200bc20b008a001416781a9062a082c0b6802705b202dc0e48413002e0a6c32982b4802f082c2bf81b1004e0b642f580170416192c0d485b50c0e1d843a7835300a9009e00b816d0416009c6bd80b909ce018c0e4894f04ce0614392836280c717dc020801301f615fc2dd85c71dad009e00b820b00c215fc27e80630172100c01382d7082610a414d86530361018e2838243032501861058045882e072200bc01704ce05b418782d90632004c06081870e4d005e0b6830f05b20c64009820b0386005c7fd8147020a0e0c20182d6802f070c18782d90416052c18c8013039a100c16b8045002e12741e083f6808b070c7fd8f9719c6448c09382130ca63f1c10c854503da023a020c1c30296286c0c3820f0c761bec7cb8f5d046d009e105864b025205b2009c18f00260114020802704d200140bb82070636018436f8699014e028c023406184d200140bb8041040e0c6c32791c1004d01562e6848b21f1010602080458026074a020c269008a08bc76a8055000a00cc374865307da056c1b48027037a0b2c19f86db0e9e010450090eb094a178c2904041837a0cfc36d874f0e121a3c24c81190e3e472c383818920ca3a2402080630ab60d543428f7080ab09a4022822f0dd2194c0028867141e0f445044045802606d400a40278026077a012c14d010500860db80370105004e374841b00260bfc1348005061203ec2bf8021061a43ac245910080430014184857f090a0c3417c84fd21d60114000852f0176391406f401384d2106c0da822f0ca60c02007c56501790016007854f000a004c32e8f610336066401086c1010a145c5948587130244ac013847f0049009e02380ef23a6093c359840313f10096023841b017d004e2c3912b000a19747b0819b00421b0404285171652004c07791d30d66093c117401380420014360808500263db416082e90225004e00280210d82021403080130ec617ec1bc4013800a0084007865d1ec2066c36080850b0e1f5404281b5045e04041fd8395022e0b84042801308360ce408b4013810a01f4336841b0671003e36080210b0e001402a8085001e042c1778e0c801f1a54262802708aa11641f18c66800b00142c380210d8201e4009809b0a9e00242a4802500de0054258800e80df02147a18403083602cc19c8bd51ac235fc120806e801f1b04042861b027a0b84007814f0dd2073c1028207020e074c09f85ed085213fc135414f8b7205c40b3820103de04b40d78696827b021420d80b306722f5468f8d610482446204dc01300421b0404280790b0e01540298695096200540d3810080ab161c02a809a8213106c052409b8b0e050a012c54f0469004e03c800500421b04042801303c2026c012800e817f0c34118823d04420c540df821e80f3011c242858700421b047c1841b061a088c118823d09da194418a862d0441014e10e804d84c60f741f18078800b020c01086c1010a05fc002854f05de0132002c083029a145c01086c1010a161c003817f00aa0012010c5870b8a04f4895861b04320b0c35980210212171409e8cef04321b0430d805305860a7c17680c10422001c06b912b0d6626041a582bd22820bec12680e7003a14c405f82d1049104f60298326825f086408fc20f018104262e2862080a71974282805281a7011c52f840f0441014e2f7861f0c3901162e390eb1e7900fe0e2841b0281001601b814d0b820014026813d007e014c0d18044809b0e5c0a68005006e170401f825b0212) (ReplayFast.packedGroup 6 0x21dc185401f801a151c14a80470182013400f801b073240f40588e7e809b08540064045819a24040db4025802e020200cc01700890036006801105da005c0068847054642641ed8050801b03040268025001a006402a84bf041e086202ac0130002005c05581b70022308413f806c809b030400b8011009a00bc0e8404d84b60154007804d002e004424d82c7007e06dc7c6845500d9013602a800f052a092c02680c1002e0044017803f0626308431a822d055e113c10c8815015a0014119835c809b096c7c6804c80ab0a5401d8011002e00fc1ec881480a301440f881aa80a3005c0434045808a07fc1ea4031802e30cc0f88e20804f005c1b94025802e004c01281b7081609f4732805d0712308401381650c1203e4225845d0a960c947358031079e19ac733404d807e0042020c017236e1b9c4fb403f802e00fa012c27100a9005e008805b010600942e080170a92062c0038021066607f40014017802e020c0128136802f005c4c180410a8e01340038076809b01340414041802e096c04180250b820da40288547009a3e3402081f3114e115c4884051802e096c041802506d200f47c640419f1a233c22b8174802f004c00b804100a20c5c06e4051862e010400985fb00f50106009833d00b6151c020818b202e001c01082770571010618b8547002e004c02d8041004207f404c40418a8e005c009833d069a0584020827d00fd01061d18366802f004c02d801704e2001c0104017868e020c01285c106ad0046060810900a2064400b80010c860b8c04981b9014a450c36c873700b20aa4008847b0c1a0b74020801280b300040c882f5220a08e2028c0050125005e0848016808b347469481f117a500b62e08079008a01442a380630182083c0058875114a3e0401680cb033d01462e08218808b17042a3821900c6047c29f403b80a2024c022803a80a300ec0bc804704de0144029c0db0349014601d8179008e09bc027c07917b1011e01d839902f215240238045043203140904047809e011c0068287007605e42a4869f041a33a2027c03b008a011c006828700760e6425a8925084a01d47af8c990906013c07281f8808f00ec0228047009b0304025c17920bd011e023854700c6293c1294047807605e4097403b8976003c002801503c60994025826f001a121407884b7009a03048c9903d036e085c01d85b5008e0a2c7ba8051021e07b41168f5d0a11012e026804a80a325c4321829d107e252c2da8888809301248af404d801a0a1c423807908f1012e002800f04ca08541378485018200048c981b700ce012c18d90ff04b20172025c00f001a12dc18f8475044a08ca023c26f001a003c8c981b7002a0854750859b1d46015c021c56106b100360068047010a141c021800501f6255a006c047001a0214025823308ea12d2025c0a9015a010c006804b00a208a410c404b815a0e92023c0430366001407d814300870024006c2ef001a010c022c01d0181010e060800d029a010c0228001002602241d5903d05a6151c11f825d06322de42248386808b09842a7806280870bbc07e8084801b0034042403b86b2190a006d1b90026003419a803b108e188402283e48077085404180fd01b20cd400680130c4a216c021400d801e085419a8083001a03f406c821910b6030401d802f02390036023800d009608cc11480c080970a9417540478026018c423891a808b099418c8000808718840db809f0f920a1201dccc31d460fa47424033899e0bea017c22717b1003e01d800506d2003c022804703ba190c000802f002e0d4c0c884ad03721d542da8066805f003c2108044801f003c321804b06d2020c01d80050182000401782df036e0bb401981dd04ca033418d830f025a061c100403386d2020c0078643000200ec01782df036e0bb402581b9000a00cc10a820303b201340218058809b0b7c0dc833f0db61a3c24b8283084205c2021c84718b22d5c14480cd0bfe316a017c017084207ba007c369010600ec10a800f005e316c00581b7108e31645f480c100020bb410d8043012e005c002804c80870a5c32a81b7095a046c0dc804301221a8436d86ad0d7a1a3c3a786e50272179460281150b960a8c0f28bf8809b1084095402f801616c4007804b04b60da40418215036e0a341448be917a6301401780d51ee61aa43448053009a313a029c4a1095a03fa026c485009a105400b404d801e3374000404b86d2020c01d8005042a004c0258053001e0134066827f17d1014e025803b000a014c02cc10d08420632029c3690106033402981dd082a05ba029c369000a0364041821518b217fc026c5c718b5012e067804780d201ac00b404581ea029201dc06100960da410a800f010600ec256890c8077012c03581a0803b006c00e803b096205340bc83ab069e002c022841b014a2dbc0ca81ff1f6d011600080170142062418e81ea8077053400d801d07560014000803309621214023801706a605bc14182310232048c02280950026070c078803b0df60b347ee851f097a3efc14c40478c8600740bc814d032a106c03281ee803b05e400e8218808b005c0b9806f02dd00761a58393207a089c2a782290422006c0a6804505de0bb48788059003a038412681ad05260af429889f5008d01165ec8044808f001417782ed21e2016400e824d1706))) (q (q (ReplayFast.packedGroup 4 0x1e437f401b804a000c2a780c120be0066028801721320fa45d64003800209fc03840018032000c00082610002152400180130bf6009400840198a9e0002001c01700360a1c7a1825b051200042a488471ee61a9c39580c1043201e40088025006a006484c8049175a00a41f583d717ee007c0028265003a138c22c85c303961584001401f818208ac1078011002e000417682a7003e027415f815f089a1324266816a803f0a2400b8011018208a414381c705da0a9407380eb0066132c0b5401b818200040088549002e2f642a6905e801b00bc0084001801a030410a804b0022000400982ef002e11cc13f810e80030034000801b002e085400f8fa30751007e12d800d0a8e00041438011003600f40078f8d003e005c42381110d4e1cac35086b70182086c0138bf500623dec2a085a700461ae4178820f041200aa011c017185607c470d401f802e00342a38001108e096c1438011003600f401180c104960a8c0078f8d004e2fd401881cb003e00144b38417078d007e013801717ea00c42ff803d04e60a8437d81c301ce3d3c046401b801a08540608399207a006c11d4001818200342a38001009a094c10781328003004400b801f001a151c14a825b049601341b4802d000202bc020810f15a612ba000c001002e01140fd81691f02) (ReplayFast.packedGroup 3 0xc00b804e8007006c001801100f2004c00080090a92151c14980470285002610c80130002005c5d6801903ae0024353872b0a9e0a4c024801d007600e404e8281038609ca00ec009002e4264012801300020a4c01a803b00722ba45fb80ed07a61be40b5401b8036000c00880130432035c00080190a8e0a4c00e8017020a085406b80c105da08447ac8ce31f7e04c200ec0130432035c00780190a8e005c2d68f730d521bac00e800105260304176820f16ae0aac0028fcb00fa2f946f68f8d07d219ea00ec017019a009c60e8bd10bc1006e008821901ae005c2a481a48007004400080170036151c00181c103e2)) (q (ReplayFast.packedGroup 2 0x14423821500050016003854902f20012003c179000d00060008db6800f000c003800b006d001e00180c1001a04ca002c0011f6d000e008800700a5000600188470002001400c8008800b000c056800504b603ea004c0130006211c2a6801700ae00fc1ee813a8007002400180010033151c03140098022) (ReplayFast.packedGroup 0 0x440028003001e296c00a82150022008402180008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24184 : (runProg 6 (evenMask 217) (s24184,get4 s24184 0) p24184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h70 h76 h82 h84 h86 h88 h94 h96 h104 h106 h114 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24184 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4882,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z990,(R Z5566 u106 106),Z990,Z990⟩,⟨(R u40 (R u38 Z2032 38) 40),Z6790,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z3196,(R Z7332 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5009 u76 76) u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1307,(R (R Z5748 u96 96) u124 124),Z1307,Z1307⟩,⟨Z2240,(R (R (R Z6906 u70 70) u82 82) u94 94),Z2240,Z2240⟩,⟨Z3399,Z7649,Z3399,Z3399⟩⟩,⟨⟨Z484,(R Z5144 u96 96),Z484,Z484⟩,⟨(R Z1494 u94 94),(R Z5955 u70 70),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2367,(R Z7030 u70 70),Z2367,Z2367⟩,⟨Z3708,Z7767,Z3708,Z3708⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5288 u84 84),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u40 Z1830 40),Z6559,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R Z2775 u22 22) u50 50),Z7171,(R (R Z2775 u22 22) u50 50),(R (R Z2775 u22 22) u50 50)⟩,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4904 u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1150 u24 24),(R (R Z5606 u96 96) u124 124),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 Z2049 40),(R Z6836 u94 94),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z3228 u94 94),Z7360,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5039 u76 76) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1366,Z5775,Z1366,Z1366⟩,⟨Z2256,(R Z6931 u70 70),Z2256,Z2256⟩,⟨Z3488,Z7686,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z555 79),Z5183,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1522 u22 22),(R Z6054 u70 70),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7052 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3763,Z7835,Z3763,Z3763⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5305 u84 84) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1859,Z6703,Z1859,Z1859⟩,⟨(R u88 Z2898 88),(R (R Z7216 u82 82) u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩,(R Z4766 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4929 u76 76) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,(R Z5689 u106 106),Z1235,Z1235⟩,⟨Z2140,Z6857,Z2140,Z2140⟩,⟨(R u127 Z3260 127),Z7450,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z5063 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1395,Z5825,Z1395,Z1395⟩,⟨Z2314,(R Z6980 u70 70),Z2314,Z2314⟩,⟨Z3559,(R Z7720 u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z622 15),(R Z5232 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6094 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),Z7114,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3842⟩,⟨⟨(R u79 Z786 79),(R Z5488 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),(R Z6729 u70 70),(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,⟨(R Z2990 u50 50),(R (R Z7244 u82 82) u94 94),(R Z2990 u50 50),(R Z2990 u50 50)⟩,Z4818⟩⟩,⟨⟨⟨Z150,(R Z4975 u76 76),Z150,Z150⟩,⟨Z1291,(R Z5728 u96 96),Z1291,Z1291⟩,⟨Z2156,(R Z6885 u70 70),Z2156,Z2156⟩,⟨(R (R Z3316 u96 96) u124 124),Z7631,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),Z5111,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1412,(R Z5849 u106 106),Z1412,Z1412⟩,⟨(R u38 Z2350 38),(R Z7003 u70 70),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3619,Z7744,Z3619,Z3619⟩⟩,⟨⟨Z682,(R (R Z5260 u84 84) u96 96),Z682,Z682⟩,⟨(R (R Z1812 u97 97) u115 115),Z6410,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2665,Z7143,Z2665,Z2665⟩,Z3876⟩,⟨⟨Z940,(R Z5532 u96 96),Z940,Z940⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z6754 u82 82),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨Z3094,(R Z7271 u82 82),Z3094,Z3094⟩,(R Z4855 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4886 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1045 u22 22),(R Z5571 u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u40 Z2037 40),(R Z6818 u94 94),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z3200,Z7340,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z195 1),(R Z5015 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1318,(R (R Z5752 u96 96) u124 124),Z1318,Z1318⟩,⟨Z2244,(R (R Z6912 u70 70) u82 82),Z2244,Z2244⟩,⟨Z3418,Z7657,Z3418,Z3418⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5149,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1499,Z6007,Z1499,Z1499⟩,⟨Z2384,(R Z7035 u70 70),Z2384,Z2384⟩,⟨Z3719,Z7790,Z3719,Z3719⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5292 u84 84) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1834,Z6567,Z1834,Z1834⟩,⟨(R u63 Z2814 63),(R Z7178 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4911 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1158 88),(R Z5652 u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2084,Z6840,Z2084,Z2084⟩,⟨(R u63 Z3238 63),Z7375,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z5044 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1375,Z5780,Z1375,Z1375⟩,⟨Z2260,(R Z6959 u70 70),Z2260,Z2260⟩,⟨Z3495,(R Z7691 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z567,Z5191,Z567,Z567⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6063 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2454,Z7065,Z2454,Z2454⟩,⟨Z3773,Z7839,Z3773,Z3773⟩⟩,⟨⟨(R u79 Z752 79),(R Z5309 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1866 u104 104),(R Z6713 u70 70),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2921 49),(R Z7225 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4773 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4934 u76 76) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1260,Z5697,Z1260,Z1260⟩,⟨Z2144,Z6871,Z2144,Z2144⟩,⟨(R u63 Z3265 63),Z7568,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u40 Z366 40),(R Z5069 u84 84),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1400,(R Z5835 u124 124),Z1400,Z1400⟩,⟨Z2327,(R (R Z6987 u70 70) u94 94),Z2327,Z2327⟩,⟨Z3572,(R Z7725 u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5236 u84 84) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1736 u50 50),Z6130,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u114 (R u113 Z2570 113) 114),(R Z7123 u94 94),(R u114 (R u113 Z2570 113) 114),(R u114 (R u113 Z2570 113) 114)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5493 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z6737 u94 94),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z3018,(R Z7248 u82 82),Z3018,Z3018⟩,Z4822⟩⟩,⟨⟨⟨Z160,(R (R Z4980 u76 76) u96 96),Z160,Z160⟩,⟨Z1295,(R (R Z5732 u96 96) u106 106),Z1295,Z1295⟩,⟨Z2212,(R Z6892 u70 70),Z2212,Z2212⟩,⟨Z3323,(R Z7635 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z447 65),(R Z5127 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z5857,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2355,(R Z7011 u70 70),Z2355,Z2355⟩,⟨Z3637,Z7755,Z3637,Z3637⟩⟩,⟨⟨Z690,(R (R Z5265 u84 84) u96 96),Z690,Z690⟩,⟨Z1818,(R Z6494 u94 94),Z1818,Z1818⟩,⟨(R Z2670 u50 50),Z7158,(R Z2670 u50 50),(R Z2670 u50 50)⟩,Z3881⟩,⟨⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R Z5539 u96 96),(R (R (R Z965 u81 81) u84 84) u115 115),(R (R (R Z965 u81 81) u84 84) u115 115)⟩,⟨(R u38 Z1943 38),(R Z6761 u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z3127 63),(R Z7283 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4892 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1052 86),Z5578,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z6825,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨Z3211,(R Z7348 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z206 1),(R Z5020 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5765,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2248,(R (R Z6916 u70 70) u82 82),Z2248,Z2248⟩,⟨Z3437,Z7677,Z3437,Z3437⟩⟩,⟨⟨Z512,Z5156,Z512,Z512⟩,⟨Z1506,(R Z6030 u70 70),Z1506,Z1506⟩,⟨(R Z2398 u102 102),(R Z7041 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3733,Z7806,Z3733,Z3733⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5296 u84 84) u106 106) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1838,Z6612,Z1838,Z1838⟩,⟨(R u127 Z2841 127),(R Z7185 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4919 u76 76) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1167,(R Z5660 u96 96),Z1167,Z1167⟩,⟨Z2109,Z6845,Z2109,Z2109⟩,⟨(R u127 Z3249 127),Z7391,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5052 u76 76) u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1382,Z5785,Z1382,Z1382⟩,⟨Z2273,(R (R Z6971 u70 70) u94 94),Z2273,Z2273⟩,⟨Z3505,(R Z7695 u94 94),Z3505,Z3505⟩⟩,⟨⟨Z585,(R (R Z5215 u84 84) u106 106),Z585,Z585⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6078 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2493,Z7095,Z2493,Z2493⟩,⟨Z3799,Z7844,Z3799,Z3799⟩⟩,⟨⟨(R u15 Z760 15),(R Z5436 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,(R (R Z6720 u70 70) u94 94),Z1871,Z1871⟩,⟨Z2965,(R Z7232 u82 82),Z2965,Z2965⟩,(R Z4778 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4959 u76 76) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1273,(R Z5707 u124 124),Z1273,Z1273⟩,⟨Z2148,Z6876,Z2148,Z2148⟩,⟨(R u63 Z3269 63),(R Z7584 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z5095 u106 106),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1404,(R Z5840 u106 106),Z1404,Z1404⟩,⟨Z2338,(R (R Z6991 u70 70) u94 94),Z2338,Z2338⟩,⟨Z3595,(R Z7729 u94 94),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5247 u84 84) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1786,(R Z6194 u82 82),Z1786,Z1786⟩,⟨(R u114 (R Z2593 u82 82) 114),(R Z7127 u94 94),(R u114 (R Z2593 u82 82) 114),(R u114 (R Z2593 u82 82) 114)⟩,Z3861⟩,⟨⟨(R (R Z886 u22 22) u50 50),(R Z5519 u124 124),(R (R Z886 u22 22) u50 50),(R (R Z886 u22 22) u50 50)⟩,⟨(R u38 Z1931 38),Z6744,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z3063 127),(R Z7253 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4838 u96 96)⟩⟩,⟨⟨⟨Z165,(R Z4998 u76 76),Z165,Z165⟩,⟨Z1299,(R (R (R Z5736 u96 96) u106 106) u124 124),Z1299,Z1299⟩,⟨Z2219,(R Z6897 u70 70),Z2219,Z2219⟩,⟨Z3328,(R Z7640 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z459,Z5134,Z459,Z459⟩,⟨Z1447,Z5865,Z1447,Z1447⟩,⟨(R u38 Z2359 38),(R Z7015 u70 70),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3644,Z7759,Z3644,Z3644⟩⟩,⟨⟨Z695,(R (R Z5270 u84 84) u106 106),Z695,Z695⟩,⟨Z1822,Z6535,Z1822,Z1822⟩,⟨(R (R (R Z2698 u84 84) u115 115) u124 124),Z7162,(R (R (R Z2698 u84 84) u115 115) u124 124),(R (R (R Z2698 u84 84) u115 115) u124 124)⟩,(R (R Z4525 u96 96) u106 106)⟩,⟨⟨Z973,Z5547,Z973,Z973⟩,⟨Z2015,(R Z6768 u94 94),Z2015,Z2015⟩,⟨(R u127 Z3154 127),(R Z7287 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4900,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),Z5583,(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z6829 u94 94),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z3224,Z7354,Z3224,Z3224⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5034 u76 76) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,(R Z5770 u106 106),Z1343,Z1343⟩,⟨Z2252,(R Z6926 u70 70),Z2252,Z2252⟩,⟨Z3456,Z7682,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z519 15),(R Z5175 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1513,(R (R Z6035 u70 70) u82 82),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7048 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3756,Z7815,Z3756,Z3756⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5301 u84 84) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1852,Z6679,Z1852,Z1852⟩,⟨Z2860,(R Z7192 u82 82),Z2860,Z2860⟩,(R Z4757 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4924 u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5665 u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R (R Z2134 u97 97) u106 106) u121 121),Z6851,(R (R (R Z2134 u97 97) u106 106) u121 121),(R (R (R Z2134 u97 97) u106 106) u121 121)⟩,⟨(R u127 Z3253 127),Z7397,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5056 u76 76) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1390,(R Z5819 u106 106),Z1390,Z1390⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6976 u70 70),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3521,(R Z7708 u94 94),Z3521,Z3521⟩⟩,⟨⟨Z590,(R Z5225 u84 84),Z590,Z590⟩,⟨(R Z1628 u24 24),(R Z6084 u70 70),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2504 u104 104),(R Z7107 u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3826,Z7848,Z3826,Z3826⟩⟩,⟨⟨(R u15 Z764 15),(R Z5466 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1912,(R Z6725 u70 70),Z1912,Z1912⟩,⟨Z2981,(R Z7236 u82 82),Z2981,Z2981⟩,(R Z4783 u84 84)⟩⟩,⟨⟨⟨Z139,(R (R Z4968 u76 76) u96 96),Z139,Z139⟩,⟨(R (R Z1287 u81 81) u121 121),(R Z5714 u96 96),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,⟨Z2152,Z6881,Z2152,Z2152⟩,⟨(R u63 Z3274 63),Z7604,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z423 1),Z5105,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1408,(R Z5844 u106 106),Z1408,Z1408⟩,⟨Z2345,(R Z6997 u70 70),Z2345,Z2345⟩,⟨Z3615,Z7736,Z3615,Z3615⟩⟩,⟨⟨Z669,(R Z5255 u84 84),Z669,Z669⟩,⟨Z1791,Z6254,Z1791,Z1791⟩,⟨Z2647,Z7133,Z2647,Z2647⟩,Z3868⟩,⟨⟨Z917,Z5528,Z917,Z917⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z6748 u82 82),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z3086,(R Z7262 u82 82),Z3086,Z3086⟩,(R Z4851 u96 96)⟩⟩,⟨⟨⟨Z180,(R (R Z5004 u76 76) u96 96),Z180,Z180⟩,⟨Z1303,(R (R Z5741 u96 96) u124 124),Z1303,Z1303⟩,⟨Z2235,(R (R Z6901 u70 70) u82 82),Z2235,Z2235⟩,⟨Z3375,Z7644,Z3375,Z3375⟩⟩,⟨⟨Z475,(R Z5138 u96 96),Z475,Z475⟩,⟨Z1471,(R Z5872 u124 124),Z1471,Z1471⟩,⟨(R u38 Z2363 38),(R Z7026 u70 70),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3697,Z7763,Z3697,Z3697⟩⟩,⟨⟨Z710,(R (R Z5275 u84 84) u124 124),Z710,Z710⟩,⟨Z1826,Z6547,Z1826,Z1826⟩,⟨(R u49 Z2718 49),Z7166,(R u49 Z2718 49),(R u49 Z2718 49)⟩,(R (R Z4734 u76 76) u84 84)⟩,⟨⟨Z980,(R Z5559 u106 106),Z980,Z980⟩,⟨(R Z2027 u104 104),Z6776,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3186,(R Z7292 u82 82),Z3186,Z3186⟩,Z4877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4883 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z995 u24 24),(R Z5568 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z6808,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z3197,Z7333,Z3197,Z3197⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z5010 u76 76) u96 96) u124 124),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1308,(R Z5749 u96 96),Z1308,Z1308⟩,⟨Z2241,(R (R Z6907 u70 70) u82 82),Z2241,Z2241⟩,⟨Z3412,Z7650,Z3412,Z3412⟩⟩,⟨⟨Z491,(R Z5145 u96 96),Z491,Z491⟩,⟨(R Z1495 u94 94),Z5990,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u38 Z2368 38),(R Z7031 u70 70),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3715,Z7768,Z3715,Z3715⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z5289 u84 84),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u40 Z1831 40),Z6562,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u114 (R u86 Z2792 86) 114),Z7172,(R u114 (R u86 Z2792 86) 114),(R u114 (R u86 Z2792 86) 114)⟩,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4907 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1153 u24 24),Z5614,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2050 40),(R Z6837 u94 94),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z3229 u94 94),Z7361,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z244 u70 70),(R (R (R Z5040 u76 76) u106 106) u124 124),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1369,Z5776,Z1369,Z1369⟩,⟨Z2257,(R Z6934 u70 70),Z2257,Z2257⟩,⟨Z3489,Z7687,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z556 79),Z5186,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1525 u22 22),(R (R Z6058 u70 70) u94 94),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7058,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3764,Z7836,Z3764,Z3764⟩⟩,⟨⟨(R u79 Z749 79),(R Z5306 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1860,Z6705,Z1860,Z1860⟩,⟨(R u88 Z2903 88),(R Z7217 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z4767⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1256,(R Z5690 u106 106),Z1256,Z1256⟩,⟨Z2141,Z6860,Z2141,Z2141⟩,⟨(R u127 Z3261 127),Z7479,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5066 u84 84) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1397,Z5832,Z1397,Z1397⟩,⟨Z2318,(R Z6981 u70 70),Z2318,Z2318⟩,⟨Z3560,(R Z7722 u94 94),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5233 u84 84) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6095 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R u49 Z2524 49) u50 50),Z7116,(R (R u49 Z2524 49) u50 50),(R (R u49 Z2524 49) u50 50)⟩,Z3847⟩,⟨⟨(R u79 Z788 79),(R Z5490 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6730 u70 70),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z2991 u50 50),(R (R Z7245 u82 82) u94 94),(R Z2991 u50 50),(R Z2991 u50 50)⟩,(R Z4819 u106 106)⟩⟩,⟨⟨⟨Z152,(R Z4976 u76 76),Z152,Z152⟩,⟨Z1292,(R Z5729 u96 96),Z1292,Z1292⟩,⟨Z2159,(R Z6889 u70 70),Z2159,Z2159⟩,⟨Z3317,Z7632,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z440 65),Z5112,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R (R Z5850 u106 106) u124 124),Z1413,Z1413⟩,⟨Z2351,(R Z7006 u70 70),Z2351,Z2351⟩,⟨Z3620,Z7745,Z3620,Z3620⟩⟩,⟨⟨Z683,(R (R (R Z5261 u84 84) u96 96) u106 106),Z683,Z683⟩,⟨(R (R Z1814 u97 97) u115 115),Z6411,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨Z2666,Z7144,Z2666,Z2666⟩,Z3878⟩,⟨⟨Z941,(R Z5534 u96 96),Z941,Z941⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z6755 u82 82),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨Z3095,(R Z7278 u82 82),Z3095,Z3095⟩,(R Z4856 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4887 u106 106) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1046 u22 22),Z5574,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 Z2038 40),Z6819,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3201,Z7341,Z3201,Z3201⟩⟩,⟨⟨(R u1 Z199 1),(R Z5017 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1324,(R Z5761 u106 106),Z1324,Z1324⟩,⟨Z2245,(R (R Z6913 u70 70) u82 82),Z2245,Z2245⟩,⟨Z3420,Z7663,Z3420,Z3420⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5150 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1501,Z6011,Z1501,Z1501⟩,⟨Z2390,(R Z7036 u70 70),Z2390,Z2390⟩,⟨Z3722,Z7794,Z3722,Z3722⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5293 u84 84) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1835 40),Z6591,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u63 Z2815 63),(R Z7182 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4914 u76 76) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1159 88),(R Z5653 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2104,Z6842,Z2104,Z2104⟩,⟨(R u63 Z3241 63),Z7387,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z300,(R (R Z5045 u76 76) u124 124),Z300,Z300⟩,⟨Z1376,Z5782,Z1376,Z1376⟩,⟨Z2261,(R Z6961 u70 70),Z2261,Z2261⟩,⟨Z3496,(R Z7692 u94 94),Z3496,Z3496⟩⟩,⟨⟨Z579,(R Z5192 u124 124),Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6067 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u40 Z2465 40),Z7066,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3774,Z7841,Z3774,Z3774⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5310 u84 84) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1867 u104 104),(R (R Z6714 u70 70) u82 82),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2927 49),(R Z7226 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z4774 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4935 u76 76) u84 84) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1262,Z5704,Z1262,Z1262⟩,⟨Z2145,Z6873,Z2145,Z2145⟩,⟨(R u63 Z3266 63),Z7575,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z5070 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1401,Z5836,Z1401,Z1401⟩,⟨Z2328,(R (R Z6988 u70 70) u94 94),Z2328,Z2328⟩,⟨Z3575,(R Z7726 u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z647 79),(R Z5237 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u114 Z1754 114),Z6131,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u114 (R u113 Z2572 113) 114),(R Z7124 u94 94),(R u114 (R u113 Z2572 113) 114),(R u114 (R u113 Z2572 113) 114)⟩,Z3858⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5508 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z6738,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u63 Z3023 63),(R Z7249 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4823⟩⟩,⟨⟨⟨Z161,(R (R Z4989 u76 76) u124 124),Z161,Z161⟩,⟨Z1296,(R (R Z5733 u96 96) u106 106),Z1296,Z1296⟩,⟨Z2214,(R Z6893 u70 70),Z2214,Z2214⟩,⟨Z3324,(R Z7637 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z449 65),Z5128,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5858 u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u38 Z2356 38),(R Z7012 u70 70),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3639,Z7756,Z3639,Z3639⟩⟩,⟨⟨Z691,(R (R (R Z5266 u84 84) u96 96) u124 124),Z691,Z691⟩,⟨(R u40 Z1819 40),(R Z6495 u94 94),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2671 u50 50),Z7159,(R Z2671 u50 50),(R Z2671 u50 50)⟩,Z3882⟩,⟨⟨(R (R (R Z966 u81 81) u84 84) u115 115),(R (R Z5540 u96 96) u124 124),(R (R (R Z966 u81 81) u84 84) u115 115),(R (R (R Z966 u81 81) u84 84) u115 115)⟩,⟨(R u38 Z1944 38),(R Z6762 u82 82),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z3128 63),(R Z7284 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4861 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4893,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1057 86),(R Z5579 u124 124),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 (R u38 Z2042 38) 40),Z6826,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨Z3215,(R Z7350 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z5029 u76 76) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5766 u124 124),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2249,(R Z6920 u70 70),Z2249,Z2249⟩,⟨Z3439,Z7679,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z513 15),(R Z5172 u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1507,(R Z6031 u70 70),Z1507,Z1507⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z7042 u82 82) u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3735,Z7808,Z3735,Z3735⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z5297 u84 84) u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1846,Z6623,Z1846,Z1846⟩,⟨(R u127 Z2852 127),(R Z7186 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4920 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1168,(R (R Z5661 u96 96) u124 124),Z1168,Z1168⟩,⟨(R (R (R Z2130 u97 97) u106 106) u121 121),Z6846,(R (R (R Z2130 u97 97) u106 106) u121 121),(R (R (R Z2130 u97 97) u106 106) u121 121)⟩,⟨(R u127 Z3250 127),Z7392,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z5053 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1383,(R Z5786 u124 124),Z1383,Z1383⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6972 u70 70),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3506,(R Z7696 u94 94),Z3506,Z3506⟩⟩,⟨⟨Z586,(R (R Z5220 u84 84) u124 124),Z586,Z586⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6079 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2501 u104 104),(R Z7096 u94 94),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3800,Z7845,Z3800,Z3800⟩⟩,⟨⟨(R u15 Z761 15),(R Z5447 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1873 38),(R Z6721 u70 70),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2966,(R Z7233 u82 82),Z2966,Z2966⟩,(R Z4780 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4964 u76 76) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1283 u81 81) u121 121),(R Z5709 u96 96),(R (R Z1283 u81 81) u121 121),(R (R Z1283 u81 81) u121 121)⟩,⟨Z2149,Z6877,Z2149,Z2149⟩,⟨(R u63 Z3270 63),(R Z7587 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z406,Z5102,Z406,Z406⟩,⟨Z1405,(R (R Z5841 u106 106) u124 124),Z1405,Z1405⟩,⟨Z2339,(R Z6993 u70 70),Z2339,Z2339⟩,⟨Z3602,(R Z7730 u94 94),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z658 79),(R Z5248 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1787,(R Z6195 u82 82),Z1787,Z1787⟩,⟨(R u49 Z2597 49),Z7129,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3863⟩,⟨⟨(R (R Z887 u22 22) u50 50),Z5520,(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R u38 Z1932 38),Z6745,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R (R Z3068 u115 115) u121 121) u124 124),(R Z7254 u82 82),(R (R (R Z3068 u115 115) u121 121) u124 124),(R (R (R Z3068 u115 115) u121 121) u124 124)⟩,Z4845⟩⟩,⟨⟨⟨Z166,(R (R Z5000 u76 76) u124 124),Z166,Z166⟩,⟨Z1300,(R (R Z5737 u96 96) u106 106),Z1300,Z1300⟩,⟨Z2223,(R Z6898 u70 70),Z2223,Z2223⟩,⟨Z3352,(R Z7641 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z470,Z5135,Z470,Z470⟩,⟨Z1452,(R Z5866 u124 124),Z1452,Z1452⟩,⟨Z2360,(R Z7022 u70 70),Z2360,Z2360⟩,⟨Z3649,Z7760,Z3649,Z3649⟩⟩,⟨⟨Z696,(R Z5271 u84 84),Z696,Z696⟩,⟨(R u40 Z1823 40),Z6538,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2706 49),Z7163,(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R Z4561 u106 106)⟩,⟨⟨Z974,Z5548,Z974,Z974⟩,⟨Z2016,Z6769,Z2016,Z2016⟩,⟨(R u127 Z3166 127),(R Z7289 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4866 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4901 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R Z5584 u124 124),Z1129,Z1129⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z6830 u94 94),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R Z3225 u94 94),Z7356,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u65 Z233 65),(R Z5035 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1355,(R Z5771 u106 106),Z1355,Z1355⟩,⟨Z2253,(R Z6927 u70 70),Z2253,Z2253⟩,⟨Z3460,Z7683,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5176 u106 106) u124 124),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1516,(R Z6038 u70 70),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7049 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3759,Z7816,Z3759,Z3759⟩⟩,⟨⟨(R u79 Z744 79),(R Z5302 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1853,Z6682,Z1853,Z1853⟩,⟨(R u40 Z2871 40),(R Z7196 u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z4758⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4925 u76 76) u84 84),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5668,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2137,Z6853,Z2137,Z2137⟩,⟨(R u127 Z3254 127),Z7422,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z5059 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1392,(R Z5820 u106 106),Z1392,Z1392⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6977 u70 70),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3536,(R Z7709 u94 94),Z3536,Z3536⟩⟩,⟨⟨Z591,(R (R Z5228 u84 84) u106 106),Z591,Z591⟩,⟨Z1629,(R Z6087 u70 70),Z1629,Z1629⟩,⟨(R Z2505 u104 104),Z7108,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3829,Z7850,Z3829,Z3829⟩⟩,⟨⟨(R u15 Z765 15),Z5470,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),(R Z6726 u70 70),(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,⟨Z2984,(R Z7237 u82 82),Z2984,Z2984⟩,(R Z4806 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4969 u76 76),Z141,Z141⟩,⟨Z1288,(R (R Z5715 u96 96) u124 124),Z1288,Z1288⟩,⟨Z2153,Z6882,Z2153,Z2153⟩,⟨(R u127 Z3292 127),Z7619,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u1 Z424 1),Z5107,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1409,(R Z5846 u106 106),Z1409,Z1409⟩,⟨Z2347,(R Z6998 u70 70),Z2347,Z2347⟩,⟨Z3616,Z7738,Z3616,Z3616⟩⟩,⟨⟨Z671,(R (R Z5256 u84 84) u124 124),Z671,Z671⟩,⟨Z1796,Z6286,Z1796,Z1796⟩,⟨Z2652,Z7134,Z2652,Z2652⟩,Z3873⟩,⟨⟨Z922,Z5529,Z922,Z922⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z6751 u82 82),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z3087,(R Z7263 u82 82),Z3087,Z3087⟩,(R (R Z4852 u96 96) u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z5005 u76 76) u96 96) u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1304,(R Z5742 u96 96),Z1304,Z1304⟩,⟨Z2236,(R (R Z6902 u70 70) u82 82),Z2236,Z2236⟩,⟨Z3378,Z7646,Z3378,Z3378⟩⟩,⟨⟨Z478,(R Z5140 u96 96),Z478,Z478⟩,⟨Z1490,(R Z5879 u70 70),Z1490,Z1490⟩,⟨Z2364,(R Z7027 u70 70),Z2364,Z2364⟩,⟨Z3703,Z7764,Z3703,Z3703⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5276 u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1827,Z6550,Z1827,Z1827⟩,⟨(R u49 Z2719 49),Z7167,(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R Z4737 u76 76)⟩,⟨⟨Z984,Z5562,Z984,Z984⟩,⟨(R Z2028 u104 104),Z6777,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3192,Z7297,Z3192,Z3192⟩,Z4879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4884 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R Z5569 u106 106),Z1023,Z1023⟩,⟨(R u40 (R u38 Z2034 38) 40),Z6815,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z3198,Z7334,Z3198,Z3198⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5011 u76 76) u96 96),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1311,(R (R Z5750 u96 96) u124 124),Z1311,Z1311⟩,⟨Z2242,(R (R Z6909 u70 70) u82 82),Z2242,Z2242⟩,⟨Z3413,Z7651,Z3413,Z3413⟩⟩,⟨⟨Z502,(R (R Z5146 u96 96) u124 124),Z502,Z502⟩,⟨(R Z1496 u94 94),Z5991,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2377,(R Z7032 u70 70),Z2377,Z2377⟩,⟨Z3716,Z7784,Z3716,Z3716⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z5290 u84 84) u124 124),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1832,Z6563,Z1832,Z1832⟩,⟨(R u86 Z2794 86),(R Z7176 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,(R (R Z4744 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4909 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1154 u24 24),(R Z5635 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2055 40),(R Z6838 u94 94),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u63 Z3233 63),Z7365,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z5041 u76 76) u106 106),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1370,(R Z5777 u124 124),Z1370,Z1370⟩,⟨Z2258,(R Z6936 u70 70),Z2258,Z2258⟩,⟨Z3491,(R Z7688 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z557 79),Z5189,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1526 u22 22),(R (R Z6059 u70 70) u94 94),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7062,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3765,Z7837,Z3765,Z3765⟩⟩,⟨⟨(R u79 Z750 79),(R Z5307 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1864,Z6707,Z1864,Z1864⟩,⟨(R Z2906 u104 104),(R Z7223 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩,(R Z4770 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4931 u76 76) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1257,(R (R Z5691 u106 106) u124 124),Z1257,Z1257⟩,⟨Z2142,Z6861,Z2142,Z2142⟩,⟨(R u127 Z3263 127),Z7487,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z349,(R Z5067 u84 84),Z349,Z349⟩,⟨Z1398,(R Z5833 u124 124),Z1398,Z1398⟩,⟨Z2319,(R (R Z6982 u70 70) u94 94),Z2319,Z2319⟩,⟨Z3561,(R Z7723 u94 94),Z3561,Z3561⟩⟩,⟨⟨Z643,(R Z5234 u84 84),Z643,Z643⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6098 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u114 (R u113 Z2568 113) 114),Z7117,(R u114 (R u113 Z2568 113) 114),(R u114 (R u113 Z2568 113) 114)⟩,Z3848⟩,⟨⟨(R u79 Z793 79),(R Z5491 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z6731 u82 82),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u114 Z3009 114),(R (R Z7246 u82 82) u94 94),(R u114 Z3009 114),(R u114 Z3009 114)⟩,Z4820⟩⟩,⟨⟨⟨Z158,(R (R Z4977 u76 76) u124 124),Z158,Z158⟩,⟨Z1293,(R (R Z5730 u96 96) u124 124),Z1293,Z1293⟩,⟨Z2189,(R (R Z6890 u70 70) u94 94),Z2189,Z2189⟩,⟨Z3318,(R Z7633 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z441 65),(R Z5113 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,(R Z5851 u106 106),Z1414,Z1414⟩,⟨(R u38 Z2353 38),(R Z7008 u70 70),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3632,Z7746,Z3632,Z3632⟩⟩,⟨⟨Z688,(R (R Z5262 u84 84) u96 96),Z688,Z688⟩,⟨(R (R Z1815 u97 97) u115 115),Z6454,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨Z2667,Z7149,Z2667,Z2667⟩,Z3879⟩,⟨⟨Z943,(R (R Z5535 u96 96) u106 106),Z943,Z943⟩,⟨(R u38 Z1941 38),(R Z6759 u82 82),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z3096,(R Z7279 u82 82),Z3096,Z3096⟩,(R (R Z4857 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4888 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1048 u22 22),(R Z5575 u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 Z2039 40),Z6820,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3203,Z7342,Z3203,Z3203⟩⟩,⟨⟨(R u1 Z200 1),(R Z5018 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1330,Z5763,Z1330,Z1330⟩,⟨Z2246,(R (R Z6914 u70 70) u82 82),Z2246,Z2246⟩,⟨Z3432,Z7665,Z3432,Z3432⟩⟩,⟨⟨(R Z510 u106 106),Z5153,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1503,Z6019,Z1503,Z1503⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7037 u82 82),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3724,Z7795,Z3724,Z3724⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5294 u84 84) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1836 40),Z6595,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u63 Z2826 63),(R Z7183 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4917 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1161 88),(R (R Z5656 u96 96) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2107,Z6843,Z2107,Z2107⟩,⟨(R u63 Z3247 63),Z7389,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z5046 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1377,Z5783,Z1377,Z1377⟩,⟨Z2262,(R Z6968 u70 70),Z2262,Z2262⟩,⟨Z3498,(R Z7693 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z580,(R Z5210 u84 84),Z580,Z580⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6070 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2477,Z7067,Z2477,Z2477⟩,⟨Z3793,Z7842,Z3793,Z3793⟩⟩,⟨⟨(R u79 Z757 79),(R Z5311 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1869 u104 104),(R Z6715 u70 70),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2930 49),(R (R Z7227 u82 82) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4776 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4936 u76 76) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1264,(R Z5705 u124 124),Z1264,Z1264⟩,⟨Z2146,Z6874,Z2146,Z2146⟩,⟨(R u63 Z3267 63),Z7577,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z5071 u84 84) u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1402,(R Z5837 u124 124),Z1402,Z1402⟩,⟨Z2329,(R (R Z6989 u70 70) u94 94),Z2329,Z2329⟩,⟨Z3589,(R Z7727 u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z648 79),(R Z5244 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1760 u97 97) u102 102) u106 106),Z6163,(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R (R Z1760 u97 97) u102 102) u106 106)⟩,⟨(R u114 (R u113 Z2573 113) 114),(R Z7125 u94 94),(R u114 (R u113 Z2573 113) 114),(R u114 (R u113 Z2573 113) 114)⟩,Z3859⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5509,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1929 38),Z6742,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z3024 63),(R Z7251 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4824 u124 124)⟩⟩,⟨⟨⟨Z162,(R (R Z4991 u76 76) u96 96),Z162,Z162⟩,⟨Z1297,(R (R Z5734 u96 96) u106 106),Z1297,Z1297⟩,⟨Z2217,(R Z6895 u70 70),Z2217,Z2217⟩,⟨Z3325,(R Z7638 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z450 65),(R Z5131 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R Z5860 u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u38 Z2357 38),(R Z7013 u70 70),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3641,Z7757,Z3641,Z3641⟩⟩,⟨⟨Z693,(R (R Z5267 u84 84) u96 96),Z693,Z693⟩,⟨Z1820,(R Z6527 u94 94),Z1820,Z1820⟩,⟨(R Z2673 u50 50),Z7160,(R Z2673 u50 50),(R Z2673 u50 50)⟩,Z3883⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u115 115),(R Z5541 u96 96),(R (R (R Z967 u81 81) u84 84) u115 115),(R (R (R Z967 u81 81) u84 84) u115 115)⟩,⟨Z1977,(R Z6763 u82 82),Z1977,Z1977⟩,⟨(R u63 Z3140 63),(R Z7285 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4898,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1075 u81 81) u117 117),Z5581,(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,⟨(R u40 (R u38 Z2043 38) 40),Z6827,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨Z3217,(R Z7351 u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u1 Z211 1),(R Z5032 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5767,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2250,(R (R Z6921 u70 70) u94 94),Z2250,Z2250⟩,⟨Z3446,Z7680,Z3446,Z3446⟩⟩,⟨⟨(R u15 Z517 15),(R Z5173 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1510,(R Z6032 u70 70),Z1510,Z1510⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z7043 u82 82),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3738,Z7810,Z3738,Z3738⟩⟩,⟨⟨(R u15 Z741 15),(R Z5299 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1847,Z6663,Z1847,Z1847⟩,⟨(R (R Z2855 u115 115) u117 117),(R Z7187 u82 82),(R (R Z2855 u115 115) u117 117),(R (R Z2855 u115 115) u117 117)⟩,Z4754⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4922 u76 76) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1174,(R Z5662 u96 96),Z1174,Z1174⟩,⟨(R (R Z2131 u97 97) u106 106),Z6847,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3251 127),Z7395,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5054 u76 76) u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1388,Z5787,Z1388,Z1388⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6973 u70 70),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3510,(R Z7702 u94 94),Z3510,Z3510⟩⟩,⟨⟨Z588,(R Z5223 u84 84),Z588,Z588⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6082 u70 70),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2502 u104 104),Z7097,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3813,Z7846,Z3813,Z3813⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5457 u96 96) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1874 38),(R Z6722 u70 70),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2977,(R Z7234 u82 82),Z2977,Z2977⟩,(R Z4781 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4966 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1285 u81 81) u121 121),(R (R Z5710 u96 96) u106 106),(R (R Z1285 u81 81) u121 121),(R (R Z1285 u81 81) u121 121)⟩,⟨Z2150,Z6878,Z2150,Z2150⟩,⟨(R u63 Z3271 63),Z7593,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z414 1),Z5103,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1406,(R Z5842 u106 106),Z1406,Z1406⟩,⟨Z2340,(R Z6995 u70 70),Z2340,Z2340⟩,⟨Z3613,(R Z7731 u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5251 u84 84) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1788,(R Z6225 u82 82),Z1788,Z1788⟩,⟨(R u49 Z2598 49),Z7131,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3864⟩,⟨⟨(R Z888 u50 50),(R Z5521 u96 96),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u38 Z1933 38),Z6746,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z3073,(R Z7255 u82 82),Z3073,Z3073⟩,Z4848⟩⟩,⟨⟨⟨Z167,(R Z5001 u76 76),Z167,Z167⟩,⟨Z1301,(R Z5739 u96 96),Z1301,Z1301⟩,⟨Z2224,(R Z6899 u70 70),Z2224,Z2224⟩,⟨Z3357,(R Z7642 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z471,(R Z5136 u124 124),Z471,Z471⟩,⟨Z1469,(R Z5869 u124 124),Z1469,Z1469⟩,⟨Z2361,(R Z7024 u70 70),Z2361,Z2361⟩,⟨Z3651,Z7761,Z3651,Z3651⟩⟩,⟨⟨Z697,(R Z5273 u84 84),Z697,Z697⟩,⟨(R u40 Z1824 40),Z6539,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2707 49),Z7164,(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R Z4663 u106 106)⟩,⟨⟨Z978,(R Z5549 u124 124),Z978,Z978⟩,⟨(R Z2024 u104 104),Z6774,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3175 u117 117) u121 121),(R Z7290 u82 82),(R (R Z3175 u117 117) u121 121),(R (R Z3175 u117 117) u121 121)⟩,Z4867⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4902,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1141,Z5585,Z1141,Z1141⟩,⟨(R u40 Z2047 40),(R Z6834 u94 94),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R Z3226 u94 94),Z7357,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5036 u76 76) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1356,(R (R Z5772 u106 106) u124 124),Z1356,Z1356⟩,⟨Z2254,(R Z6929 u70 70),Z2254,Z2254⟩,⟨Z3463,Z7684,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z550 79),(R Z5177 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1519,(R Z6042 u70 70),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7050 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3760,Z7817,Z3760,Z3760⟩⟩,⟨⟨(R u79 Z745 79),(R Z5303 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1854,Z6683,Z1854,Z1854⟩,⟨(R Z2881 u24 24),(R Z7201 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z4760⟩⟩,⟨⟨⟨Z88,(R (R (R Z4926 u76 76) u84 84) u96 96),Z88,Z88⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5669,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2138,Z6854,Z2138,Z2138⟩,⟨(R u127 Z3257 127),Z7431,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z5061 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,(R (R Z5821 u106 106) u124 124),Z1393,Z1393⟩,⟨Z2295,(R Z6978 u70 70),Z2295,Z2295⟩,⟨Z3553,(R Z7718 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z620 15),(R Z5229 u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1630 u24 24),(R Z6090 u70 70),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2514 49),Z7112,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3830,Z7851,Z3830,Z3830⟩⟩,⟨⟨(R u15 Z766 15),Z5472,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6727 u70 70),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R Z2987 u50 50),(R (R Z7238 u82 82) u94 94),(R Z2987 u50 50),(R Z2987 u50 50)⟩,(R Z4815 u96 96)⟩⟩,⟨⟨⟨Z146,(R (R Z4972 u76 76) u106 106),Z146,Z146⟩,⟨Z1289,(R Z5716 u96 96),Z1289,Z1289⟩,⟨Z2154,Z6883,Z2154,Z2154⟩,⟨(R u127 Z3293 127),Z7623,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5108 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1410,(R Z5847 u106 106),Z1410,Z1410⟩,⟨Z2348,(R Z6999 u70 70),Z2348,Z2348⟩,⟨Z3617,Z7740,Z3617,Z3617⟩⟩,⟨⟨Z676,(R Z5257 u84 84),Z676,Z676⟩,⟨Z1798,Z6310,Z1798,Z1798⟩,⟨Z2656,Z7135,Z2656,Z2656⟩,Z3874⟩,⟨⟨Z934,(R Z5530 u124 124),Z934,Z934⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z6752 u82 82),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z3091,(R Z7267 u82 82),Z3091,Z3091⟩,(R Z4853 u96 96)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5006 u76 76) u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1305,(R (R Z5745 u96 96) u124 124),Z1305,Z1305⟩,⟨Z2237,(R (R Z6904 u70 70) u82 82),Z2237,Z2237⟩,⟨Z3395,Z7647,Z3395,Z3395⟩⟩,⟨⟨Z480,(R (R Z5141 u96 96) u106 106),Z480,Z480⟩,⟨Z1491,Z5915,Z1491,Z1491⟩,⟨(R u38 Z2365 38),(R Z7028 u70 70),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3704,Z7765,Z3704,Z3704⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z5285 u84 84) u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1828,Z6551,Z1828,Z1828⟩,⟨Z2753,Z7169,Z2753,Z2753⟩,(R Z4739 u76 76)⟩,⟨⟨Z985,Z5563,Z985,Z985⟩,⟨Z2029,Z6778,Z2029,Z2029⟩,⟨Z3194,(R Z7321 u94 94),Z3194,Z3194⟩,Z4880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4885 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1044 u22 22),(R (R Z5570 u106 106) u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u40 Z2036 40),Z6817,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3199,Z7338,Z3199,Z3199⟩⟩,⟨⟨Z194,(R (R Z5014 u76 76) u106 106),Z194,Z194⟩,⟨Z1317,(R Z5751 u96 96),Z1317,Z1317⟩,⟨Z2243,(R (R Z6911 u70 70) u82 82),Z2243,Z2243⟩,⟨Z3417,Z7655,Z3417,Z3417⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5147 u96 96),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1497 u94 94),Z5995,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2378,(R Z7034 u70 70),Z2378,Z2378⟩,⟨Z3718,Z7788,Z3718,Z3718⟩⟩,⟨⟨(R u15 Z726 15),(R Z5291 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1833,Z6566,Z1833,Z1833⟩,⟨(R u114 (R u86 Z2797 86) 114),(R (R Z7177 u82 82) u94 94),(R u114 (R u86 Z2797 86) 114),(R u114 (R u86 Z2797 86) 114)⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4910 u76 76) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1156 88),(R Z5637 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,Z6839,Z2083,Z2083⟩,⟨(R u63 Z3237 63),Z7371,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u38 Z262 38),(R Z5043 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1371,Z5778,Z1371,Z1371⟩,⟨Z2259,(R Z6943 u70 70),Z2259,Z2259⟩,⟨Z3493,(R Z7689 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R Z562 u76 76),(R Z5190 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1553,(R Z6062 u70 70),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7063,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3771,Z7838,Z3771,Z3771⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5308 u84 84) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1865 u104 104),Z6711,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2920 49),(R Z7224 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4772 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4933 u76 76) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1259,(R Z5692 u106 106),Z1259,Z1259⟩,⟨Z2143,Z6870,Z2143,Z2143⟩,⟨Z3264,(R Z7567 u94 94),Z3264,Z3264⟩⟩,⟨⟨Z353,(R Z5068 u84 84),Z353,Z353⟩,⟨Z1399,Z5834,Z1399,Z1399⟩,⟨Z2326,(R (R Z6986 u70 70) u94 94),Z2326,Z2326⟩,⟨Z3566,(R Z7724 u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z645 79),(R Z5235 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,(R Z6099 u70 70),Z1712,Z1712⟩,⟨(R u114 (R u113 Z2569 113) 114),(R Z7118 u94 94),(R u114 (R u113 Z2569 113) 114),(R u114 (R u113 Z2569 113) 114)⟩,Z3849⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5492 u106 106) u124 124),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z6732,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R (R (R Z3014 u106 106) u121 121) u124 124),(R (R Z7247 u82 82) u94 94),(R (R (R Z3014 u106 106) u121 121) u124 124),(R (R (R Z3014 u106 106) u121 121) u124 124)⟩,Z4821⟩⟩,⟨⟨⟨Z159,(R Z4978 u76 76),Z159,Z159⟩,⟨Z1294,(R Z5731 u96 96),Z1294,Z1294⟩,⟨Z2191,(R Z6891 u70 70),Z2191,Z2191⟩,⟨Z3320,(R Z7634 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z446 65),Z5114,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5852 u106 106) u124 124),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2354,(R Z7010 u70 70),Z2354,Z2354⟩,⟨Z3633,Z7754,Z3633,Z3633⟩⟩,⟨⟨Z689,(R (R Z5264 u84 84) u96 96),Z689,Z689⟩,⟨(R (R Z1817 u97 97) u115 115),Z6455,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R Z2668 u50 50),Z7150,(R Z2668 u50 50),(R Z2668 u50 50)⟩,Z3880⟩,⟨⟨Z960,(R Z5538 u96 96),Z960,Z960⟩,⟨(R u38 Z1942 38),(R Z6760 u82 82),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3097,(R Z7282 u82 82),Z3097,Z3097⟩,(R Z4858 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4891,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1051 86),Z5576,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u40 Z2040 40),Z6824,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3209,(R Z7343 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z5019 u76 76) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5764,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2247,(R (R Z6915 u70 70) u82 82),Z2247,Z2247⟩,⟨Z3434,Z7673,Z3434,Z3434⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5154,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1504,Z6023,Z1504,Z1504⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z7040 u82 82),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3730,Z7796,Z3730,Z3730⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z5295 u84 84) u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u40 Z1837 40),Z6610,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u127 Z2840 127),(R Z7184 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R (R Z4749 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4918 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1162 88),(R Z5659 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2108,Z6844,Z2108,Z2108⟩,⟨(R u127 Z3248 127),Z7390,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z5051 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1381,(R Z5784 u124 124),Z1381,Z1381⟩,⟨Z2263,(R Z6970 u70 70),Z2263,Z2263⟩,⟨Z3500,(R Z7694 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z581,(R (R Z5211 u84 84) u96 96),Z581,Z581⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6071 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2492,Z7081,Z2492,Z2492⟩,⟨Z3794,Z7843,Z3794,Z3794⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5312 u84 84) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1870 u104 104),(R Z6719 u70 70),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2932 49),(R Z7228 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4777 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4955 u76 76) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1267,Z5706,Z1267,Z1267⟩,⟨Z2147,Z6875,Z2147,Z2147⟩,⟨(R u63 Z3268 63),(R Z7578 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z5072 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1403,(R Z5839 u106 106),Z1403,Z1403⟩,⟨Z2330,(R (R Z6990 u70 70) u94 94),Z2330,Z2330⟩,⟨Z3591,(R Z7728 u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5245 u84 84) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1765,(R Z6186 u82 82),Z1765,Z1765⟩,⟨(R u114 (R u113 Z2575 113) 114),(R Z7126 u94 94),(R u114 (R u113 Z2575 113) 114),(R u114 (R u113 Z2575 113) 114)⟩,Z3860⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5510 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1930 38),Z6743,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z3025 63),(R Z7252 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4825⟩⟩,⟨⟨⟨Z164,(R (R Z4995 u76 76) u106 106),Z164,Z164⟩,⟨Z1298,(R (R Z5735 u96 96) u106 106),Z1298,Z1298⟩,⟨Z2218,(R Z6896 u70 70),Z2218,Z2218⟩,⟨Z3327,(R Z7639 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z452 65),Z5132,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R Z5862 u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨Z2358,(R Z7014 u70 70),Z2358,Z2358⟩,⟨Z3642,Z7758,Z3642,Z3642⟩⟩,⟨⟨Z694,(R Z5269 u84 84),Z694,Z694⟩,⟨Z1821,Z6534,Z1821,Z1821⟩,⟨(R u114 Z2685 114),Z7161,(R u114 Z2685 114),(R u114 Z2685 114)⟩,Z3885⟩,⟨⟨Z972,(R Z5544 u106 106),Z972,Z972⟩,⟨(R u40 Z1978 40),Z6767,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3153 127),(R Z7286 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4899 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5582 u124 124),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z6828,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z3220,(R Z7352 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u1 Z213 1),(R Z5033 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1341,(R Z5768 u106 106),Z1341,Z1341⟩,⟨Z2251,(R Z6922 u70 70),Z2251,Z2251⟩,⟨Z3451,Z7681,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z518 15),(R Z5174 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1512,(R (R Z6034 u70 70) u82 82),Z1512,Z1512⟩,⟨Z2401,(R Z7047 u82 82),Z2401,Z2401⟩,⟨Z3739,Z7813,Z3739,Z3739⟩⟩,⟨⟨(R u79 Z742 79),(R Z5300 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1848,Z6667,Z1848,Z1848⟩,⟨Z2859,(R Z7190 u82 82),Z2859,Z2859⟩,Z4756⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4923 u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1181,Z5664,Z1181,Z1181⟩,⟨(R (R (R Z2133 u97 97) u106 106) u121 121),Z6850,(R (R (R Z2133 u97 97) u106 106) u121 121),(R (R (R Z2133 u97 97) u106 106) u121 121)⟩,⟨(R u127 Z3252 127),Z7396,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z5055 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1389,(R Z5788 u124 124),Z1389,Z1389⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6974 u70 70),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3517,(R Z7707 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z589,(R (R Z5224 u84 84) u96 96),Z589,Z589⟩,⟨(R Z1627 u24 24),(R Z6083 u70 70),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2503,Z7106,Z2503,Z2503⟩,⟨Z3823,Z7847,Z3823,Z3823⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5462 u96 96) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1880 38),(R Z6723 u70 70),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2978,(R Z7235 u82 82),Z2978,Z2978⟩,(R (R Z4782 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4967 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1286 u81 81) u121 121),(R Z5713 u96 96),(R (R Z1286 u81 81) u121 121),(R (R Z1286 u81 81) u121 121)⟩,⟨Z2151,Z6880,Z2151,Z2151⟩,⟨(R u63 Z3273 63),Z7596,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5104 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1407,(R Z5843 u106 106),Z1407,Z1407⟩,⟨Z2344,(R Z6996 u70 70),Z2344,Z2344⟩,⟨Z3614,(R Z7732 u94 94),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z660 79),(R Z5254 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1789,(R Z6227 u82 82),Z1789,Z1789⟩,⟨(R u49 Z2610 49),Z7132,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3866⟩,⟨⟨(R (R Z889 u22 22) u50 50),Z5522,(R (R Z889 u22 22) u50 50),(R (R Z889 u22 22) u50 50)⟩,⟨(R u38 Z1934 38),Z6747,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3085,(R Z7256 u82 82),Z3085,Z3085⟩,(R Z4849 u96 96)⟩⟩,⟨⟨⟨Z174,(R (R Z5002 u76 76) u96 96),Z174,Z174⟩,⟨Z1302,(R Z5740 u96 96),Z1302,Z1302⟩,⟨Z2230,(R Z6900 u70 70),Z2230,Z2230⟩,⟨Z3359,Z7643,Z3359,Z3359⟩⟩,⟨⟨Z472,Z5137,Z472,Z472⟩,⟨Z1470,Z5870,Z1470,Z1470⟩,⟨(R u38 Z2362 38),(R Z7025 u70 70),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3694,Z7762,Z3694,Z3694⟩⟩,⟨⟨Z704,(R Z5274 u84 84),Z704,Z704⟩,⟨(R u40 Z1825 40),Z6546,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2713 49),Z7165,(R u49 Z2713 49),(R u49 Z2713 49)⟩,(R Z4733 u76 76)⟩,⟨⟨Z979,Z5550,Z979,Z979⟩,⟨(R Z2025 u104 104),Z6775,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3177,(R Z7291 u82 82),Z3177,Z3177⟩,(R Z4876 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4903 u124 124),Z35,Z35⟩,⟨Z1142,(R Z5586 u124 124),Z1142,Z1142⟩,⟨(R u40 Z2048 40),(R Z6835 u94 94),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R Z3227 u94 94),Z7359,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5038 u76 76) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1364,(R Z5773 u106 106),Z1364,Z1364⟩,⟨Z2255,(R Z6930 u70 70),Z2255,Z2255⟩,⟨Z3465,Z7685,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z551 79),Z5182,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1521 u22 22),(R Z6050 u70 70),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7051 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3762,Z7833,Z3762,Z3762⟩⟩,⟨⟨(R u79 Z747 79),(R Z5304 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1858,Z6695,Z1858,Z1858⟩,⟨(R u88 Z2892 88),(R Z7215 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4927 u76 76) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5671,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2139,Z6855,Z2139,Z2139⟩,⟨(R u127 Z3259 127),(R Z7434 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5062 u84 84) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,(R Z5822 u106 106),Z1394,Z1394⟩,⟨Z2300,(R Z6979 u70 70),Z2300,Z2300⟩,⟨Z3557,(R Z7719 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z621 15),(R Z5231 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1631 u24 24),(R Z6091 u70 70),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2515 49),Z7113,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3832,Z7852,Z3832,Z3832⟩⟩,⟨⟨(R u15 Z768 15),(R Z5481 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),(R Z6728 u70 70),(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,⟨(R Z2989 u50 50),(R (R Z7243 u82 82) u94 94),(R Z2989 u50 50),(R Z2989 u50 50)⟩,Z4816⟩⟩,⟨⟨⟨Z149,(R Z4973 u76 76),Z149,Z149⟩,⟨Z1290,(R (R Z5725 u96 96) u106 106),Z1290,Z1290⟩,⟨Z2155,(R (R Z6884 u70 70) u82 82),Z2155,Z2155⟩,⟨(R u127 Z3298 127),Z7629,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u65 Z434 65),Z5109,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R (R Z5848 u106 106) u124 124),Z1411,Z1411⟩,⟨Z2349,(R Z7000 u70 70),Z2349,Z2349⟩,⟨Z3618,Z7743,Z3618,Z3618⟩⟩,⟨⟨Z679,(R (R Z5258 u84 84) u96 96),Z679,Z679⟩,⟨Z1800,Z6311,Z1800,Z1800⟩,⟨Z2664,Z7136,Z2664,Z2664⟩,Z3875⟩,⟨⟨Z939,Z5531,Z939,Z939⟩,⟨(R u40 (R u38 Z1938 38) 40),(R (R Z6753 u82 82) u94 94),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨Z3092,(R Z7270 u82 82),Z3092,Z3092⟩,(R Z4854 u96 96)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5008 u76 76) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1306,(R Z5747 u96 96),Z1306,Z1306⟩,⟨Z2238,(R (R Z6905 u70 70) u82 82),Z2238,Z2238⟩,⟨Z3397,Z7648,Z3397,Z3397⟩⟩,⟨⟨Z483,(R Z5142 u96 96),Z483,Z483⟩,⟨Z1493,(R Z5954 u70 70),Z1493,Z1493⟩,⟨(R u38 Z2366 38),(R Z7029 u70 70),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3706,Z7766,Z3706,Z3706⟩⟩,⟨⟨(R Z720 u94 94),(R Z5286 u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u40 Z1829 40),Z6555,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u38 Z2767 38),Z7170,(R u38 Z2767 38),(R u38 Z2767 38)⟩,(R (R Z4740 u76 76) u96 96)⟩,⟨⟨Z986,(R Z5564 u124 124),Z986,Z986⟩,⟨(R u40 (R u38 Z2031 38) 40),Z6783,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨Z3195,Z7331,Z3195,Z3195⟩,(R Z4881 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24184 ok24184)
