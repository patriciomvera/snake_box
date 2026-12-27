import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s34363 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 936830092259754004) (lf 90117)) (node (lf 837764100167843978) (lf 1008923977362178134) (lf 1098999267974873180) (lf 837764100167843978)) (node (lf 131405666967755) (lf 1080969471201902638) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 127558314950744) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946263557) (lf 3457393) (lf 936856480001851428) (lf 1946263557)) (node (lf 64325255864357) (lf 8855301932278463594524) (lf 1044949469739286608) (lf 64325255864357)) (node (lf 117112149942421) (lf 9298023804341949300790) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880275) (lf 909820588183601160) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429905047) (lf 819747495654899752) (lf 9003074048749571244070) (lf 14429905047)) (node (lf 138001260109979) (lf 9150422822457658785832) (lf 138001260109979) (lf 138001260109979)) (node (lf 6510321749) (lf 105013292728328) (lf 6510321749) (lf 6510321749)) (node (lf 2056315) (lf 1099005860212703240) (lf 2056315) (lf 2056315))) (node (node (lf 303139) (lf 107215269134388) (lf 8117477217419641045042) (lf 303139)) (node (lf 1035945575395639430) (lf 7896044227642150830124) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 134153237332004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 9002893890470824935436) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597579) (lf 3244363) (lf 801731996492808228) (lf 1597579)) (node (lf 103915460059277) (lf 1135030264486920288) (lf 936856480538820676) (lf 103915460059277)) (node (lf 925777) (lf 1008926169741606958) (lf 925777) (lf 925777)) (node (lf 139104396091627) (lf 1044912086343319560) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14026924173) (lf 3375485) (lf 1044946171204288548) (lf 14026924173)) (node (lf 101717107957911) (lf 9298167905236374257692) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 9298086860234290741312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676543674628493180980) (lf 882806686598234120) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12550643867) (lf 1134999476013858856) (lf 1062952877561839658) (lf 12550643867)) (node (lf 139100905906333) (lf 8855392010868080934952) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103322218709) (lf 122608700391432) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846119099) (lf 801717702841630732) (lf 16846119099) (lf 16846119099))) (node (node (lf 56627600613383) (lf 963877534855512118) (lf 9003056040948131495986) (lf 56627600613383)) (node (lf 5973254153) (lf 8855364991469339918380) (lf 5973254153) (lf 5973254153)) (node (lf 15906676933) (lf 882810542271004722) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 990868890010189836) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 1044928579017981988) (lf 13221666949)) (node (lf 7583686701) (lf 774704901304713244) (lf 9003074065242245660740) (lf 7583686701)) (node (lf 133605092925651) (lf 963875879145439284) (lf 133605092925651) (lf 133605092925651)) (node (lf 7449927727) (lf 1062930883167813640) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 756694358065217564) (lf 7231925408891845099558) (lf 14161191059)) (node (lf 66524279136297) (lf 92362466770984) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769429) (lf 9150593972437638709312) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147495) (lf 107758045659144) (lf 8121147495) (lf 8121147495))) (node (node (lf 86322065875085) (lf 954857689941966892) (lf 1044928579018358826) (lf 86322065875085)) (node (lf 4362543137) (lf 864785690750468140) (lf 4362543137) (lf 4362543137)) (node (lf 1827031) (lf 134155384815624) (lf 1827031) (lf 1827031)) (node (lf 139104664527037) (lf 846770197829599244) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31338833174565) (lf 927848738507571264) (lf 936849883469054008) (lf 31338833174565)) (node (lf 981897982089117834) (lf 8855446056262632734764) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781959) (lf 1004413780731969604) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 1098959680723779604) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2885787659) (lf 3162467) (lf 882806686598234148) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 1134992876326207516) (lf 9003002008747719229510) (lf 92487031319405306755432466)) (node (lf 46734814781461) (lf 1117010363385823284) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192107217) (lf 134148203511816) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295474325) (lf 1008913529384468508) (lf 882796792335859750) (lf 14295474325)) (node (lf 1116998273120780456) (lf 1008898681950601256) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 138003407790235) (lf 8265123247394833252438) (lf 138003407790235) (lf 138003407790235)) (node (lf 2039929) (lf 1098989367538040840) (lf 2039929) (lf 2039929))) (node (node (lf 221199) (lf 105564055535662) (lf 7453367409167124955186) (lf 221199)) (node (lf 125908377182341) (lf 1008900880973856812) (lf 125908377182341) (lf 125908377182341)) (node (lf 942187) (lf 122605479329812) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 8707691942095406694412) (lf 2056383) (lf 2056383))) (node (node (lf 128105521160359) (lf 963883583041880142) (lf 1098986073835339844) (lf 128105521160359)) (node (lf 6241787917) (lf 837769590141796398) (lf 6241787917) (lf 6241787917)) (node (lf 136904835899561) (lf 1004423676470984774) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244337) (lf 7305793440084505690132) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 8117513229723985657876) (lf 77978150488493595035746308)) (node (lf 1053944578863022218) (lf 1135024766928781398) (lf 7674737355146901635140) (lf 1053944578863022218)) (node (lf 8191291231262545068174) (lf 1008919572671741998) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 1044957723861254236) (lf 15772246187) (lf 15772246187))) (node (node (lf 11610988683) (lf 3277173) (lf 1044942872669356068) (lf 11610988683)) (node (lf 11363716797751741530148) (lf 8265069172313467502620) (lf 1098993765584666706) (lf 11363716797751741530148)) (node (lf 134705007206549) (lf 9298167919530025418806) (lf 134705007206549) (lf 134705007206549)) (node (lf 16309182643) (lf 1062942977795899400) (lf 16309182643) (lf 16309182643))) (node (node (lf 12349259924) (lf 878307491728326696) (lf 7674647268860702900266) (lf 12349259924)) (node (lf 9224227824150620029082) (lf 7896071247040891846696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321693) (lf 14965571592) (lf 6510321693) (lf 6510321693)) (node (lf 8389615675) (lf 6567707499954620760076) (lf 8389615675) (lf 8389615675))) (node (node (lf 1368227) (lf 123156241842228) (lf 936846584934170674) (lf 1368227)) (node (lf 7047012421) (lf 9297996777246626889772) (lf 7047012421) (lf 7047012421)) (node (lf 7047258181) (lf 882810541465698342) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 8560181039900245147660) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3440975) (lf 909818389160312868) (lf 1089541)) (node (lf 103365704237196) (lf 6346436651858344083484) (lf 8117513256112264724548) (lf 103365704237196)) (node (lf 15101206735) (lf 1135030259721961518) (lf 15101206735) (lf 15101206735)) (node (lf 132507057823917) (lf 747678904554258440) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1704078) (lf 3473789) (lf 1062963868517138468) (lf 1704078)) (node (lf 100617327796375) (lf 774711498374479912) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951430) (lf 8855392024062220468288) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028069) (lf 1098979471933243400) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550627467) (lf 94568939159596) (lf 7674728333653995716650) (lf 12550627467)) (node (lf 9298023808194401632412) (lf 9150548923247225389096) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1135030266232520916) (lf 122609103093768) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672658419804) (lf 891789696731217932) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88859811084653856798556166) (lf 1080963977066709046) (lf 7453367412465659838520) (lf 88859811084653856798556166)) (node (lf 7047094281) (lf 8043735273822407524396) (lf 7047094281) (lf 7047094281)) (node (lf 7047274567) (lf 107764958855236) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 8707854071681992327180) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617434119) (lf 3211609) (lf 103366038798372) (lf 2617434119)) (node (lf 4362444841) (lf 7822194192156302082076) (lf 8707773038774536716358) (lf 4362444841)) (node (lf 120410953375891) (lf 1116998268757737524) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194319) (lf 97859890610184) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161240211) (lf 89620667023388) (lf 9002812839971183280166) (lf 14161240211)) (node (lf 66524816023593) (lf 927833887449923624) (lf 66524816023593) (lf 66524816023593)) (node (lf 1794139) (lf 9298276011418640646208) (lf 1794139) (lf 1794139)) (node (lf 7986798679) (lf 1098986069003108360) (lf 7986798679) (lf 7986798679))) (node (node (lf 121508719730843) (lf 981891932693938220) (lf 9003074050948594499626) (lf 121508719730843)) (node (lf 12953567416) (lf 981879282806931500) (lf 12953567416) (lf 12953567416)) (node (lf 106390194929471084095537232) (lf 1004410478438940684) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1139548161054703804) (lf 8117333081340843999244) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7046766631) (lf 963877535526600768) (lf 1044936275599753272) (lf 7046766631)) (node (lf 6241787979) (lf 9298239971626505338924) (lf 6241787979) (lf 6241787979)) (node (lf 8121032807) (lf 1004423676336767044) (lf 8121032807) (lf 8121032807)) (node (lf 3326245) (lf 7305712375291212873748) (lf 3326245) (lf 3326245)))) (node (node (node (lf 5033517067) (lf 3309923) (lf 1044936275599491108) (lf 5033517067)) (node (lf 133603213598867) (lf 963856087936040988) (lf 8117504252211544850506) (lf 133603213598867)) (node (lf 51133264076821) (lf 1080987063388209204) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507124990160) (lf 882796790993436680) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 3691175943) (lf 1116999920441557020) (lf 7453376409769309945894) (lf 3691175943)) (node (lf 11584834533905444192282) (lf 6863008542915004121128) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9224371956933029609626) (lf 9150666042126304673878) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955258445950943288) (lf 115454627168264) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269903) (lf 117658683621422) (lf 8117450195821876772914) (lf 1269903)) (node (lf 1026937276495052932) (lf 6863008545114027376684) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990885) (lf 105015708942372) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 945859285236727820) (lf 1958111) (lf 1958111))) (node (node (lf 127555698237606) (lf 963886879429279828) (lf 945866985039347786) (lf 127555698237606)) (node (lf 7315431437) (lf 1080963973643681838) (lf 7315431437) (lf 7315431437)) (node (lf 1080992019110461608) (lf 1099000917913403462) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326259) (lf 8560172037099036901396) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1044916484390453268) (lf 1335429)) (node (lf 7315234859) (lf 1080983770423492698) (lf 9002902928456405270596) (lf 7315234859)) (node (lf 1712209) (lf 981901273039798318) (lf 1712209) (lf 1712209)) (node (lf 8389501035) (lf 76968229961736) (lf 8389501035) (lf 8389501035))) (node (node (lf 774704907278172292) (lf 3375481) (lf 108857557303332) (lf 774704907278172292)) (node (lf 31339772796967) (lf 9298113862040845713436) (lf 1062970465587003480) (lf 31339772796967)) (node (lf 1098999269653364884) (lf 8043735281518988918842) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727597867093) (lf 891810587452260360) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269787) (lf 963877533915988008) (lf 828755795830571050) (lf 1269787)) (node (lf 106115557187741) (lf 9298023796645367906344) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718556701) (lf 105015306240008) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599027) (lf 7453151215494289850380) (lf 16980599027) (lf 16980599027))) (node (node (lf 24741763391493) (lf 136347495333923) (lf 945853784188928050) (lf 24741763391493)) (node (lf 5436399625) (lf 8043645201829859950636) (lf 5436399625) (lf 5436399625)) (node (lf 7315693605) (lf 990896932522786854) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 7748542315054057996300) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3162451) (lf 1062940778772611108) (lf 4630585349)) (node (lf 3154468903) (lf 6862945485923151052828) (lf 990899676335767620) (lf 3154468903)) (node (lf 1728595) (lf 1008906378532012084) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167084) (lf 103364025286664) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1812111379) (lf 3383707) (lf 129749620555812) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 7600833269868454576168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 8265105220901695832128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618513108) (lf 12617187336) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1286173) (lf 878301994438541356) (lf 7453376411968333201450) (lf 1286173)) (node (lf 532543) (lf 9150593959243499175976) (lf 532543) (lf 532543)) (node (lf 1135028616763703452) (lf 14965997576) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 14020102025498824900700) (lf 76971719819276) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 127005875298439) (lf 878307492936286266) (lf 7453376419664914595896) (lf 127005875298439)) (node (lf 12101532535098593280008) (lf 9298113870836938735660) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 6912794663) (lf 120959098388572) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 801722100888141844) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 936846584397053988) (lf 13355835527)) (node (lf 1369129474180087848) (lf 9297933718055750565916) (lf 945864779305205830) (lf 1369129474180087848)) (node (lf 8929206032956583854226) (lf 1117005965339246644) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1974385) (lf 108856349065224) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 864780749122306076) (lf 909830489962528806) (lf 46732801187861)) (node (lf 136902151184567) (lf 1116985074618056744) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357895706) (lf 8855401038958056620110) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130775) (lf 1044943972181000200) (lf 16712130775) (lf 16712130775))) (node (node (lf 121508719730829) (lf 1080958479508570156) (lf 7748461271151486107698) (lf 121508719730829)) (node (lf 614467) (lf 1135001672419229740) (lf 614467) (lf 614467)) (node (lf 106390194929471083827036192) (lf 1004423672578670604) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1056891) (lf 846774595876175884) (lf 1056891) (lf 1056891))) (node (node (lf 2751766537) (lf 1008913531800387648) (lf 891820490975920196) (lf 2751766537)) (node (lf 7315480645) (lf 105557411659822) (lf 7315480645) (lf 7315480645)) (node (lf 66528037642281) (lf 1062957277017636932) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326247) (lf 801722103438393364) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13624254603) (lf 3178861) (lf 114361826410532) (lf 13624254603)) (node (lf 1089973376418857106) (lf 1116978477548339228) (lf 990902974870650954) (lf 1089973376418857106)) (node (lf 64327672045589) (lf 1135039055815114804) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255348851) (lf 990883183660941320) (lf 8255348851) (lf 8255348851))) (node (node (lf 1237139) (lf 774711499381112872) (lf 7674755353052736733222) (lf 1237139)) (node (lf 103916399648939) (lf 8264961092519480180776) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321755) (lf 9150666047623862812768) (lf 6510321755) (lf 6510321755)) (node (lf 113643749955257345633878072) (lf 120952453791752) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1564823) (lf 123158389325870) (lf 7748524321546269409330) (lf 1564823)) (node (lf 5302181895) (lf 7896026213243641315372) (lf 5302181895) (lf 5302181895)) (node (lf 1990887) (lf 122608700391460) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 7305793435686459179020) (lf 8658067577) (lf 8658067577))) (node (node (lf 32438747504683) (lf 1008922875703066708) (lf 945870283574231120) (lf 32438747504683)) (node (lf 12249124504285802479628) (lf 1080966172666970158) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1925227) (lf 1062972121162809418) (lf 1925227) (lf 1925227)) (node (lf 3506485) (lf 891794095985967124) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335431) (lf 3375433) (lf 8707908119275567382548) (lf 1335431)) (node (lf 3020201997) (lf 1080987068958376032) (lf 8117477227315245695044) (lf 3020201997)) (node (lf 6510223439) (lf 1008923970718318638) (lf 6510223439) (lf 6510223439)) (node (lf 7584194605) (lf 891789696731021320) (lf 7584194605) (lf 7584194605))) (node (node (lf 1171595) (lf 3506553) (lf 1098987168514752548) (lf 1171595)) (node (lf 93696104730989123407855654) (lf 8265123215508996046876) (lf 1099008059235991640) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 8043708263219759530048) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 990889780730806280) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6107144219) (lf 1080956280485314600) (lf 936852087995236394) (lf 6107144219)) (node (lf 139100906021021) (lf 9150512894450206359592) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890977949) (lf 14966816776) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315739) (lf 8707529812508821061644) (lf 16846315739) (lf 16846315739))) (node (node (lf 88255274414891845003001860) (lf 138549404860468) (lf 1044932977064869938) (lf 88255274414891845003001860)) (node (lf 5973352517) (lf 9298023798844391161900) (lf 5973352517) (lf 5973352517)) (node (lf 15906709733) (lf 882810541734133802) (lf 15906709733) (lf 15906709733)) (node (lf 3457287) (lf 9002920912068589207564) (lf 3457287) (lf 3457287)))) (node (node (node (lf 2483200005) (lf 3293523) (lf 882798990016725028) (lf 2483200005)) (node (lf 61026049810471) (lf 8855193845887406506012) (lf 8707854102468317904964) (lf 61026049810471)) (node (lf 102158438020456222141603906) (lf 1008908577555300404) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135039063399366828) (lf 936830091722391560) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5570453523) (lf 3506559) (lf 1099005860212703268) (lf 5570453523)) (node (lf 31339772813353) (lf 8264916056523206393896) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288983) (lf 8265123235300205346880) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513980628) (lf 891820483057057800) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10478164982626875818004) (lf 864785697394393132) (lf 936842186887659562) (lf 10478164982626875818004)) (node (lf 1581247) (lf 9298275998224501112872) (lf 1581247) (lf 1581247)) (node (lf 778327) (lf 127558314950664) (lf 778327) (lf 778327)) (node (lf 139105067180253) (lf 1098955282677268492) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8486322021408760414342) (lf 1008913531397734458) (lf 909828285704781880) (lf 8486322021408760414342)) (node (lf 5302214667) (lf 9150548925446248644652) (lf 5302214667) (lf 5302214667)) (node (lf 15638257863) (lf 891820491177246788) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 909808493555646484) (lf 3440927) (lf 3440927)))) (node (node (node (lf 891803995751956615) (lf 3473761) (lf 1044932977064558628) (lf 891803995751956615)) (node (lf 1466419) (lf 864776894657445916) (lf 1062958370959065158) (lf 1466419)) (node (lf 64327403610195) (lf 1117009263874179124) (lf 64327403610195) (lf 64327403610195)) (node (lf 8657969257) (lf 5905874952) (lf 8657969257) (lf 8657969257))) (node (node (lf 83418980840616371454885892) (lf 963877533110681628) (lf 1098981674312433702) (lf 83418980840616371454885892)) (node (lf 12953526441) (lf 864783491727261736) (lf 12953526441) (lf 12953526441)) (node (lf 121510733373595) (lf 9150548947436481200212) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577781975) (lf 111056580591624) (lf 16577781975) (lf 16577781975))) (node (node (lf 270363) (lf 10939170862) (lf 103366039109682) (lf 270363)) (node (lf 1663171) (lf 927836086473228332) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 860278798225293332) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 7231952416195958210572) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3825541129) (lf 1116999922857476160) (lf 107764756709444) (lf 3825541129)) (node (lf 7315480589) (lf 123151745187886) (lf 7315480589) (lf 7315480589)) (node (lf 136905372803303) (lf 1099000917779185732) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309867) (lf 882808890990297108) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13624369291) (lf 3285391) (lf 129754989428772) (lf 13624369291)) (node (lf 29140480991253) (lf 9150422815860589019164) (lf 8707854105766852788298) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 7896071254737473241142) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577896691) (lf 801734195516096520) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 92369915904040) (lf 990883183661350950) (lf 12282159251)) (node (lf 138001394393259) (lf 7600896320263237877800) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398294557) (lf 107764958093380) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905708437736) (lf 1044956066809085960) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 999903581216882830) (lf 136352529055790) (lf 9002902918560800620594) (lf 999903581216882830)) (node (lf 118211393151111) (lf 9150404810258172526636) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925315) (lf 14965997604) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 882782498684698636) (lf 8658034801) (lf 8658034801))) (node (node (lf 90068884478223274941366282) (lf 1117009268907638868) (lf 127555966140504) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465414) (lf 954868679756480558) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 115461539430482) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 7748542319452104507412) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 8707800032884510294036) (lf 155653)) (node (lf 1053944578930204834) (lf 1080981571400237142) (lf 1062977068025610344) (lf 1053944578930204834)) (node (lf 131405666967751) (lf 1116998268757737518) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943787) (lf 129755190755416) (lf 16040943787) (lf 16040943787))) (node (node (lf 3020136461) (lf 3482023) (lf 945863679390810148) (lf 3020136461)) (node (lf 64325255864341) (lf 9150449837458353291292) (lf 1098992666073038928) (lf 64325255864341)) (node (lf 134704470319253) (lf 9150539923744552026166) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880243) (lf 936842186350477320) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416376981) (lf 878301994170105896) (lf 6789203553321033809962) (lf 12416376981)) (node (lf 138001260044443) (lf 9297996775047603634216) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057749) (lf 81370235961352) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615731) (lf 1099008059235991560) (lf 8389615731) (lf 8389615731))) (node (node (lf 319523) (lf 116559171977268) (lf 8560199075189475590194) (lf 319523)) (node (lf 8486466157489704943750) (lf 8264979109117012951084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 860285396503117862) (lf 1876069) (lf 1876069)) (node (lf 8657838145) (lf 7453376395475658784780) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335443) (lf 3391821) (lf 828753594659684388) (lf 1335443)) (node (lf 130304812884139) (lf 1117024662070427760) (lf 8560226106682844512324) (lf 130304812884139)) (node (lf 7584096337) (lf 1117012562409111598) (lf 7584096337) (lf 7584096337)) (node (lf 132507057873069) (lf 1062926485121237000) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1163404) (lf 3391869) (lf 1062960569982205988) (lf 1163404)) (node (lf 135802102669491) (lf 9150666010240467468316) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215052822) (lf 7896161332227578953792) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028083) (lf 101160975794184) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14698127515) (lf 1135014319756378152) (lf 1098981674580869162) (lf 14698127515)) (node (lf 864795044787617948) (lf 9150539916047970631720) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123709890928797) (lf 108864469516296) (lf 123709890928797) (lf 123709890928797)) (node (lf 9298289549712696230074) (lf 828739301008506892) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 56628540203047) (lf 981891933365026870) (lf 9003074055346641010738) (lf 56628540203047)) (node (lf 7046995977) (lf 9150512896649229615148) (lf 7046995977) (lf 7046995977)) (node (lf 16443547845) (lf 1004410480989077554) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 1044912086343942156) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3424599) (lf 1062942977795899428) (lf 1105927)) (node (lf 4362461225) (lf 6715389547731715719196) (lf 909835982286176326) (lf 4362461225)) (node (lf 133605361361107) (lf 981890277923356724) (lf 133605361361107) (lf 133605361361107)) (node (lf 7449731119) (lf 1098959680723648520) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 878294296783290396) (lf 7453286337776762372134) (lf 12013723795)) (node (lf 35737953542185) (lf 819747494782418984) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120901717) (lf 9298167925027583557696) (lf 8120901717) (lf 8120901717)) (node (lf 8121147479) (lf 990899676335603720) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572230805) (lf 954870334929666092) (lf 1062942977796276266) (lf 121506572230805)) (node (lf 11806492703664705568800) (lf 927836086473179180) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1827023) (lf 105012755988492) (lf 1827023) (lf 1827023)) (node (lf 139104664395965) (lf 7231889365801174908940) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 22542605918217) (lf 954868685058244672) (lf 9002947957855609290808) (lf 22542605918217)) (node (lf 1053955576127045770) (lf 9150593961442522431532) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781927) (lf 1004417079266902084) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 846770198366470164) (lf 3227941) (lf 3227941)))) (node (node (node (lf 5033271307) (lf 3195235) (lf 891813885987192868) (lf 5033271307)) (node (lf 102816619585683) (lf 819740897712701468) (lf 8707908146763358076998) (lf 102816619585683)) (node (lf 64327135158293) (lf 1135024762163740724) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192074449) (lf 801731996492808200) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295408773) (lf 1080953531236483100) (lf 8560172046994641551398) (lf 14295408773)) (node (lf 1531963) (lf 1080956277062271016) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 8855419057754612645974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440393785) (lf 114355115524104) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 188431) (lf 107215269134382) (lf 7674728338052042227762) (lf 188431)) (node (lf 125358554259650) (lf 1080958476085526572) (lf 125358554259650) (lf 125358554259650)) (node (lf 106994141370981130044981282) (lf 1044957719029415956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 9002839847275296391180) (lf 2023663) (lf 2023663))) (node (node (lf 12349415590) (lf 1008919579315667022) (lf 909835988997062726) (lf 12349415590)) (node (lf 7315529741) (lf 864791188308672558) (lf 7315529741) (lf 7315529741)) (node (lf 136905372803241) (lf 1044943978019749958) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162419) (lf 7748515297854340235284) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 8560235087493820203028) (lf 1106053)) (node (lf 1417261) (lf 1008926174237950042) (lf 891820484265033796) (lf 1417261)) (node (lf 8781650092566125297806) (lf 1080977167783411758) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224444023324234301610) (lf 1062977070374420584) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537246853) (lf 3309941) (lf 1062957271447273508) (lf 10537246853)) (node (lf 11363716797751741530132) (lf 9150512887853136592924) (lf 9003056058540317540434) (lf 11363716797751741530132)) (node (lf 134704470204565) (lf 8043645209526441345082) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 1098971775351734280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12349259924) (lf 927833893154439208) (lf 801734198066298922) (lf 12349259924)) (node (lf 9224227824150619963546) (lf 8265006128515753967656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057693) (lf 105014500835336) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255332411) (lf 846758103201513484) (lf 8255332411) (lf 8255332411))) (node (node (lf 1400995) (lf 123158389325876) (lf 8117504239017405317170) (lf 1400995)) (node (lf 4765294601) (lf 7600923344060025405484) (lf 4765294601) (lf 4765294601)) (node (lf 7047258149) (lf 945860936248999974) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 8707754992490189996044) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3457359) (lf 91265370996772) (lf 872488965)) (node (lf 129754989961386) (lf 756690502392545308) (lf 8560235113882099269700) (lf 129754989961386)) (node (lf 16174948559) (lf 1117024657037197358) (lf 16174948559) (lf 16174948559)) (node (lf 139104396091565) (lf 765693303332175880) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1704076) (lf 3506557) (lf 1098992666072973348) (lf 1704076)) (node (lf 7010591510958326464662) (lf 6715389554328785485864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999917328870719638) (lf 9150539929242110165056) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028053) (lf 107764756545544) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14698111115) (lf 94562496708652) (lf 882798991359115306) (lf 14698111115)) (node (lf 1135011022429847708) (lf 9298122875837170237480) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1008927827197329564) (lf 115461539381256) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 14020102025499227619436) (lf 909804095509135372) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 88859811120682653817520134) (lf 1116999922186387510) (lf 7748515317645549535288) (lf 88859811120682653817520134)) (node (lf 7047159817) (lf 8265096202707324796972) (lf 7047159817) (lf 7047159817)) (node (lf 7047274535) (lf 122608701374532) (lf 7047274535) (lf 7047274535)) (node (lf 3211543) (lf 8707908114877520871436) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 882803388063301668) (lf 4765048839)) (node (lf 7583670313) (lf 8264916049926136627228) (lf 9002920943954426413126) (lf 7583670313)) (node (lf 133605092909203) (lf 1135012667535654964) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040943823) (lf 101158828146696) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161436819) (lf 89620667072540) (lf 846777896155938854) (lf 14161436819)) (node (lf 94300641436780481776877608) (lf 954855485616799784) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 51133398278219) (lf 9150539936938691559502) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986667575) (lf 909835981346619400) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914386137229) (lf 1008900880973791267) (lf 846777896961245234) (lf 103914386137229)) (node (lf 1597507) (lf 1008900880973807660) (lf 1597507) (lf 1597507)) (node (lf 106389051217826615441096736) (lf 1004413776973873164) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1139548161054572732) (lf 8560054939110678544396) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 31338833174537) (lf 981890282822516800) (lf 1062950674377670712) (lf 31338833174537)) (node (lf 7315529803) (lf 9298276000423524368428) (lf 7315529803) (lf 7315529803)) (node (lf 66527500754985) (lf 1044942878508122180) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162407) (lf 7453286327881157722132) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597722763) (lf 3342691) (lf 1062950674377408548) (lf 9597722763)) (node (lf 837769598262853778) (lf 981870486713958428) (lf 8707800062571324244042) (lf 837769598262853778)) (node (lf 64327403610181) (lf 1117015860944044084) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507124957392) (lf 891803990382395400) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5838659591) (lf 1135014318951071772) (lf 891803991590617126) (lf 5838659591)) (node (lf 11585104751532957909034) (lf 7084369471799921393704) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956382669815962) (lf 9150593986731289870426) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445950812216) (lf 1044950569250865160) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1564827) (lf 117660831105070) (lf 8560172053591711318066) (lf 1564827)) (node (lf 1630279) (lf 7084369473998944649260) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 12819333156) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 1044938477039058956) (lf 1958079) (lf 1958079))) (node (node (lf 127555698237606) (lf 963886881576763476) (lf 990902981313134666) (lf 127555698237606)) (node (lf 7315628045) (lf 1116992771199516718) (lf 7315628045) (lf 7315628045)) (node (lf 1117020816129425576) (lf 1004417079669555274) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375413) (lf 8707745989688981749780) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1062930883168370708) (lf 1597573)) (node (lf 24741897609229) (lf 1117012567442522202) (lf 7674755369545411149892) (lf 24741897609229)) (node (lf 663631) (lf 1008922871206674478) (lf 663631) (lf 663631)) (node (lf 68726792478765) (lf 765688905285599240) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1171471) (lf 3408249) (lf 990900775847247908) (lf 1171471)) (node (lf 30239992635415) (lf 8265105201110486532124) (lf 1098999263142838360) (lf 30239992635415)) (node (lf 1098995421161226388) (lf 9298167921729048674362) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867061) (lf 909824986230177800) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1946378259) (lf 981877088682983464) (lf 9002839863767970807850) (lf 1946378259)) (node (lf 139101174472891) (lf 7822347321140702724136) (lf 139101174472891) (lf 139101174472891)) (node (lf 8389369885) (lf 122607492284424) (lf 8389369885) (lf 8389369885)) (node (lf 16980599019) (lf 7748299120674179547148) (lf 16980599019) (lf 16980599019))) (node (node (lf 55528357437477) (lf 136350381572148) (lf 8560235103986494619698) (lf 55528357437477)) (node (lf 7047159879) (lf 8265006130714777223212) (lf 7047159879) (lf 7047159879)) (node (lf 7852564549) (lf 1044940128051331110) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 909804096448970764) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3195219) (lf 801734195516096548) (lf 1409392645)) (node (lf 7449468971) (lf 7084306414808068325404) (lf 1044942872669519940) (lf 7449468971)) (node (lf 50033618231379) (lf 1080963973643681844) (lf 50033618231379) (lf 50033618231379)) (node (lf 1080994218402152620) (lf 882786895388639240) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3422724115) (lf 3408255) (lf 134148203937828) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 7822194198753371848744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 8855401031261475225664) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135043461982863588) (lf 127555966140424) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 51129237020685) (lf 837764099630121004) (lf 891806190613872682) (lf 51129237020685)) (node (lf 516155) (lf 9298167911833444024360) (lf 516155) (lf 516155)) (node (lf 1135030266232471708) (lf 120959097602056) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067245805) (lf 990868890009763852) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 819747502366670982) (lf 954870335869190202) (lf 7674737348549831868472) (lf 819747502366670982)) (node (lf 1663051) (lf 8043744281021662281772) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118569510) (lf 127558315638888) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3490077) (lf 103364025417748) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 945853783786012708) (lf 11208417415)) (node (lf 1369155862459154472) (lf 85765397004316) (lf 8560235114981610897478) (lf 1369155862459154472)) (node (lf 8929206034056095482002) (lf 963886874261880884) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7584194665) (lf 111055640756232) (lf 7584194665) (lf 7584194665))) (node (node (lf 46732801122309) (lf 878307490923020316) (lf 990895283255345190) (lf 46732801122309)) (node (lf 12416639145) (lf 1134999473395974184) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439179) (lf 9150593980134220103758) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130743) (lf 1062958370958917640) (lf 16712130743) (lf 16712130743))) (node (node (lf 846763051944411276) (lf 1080971124496269356) (lf 8707691962986127622194) (lf 846763051944411276)) (node (lf 680003) (lf 819749693805723692) (lf 680003) (lf 680003)) (node (lf 15101313244) (lf 1044957718492545036) (lf 15101313244) (lf 15101313244)) (node (lf 1056887) (lf 7305712370893166362636) (lf 1056887) (lf 1056887))) (node (node (lf 7046766629) (lf 1080969474624847936) (lf 909834889485434948) (lf 7046766629)) (node (lf 5033730061) (lf 113254932578350) (lf 5033730061) (lf 5033730061)) (node (lf 7584161833) (lf 1062957271447494724) (lf 7584161833) (lf 7584161833)) (node (lf 3162411) (lf 8560090972305744085012) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11476787339) (lf 3244397) (lf 12617187364) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 1134992876326256668) (lf 1044946171204403274) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 1135043453861691444) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679251) (lf 1044926379994693640) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237127) (lf 878296496611885096) (lf 8560199068592405823526) (lf 1237127)) (node (lf 103916399648923) (lf 8855256902879259574312) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057755) (lf 9298240000213807661152) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775554745) (lf 127550328864776) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1826967) (lf 131952334995502) (lf 891810588660383794) (lf 1826967)) (node (lf 6912925767) (lf 8043600165833586163756) (lf 6912925767) (lf 6912925767)) (node (lf 1892547) (lf 111063492804644) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 7453367388276404027404) (lf 8658067569) (lf 8658067569))) (node (node (lf 58827831894059) (lf 1008922877850550356) (lf 990906279848018000) (lf 58827831894059)) (node (lf 12249124504285802430476) (lf 1116994970222805038) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7315742795) (lf 114362027802704) (lf 7315742795) (lf 7315742795)) (node (lf 3522869) (lf 8560181044298291658772) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 9003056024455457079316) (lf 1597575)) (node (lf 7315234853) (lf 1117015863829921888) (lf 8560199085085080240196) (lf 7315234853)) (node (lf 7583965263) (lf 1080981565829988398) (lf 7583965263) (lf 7583965263)) (node (lf 8389501029) (lf 909804095508938760) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171591) (lf 3539321) (lf 945866977925742628) (lf 1171591)) (node (lf 93696104730989123407855638) (lf 9298140883638609985564) (lf 8707908158857985982556) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 8265069192104676802624) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676557187077582389332) (lf 1044932977064558600) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3959644179) (lf 1080971124227833896) (lf 103365502238762) (lf 3959644179)) (node (lf 106115557073053) (lf 9298086847040151207976) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103053766869) (lf 107756703440904) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846315707) (lf 9002677717688710758412) (lf 16846315707) (lf 16846315707))) (node (node (lf 88255274414894044026257412) (lf 864791194952532022) (lf 1098976173398622258) (lf 88255274414894044026257412)) (node (lf 7047094341) (lf 7822347323339725979692) (lf 7047094341) (lf 7047094341)) (node (lf 16443580645) (lf 1004410480452206634) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 936825694213242892) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3342675) (lf 891806189405683748) (lf 4630814725)) (node (lf 91277957943849737030778894) (lf 9150341751067296202780) (lf 9003002007648207601732) (lf 91277957943849737030778894)) (node (lf 102158438002440724053245970) (lf 1116994970222805044) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1957999) (lf 81369766199304) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3539327) (lf 1099008059235991588) (lf 10134659219)) (node (lf 66524279136309) (lf 8855211866882985787432) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769431) (lf 9150566950839874437184) (lf 66526963769431) (lf 66526963769431)) (node (lf 1135043461982748884) (lf 909834881834975240) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10478164982626875817996) (lf 864785690951942188) (lf 8560226092389193351210) (lf 10478164982626875817996)) (node (lf 1564859) (lf 94561490026540) (lf 1564859) (lf 1564859)) (node (lf 778319) (lf 129755190755336) (lf 778319) (lf 778319)) (node (lf 139105067180221) (lf 6567788564747913576460) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1035927981061849222) (lf 1080966176089964602) (lf 8707773031077955321912) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 8265123224305089069100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257831) (lf 891820484734795844) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 936830091722522644) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2751537159) (lf 3490145) (lf 1062947375842476068) (lf 2751537159)) (node (lf 32439284441139) (lf 1008892084880785436) (lf 1098987168514900038) (lf 32439284441139)) (node (lf 48933972369429) (lf 981902372551442484) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584161873) (lf 120952453365768) (lf 7584161873) (lf 7584161873))) (node (node (lf 10537312403) (lf 981874339434151964) (lf 7305793449980110340134) (lf 10537312403)) (node (lf 136902151184553) (lf 927833887449972776) (lf 136902151184553) (lf 136902151184553)) (node (lf 138003542139035) (lf 9298140914424935563348) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577781943) (lf 990902974870536200) (lf 16577781943) (lf 16577781943))) (node (node (lf 270359) (lf 13086654510) (lf 990895284060651570) (lf 270359)) (node (lf 1728707) (lf 954857684640104492) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 122608164175892) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 7305739392490930634764) (lf 2056439) (lf 2056439))) (node (node (lf 7046897705) (lf 1135012670153392192) (lf 990899682778251332) (lf 7046897705)) (node (lf 6241787973) (lf 131948911951918) (lf 6241787973) (lf 6241787973)) (node (lf 132506789404841) (lf 1004413780866187334) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326251) (lf 945859285773598740) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13624500363) (lf 3375473) (lf 134153036005412) (lf 13624500363)) (node (lf 64324987412517) (lf 7600923335263932383260) (lf 8707908148962381332554) (lf 64324987412517)) (node (lf 121510330785989) (lf 8265006136212335362102) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846332147) (lf 103365501861896) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642899) (lf 107213658423336) (lf 1098969576328855590) (lf 14429642899)) (node (lf 138001394393243) (lf 7822257249148155150376) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369947) (lf 105012755791880) (lf 8389369947) (lf 8389369947)) (node (lf 1121531563521933496) (lf 1062970465587003400) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4362346525) (lf 138549404860462) (lf 7674755359649806499890) (lf 4362346525)) (node (lf 1035945575865442498) (lf 9297978762848117375020) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925283) (lf 120959097602084) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 8117450174931155845132) (lf 8658034785) (lf 8658034785))) (node (node (lf 90068884532266470469812234) (lf 1135023667417153620) (lf 129754989428824) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465358) (lf 963875879145439278) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 1044957723190165586) (lf 16846266603) (lf 16846266603)) (node (lf 3506487) (lf 909808494495481876) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 9002947938064399990804) (lf 286725)) (node (lf 1053936882281627786) (lf 1117010366271782998) (lf 1099008064067895404) (lf 1053936882281627786)) (node (lf 131405532717199) (lf 1135012667535654958) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250187) (lf 134153237332056) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887652997285959254020) (lf 3506545) (lf 107758045659172) (lf 9887652997285959254020)) (node (lf 64324987297813) (lf 9298023790048298139676) (lf 1044950569250914386) (lf 64324987297813)) (node (lf 134705007206597) (lf 8265105215404137693238) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846315731) (lf 93464394285064) (lf 16846315731) (lf 16846315731))) (node (node (lf 12349259924) (lf 837761900606865448) (lf 846774597889441834) (lf 12349259924)) (node (lf 7010609527555859234970) (lf 7600923341861002149928) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555767837) (lf 122605478772744) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615723) (lf 666609713080860684) (lf 8389615723) (lf 8389615723))) (node (node (lf 352291) (lf 117660831105076) (lf 9002920932959310135346) (lf 352291)) (node (lf 5436399685) (lf 8855274919476792344620) (lf 5436399685) (lf 5436399685)) (node (lf 7315726437) (lf 860288695038050342) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 7748524300655548481548) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3359055) (lf 103365233393700) (lf 1597587)) (node (lf 130303739125901) (lf 1135043456478969976) (lf 8707800059272789360708) (lf 130303739125901)) (node (lf 7584096337) (lf 1080987063388209198) (lf 7584096337) (lf 7584096337)) (node (lf 139104127639725) (lf 1098955282677071880) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13959807116) (lf 3416479) (lf 114355115524132) (lf 13959807116)) (node (lf 101717107859607) (lf 9298275991627431346204) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 8043735284817523802176) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641320661) (lf 1044936275599491080) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12550627475) (lf 94568939110444) (lf 7305793452179133595690) (lf 12550627475)) (node (lf 1135012671898730668) (lf 9298113868637915480104) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 139103322218653) (lf 122608834625544) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 103363488546828) (lf 2072701) (lf 2072701))) (node (node (lf 56628003266567) (lf 1008906383028650038) (lf 1098981675520393272) (lf 56628003266567)) (node (lf 7047159889) (lf 9298086849239174463532) (lf 7047159889) (lf 7047159889)) (node (lf 1099008067021611204) (lf 105015306551346) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3277077) (lf 1062926485121859596) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 1098971775351734308) (lf 2617319431)) (node (lf 7583686697) (lf 6862963500321660567580) (lf 8117477228414757322822) (lf 7583686697)) (node (lf 120410819158163) (lf 1008911876090232884) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194347) (lf 91262015537160) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161207443) (lf 774708756574732316) (lf 7674647266661679644710) (lf 14161207443)) (node (lf 66524816023605) (lf 837761893560336424) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120967257) (lf 9150666030031676768320) (lf 8120967257) (lf 8120967257)) (node (lf 8121147447) (lf 1044942872669356040) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914386186381) (lf 963877534184423468) (lf 1098971775352111146) (lf 103914386186381)) (node (lf 106115624304824) (lf 954857684640055340) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843297) (lf 122608164110348) (lf 1843297) (lf 1843297)) (node (lf 139104127525053) (lf 7305676342096147333132) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57727112241189) (lf 954870336271843392) (lf 945857082723811384) (lf 57727112241189)) (node (lf 1053962173196812426) (lf 9298167914032467279916) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15503777959) (lf 945863686705791044) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 846774596413046804) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2885804043) (lf 3228003) (lf 936849882931986468) (lf 2885804043)) (node (lf 133603213631667) (lf 864776894657495068) (lf 9003056051943247773766) (lf 133603213631667)) (node (lf 51133264076869) (lf 1008926169741606964) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507057856721) (lf 828753594659684360) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 954848892909928580) (lf 1080971123422527516) (lf 8707745999584586399782) (lf 954848892909928580)) (node (lf 32439015923739) (lf 1116985074618105896) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191345281055680184474) (lf 8855446079352376918102) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528306077785) (lf 1044949469739221000) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 86441664369572614215221262) (lf 113260637044782) (lf 7748515314347014651954) (lf 86441664369572614215221262)) (node (lf 116561454579844) (lf 1116987273641361452) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892581) (lf 105014500835364) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 882808890453426188) (lf 2023647) (lf 2023647))) (node (node (lf 127555698237606) (lf 1080977173353726030) (lf 108864268337222) (lf 127555698237606)) (node (lf 7315628101) (lf 927841584031383598) (lf 7315628101) (lf 7315628101)) (node (lf 1117024664621465828) (lf 1062958370958917695) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227955) (lf 882786896731209748) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 8707809040083765051412) (lf 1138821)) (node (lf 3020251173) (lf 1008926176385433690) (lf 8560181070686570725444) (lf 3020251173)) (node (lf 8781650092566125265038) (lf 1117005965339246638) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941613) (lf 1099005867393450088) (lf 1941613) (lf 1941613))) (node (node (lf 11610988677) (lf 3342709) (lf 1098986069003108388) (lf 11610988677)) (node (lf 11363716797751741415444) (lf 8265096193911231774748) (lf 9003074072938827055186) (lf 11363716797751741415444)) (node (lf 1098999269653364932) (lf 8265006138411358617658) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007157) (lf 103366038798344) (lf 2007157) (lf 2007157))) (node (node (lf 1507478) (lf 927848736896958504) (lf 8707664936990316838954) (lf 1507478)) (node (lf 9224227823600260169882) (lf 8855301938875533361192) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369941) (lf 122606686879752) (lf 8389369941) (lf 8389369941)) (node (lf 8255266875) (lf 7231790286609372577804) (lf 8255266875) (lf 8255266875))) (node (node (lf 1466531) (lf 131952334995508) (lf 8560226096787239862322) (lf 1466531)) (node (lf 5973352519) (lf 7822284272944942678060) (lf 5973352519) (lf 5973352519)) (node (lf 7852630117) (lf 105014501244966) (lf 7852630117) (lf 7852630117)) (node (lf 3252619) (lf 9002902897670079692812) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 3490127) (lf 990883183660941348) (lf 1409359877)) (node (lf 129753983303820) (lf 756690502795198492) (lf 8707809066472044118084) (lf 129753983303820)) (node (lf 16175079633) (lf 1135043453861691438) (lf 16175079633) (lf 16175079633)) (node (lf 139104127590573) (lf 801722100888010760) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 3539325) (lf 120952453791780) (lf 1204243)) (node (lf 9076653869361651925158) (lf 6862963506918730334248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 9298113881832055013440) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641205973) (lf 108864268189704) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14698373275) (lf 107213926858796) (lf 8560172049193664806954) (lf 14698373275)) (node (lf 1135012671898615964) (lf 9298140890235679752232) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 9298167940976811344028) (lf 122609640030216) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 14020102025499227619420) (lf 936825693676011532) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 100616656707719) (lf 1135014320695902262) (lf 882806687940509752) (lf 100616656707719)) (node (lf 12101532535098593296452) (lf 8855392013067104190508) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 7449927719) (lf 12819333208) (lf 7449927719) (lf 7449927719)) (node (lf 3375389) (lf 9003056020057410568204) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79187223900077411688054791) (lf 3391835) (lf 891810587452260388) (lf 79187223900077411688054791)) (node (lf 7583834157) (lf 8855211860285916020764) (lf 936857580050448454) (lf 7583834157)) (node (lf 8043744303020015894674) (lf 1008919572671742004) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040911055) (lf 12616761352) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 878301993364799516) (lf 828753596807315494) (lf 7748434236364146507923)) (node (lf 106115288719529) (lf 1008898681950552104) (lf 106115288719529) (lf 106115288719529)) (node (lf 104575551798932480008470554) (lf 8043744299713359953998) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130803) (lf 936857579513495560) (lf 16712130803) (lf 16712130803))) (node (node (lf 121506572181645) (lf 1008900885470511148) (lf 7231952437086679138354) (lf 121506572181645)) (node (lf 565315) (lf 1080958476085477420) (lf 565315) (lf 565315)) (node (lf 106390194929471084095537184) (lf 105012756414476) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1139548160517701820) (lf 8707628891700623392780) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 57727112241161) (lf 981891934036115520) (lf 1098979471933505592) (lf 57727112241161)) (node (lf 5436432397) (lf 100059182432302) (lf 5436432397) (lf 5436432397)) (node (lf 8121032805) (lf 1044957722250641476) (lf 8121032805) (lf 8121032805)) (node (lf 3211559) (lf 7674647256766074994708) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10403029131) (lf 3424615) (lf 107764756545572) (lf 10403029131)) (node (lf 1089973376620322978) (lf 1008892084880834588) (lf 8707809069770579001418) (lf 1089973376620322978)) (node (lf 48933972254741) (lf 1135030259721961524) (lf 48933972254741) (lf 48933972254741)) (node (lf 132506990739664) (lf 909818389160312840) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 5838921751) (lf 774711497837576227) (lf 8560181054193896308774) (lf 5838921751)) (node (lf 11585104751532957909018) (lf 7600878305864728363048) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810525) (lf 9298167939321234718810) (lf 1810525) (lf 1810525)) (node (lf 113643491687329514818043960) (lf 1062964968028782600) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1826971) (lf 119857706909742) (lf 9002893911361545863218) (lf 1826971)) (node (lf 5839118407) (lf 7600878308063751618604) (lf 5839118407) (lf 5839118407)) (node (lf 1876131) (lf 14966816804) (lf 1876131) (lf 1876131)) (node (lf 1827007) (lf 1062952875548573708) (lf 1827007) (lf 1827007))) (node (node (lf 15570763945) (lf 981901277938794580) (lf 1062960575351193674) (lf 15570763945)) (node (lf 12249124504285802479684) (lf 1135007169977434158) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1117024664621465768) (lf 111063492919370) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3391797) (lf 9002893894868871446548) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1098959680724205588) (lf 1138823)) (node (lf 59926403964965) (lf 1135026965952036954) (lf 7748542345840383574084) (lf 59926403964965)) (node (lf 6510223439) (lf 1080980466318344238) (lf 6510223439) (lf 6510223439)) (node (lf 7584194661) (lf 103363488350216) (lf 7584194661) (lf 7584194661))) (node (node (lf 3154239495) (lf 3424633) (lf 1044943972181000228) (lf 3154239495)) (node (lf 65424633258023) (lf 8855401011470265925660) (lf 1062977062656868440) (lf 65424633258023)) (node (lf 9003002017000365523092) (lf 7822347334334842257472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306044981) (lf 945853783786012680) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1946378251) (lf 1008898686447255592) (lf 882808892466692138) (lf 1946378251)) (node (lf 103916399599773) (lf 8265069178910537269288) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709890978005) (lf 105015708942344) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599003) (lf 666609716570521612) (lf 16980599003) (lf 16980599003))) (node (node (lf 88255274414894044227608610) (lf 136347495456820) (lf 9002956961756329164850) (lf 88255274414894044227608610)) (node (lf 5973270537) (lf 8855301941074556616748) (lf 5973270537) (lf 5973270537)) (node (lf 7852564517) (lf 1062954526560845862) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 8117477196528920117260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3227987) (lf 828755793682972708) (lf 2483134469)) (node (lf 3154436111) (lf 7822176177757792567324) (lf 1062957271447437380) (lf 3154436111)) (node (lf 63228026200147) (lf 1116992771199516724) (lf 63228026200147) (lf 63228026200147)) (node (lf 1135039063399415980) (lf 891794094777597960) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 5570207763) (lf 3441023) (lf 1044956066809085988) (lf 5570207763)) (node (lf 1515577) (lf 7895981175048344272936) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 9150548936441364922432) (lf 5973401685) (lf 5973401685)) (node (lf 1135043461982863572) (lf 129754989428744) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10477894764999764770828) (lf 878304193461829676) (lf 8560181056392919564330) (lf 10477894764999764770828)) (node (lf 516151) (lf 9150666016837537234984) (lf 516151) (lf 516151)) (node (lf 794719) (lf 122610311200776) (lf 794719) (lf 794719)) (node (lf 139105067245789) (lf 1044912086343516172) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1035927981128999074) (lf 963877535123947578) (lf 891813887195267128) (lf 1035927981128999074)) (node (lf 6107553867) (lf 8265105209906579554348) (lf 6107553867) (lf 6107553867)) (node (lf 16040927463) (lf 134155385405556) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 882786895388770324) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 97862440861732) (lf 13355901063)) (node (lf 1369155863667130408) (lf 819740897712652316) (lf 990900775847395398) (lf 1369155863667130408)) (node (lf 1744981) (lf 1008922871206674484) (lf 1744981) (lf 1744981)) (node (lf 8657969261) (lf 114354578292744) (lf 8657969261) (lf 8657969261))) (node (node (lf 10182981046450943836164) (lf 954852741669879836) (lf 1044938478783889446) (lf 10182981046450943836164)) (node (lf 136901614297257) (lf 819747494782468136) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733439131) (lf 9298276019115222040654) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577880279) (lf 1098987168514752520) (lf 16577880279) (lf 16577880279))) (node (node (lf 990878240020267148) (lf 1116987276527599660) (lf 9002839868166017318962) (lf 990878240020267148)) (node (lf 1614019) (lf 837764092583641132) (lf 1614019) (lf 1614019)) (node (lf 123709958095056) (lf 1062972117002059788) (lf 123709958095056) (lf 123709958095056)) (node (lf 1007735) (lf 7748434228663000907788) (lf 1007735) (lf 1007735))) (node (node (lf 31338833158153) (lf 1080971125838446656) (lf 936856487249707076) (lf 31338833158153)) (node (lf 7315628107) (lf 116553870114862) (lf 7315628107) (lf 7315628107)) (node (lf 8121032745) (lf 1062972120760156228) (lf 8121032745) (lf 8121032745)) (node (lf 3195179) (lf 9002812830075578630164) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13624270987) (lf 3309933) (lf 120958896275492) (lf 13624270987)) (node (lf 31339638579237) (lf 7084369465202851627036) (lf 1062960569982320714) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 7600923349557583544374) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679219) (lf 1062940778772611080) (lf 7852679219) (lf 7852679219))) (node (node (lf 1499287) (lf 92369915854888) (lf 936839987864404006) (lf 1499287)) (node (lf 138001394393267) (lf 9150404808059149271080) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555816989) (lf 9298276029010826690656) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775456441) (lf 129749620555784) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1564815) (lf 131954482479150) (lf 8117459203021131530290) (lf 1564815)) (node (lf 56630151012359) (lf 8264961094718503436332) (lf 56630151012359) (lf 56630151012359)) (node (lf 1892515) (lf 115461539381284) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 7674728317161321299980) (lf 8658067553) (lf 8658067553))) (node (node (lf 90067113590792198824411146) (lf 1080980469741125716) (lf 1062963873886077008) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1135009369000722478) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 1004423677142073424) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 8707754996888236507156) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3490121) (lf 9003074038853966594068) (lf 1204363)) (node (lf 7315234829) (lf 1117015865977405536) (lf 8707773037675025088580) (lf 7315234829)) (node (lf 62128917192783) (lf 1117010363385823278) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389500973) (lf 76971719622664) (lf 8389500973) (lf 8389500973))) (node (node (lf 1695887) (lf 3187075) (lf 111056580591652) (lf 1695887)) (node (lf 93696104730989123407757334) (lf 8855446047466539712540) (lf 9003056064037875679324) (lf 93696104730989123407757334)) (node (lf 65426915254355) (lf 8855365002464456196160) (lf 65426915254355) (lf 65426915254355)) (node (lf 112434676557187077582389300) (lf 1062947375842476040) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 6107389979) (lf 1116985077504344104) (lf 990895283523780650) (lf 6107389979)) (node (lf 139101174472877) (lf 7896161319033439420456) (lf 139101174472877) (lf 139101174472877)) (node (lf 121510733455517) (lf 107764957872136) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846250203) (lf 747674506507878412) (lf 16846250203) (lf 16846250203))) (node (node (lf 1368103) (lf 878307492667850806) (lf 8560280139982768406578) (lf 1368103)) (node (lf 5436383241) (lf 7896134299634698403884) (lf 5436383241) (lf 5436383241)) (node (lf 15638241477) (lf 105014769680426) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 8707800028486463782924) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 936842186350477348) (lf 10000375941)) (node (lf 3154485289) (lf 9297915703657241051164) (lf 8707908145663846449220) (lf 3154485289)) (node (lf 102158438020455122562727954) (lf 927847081589604404) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584211023) (lf 990873288056143880) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 107215269134371) (lf 846770199574429734) (lf 10403094675)) (node (lf 35737953558569) (lf 9150359772062875484200) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901719) (lf 9298140903429819285568) (lf 8120901719) (lf 8120901719)) (node (lf 2023543) (lf 936856480001851400) (lf 2023543) (lf 2023543))) (node (node (lf 10478164980977407000588) (lf 878307491996762156) (lf 8707800044979138199594) (lf 10478164980977407000588)) (node (lf 1564855) (lf 819749693805674540) (lf 1564855) (lf 1564855)) (node (lf 1843423) (lf 129757338238984) (lf 1843423) (lf 1843423)) (node (lf 139105067049149) (lf 8560036924712169029644) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1384489) (lf 1116999922454822970) (lf 9002920936257845018680) (lf 1384489)) (node (lf 129207314800843) (lf 8855419034664868462636) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911047) (lf 1004411581708681284) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 81369766330388) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2751537157) (lf 3514795) (lf 1098976173398310948) (lf 2751537157)) (node (lf 32439150206995) (lf 1080949679992455196) (lf 8560280150977884684358) (lf 32439150206995)) (node (lf 64327672045651) (lf 1008923970718318644) (lf 64327672045651) (lf 64327672045651)) (node (lf 111225898279995991999184976) (lf 127550328438792) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14295408787) (lf 981891931620196380) (lf 7674728331454972461094) (lf 14295408787)) (node (lf 16711688377) (lf 963862685005807656) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 9150593983432754987092) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577650871) (lf 1044946171204288520) (lf 16577650871) (lf 16577650871))) (node (node (lf 270351) (lf 100066497314862) (lf 1098981675117740082) (lf 270351)) (node (lf 1613893) (lf 963864884029063212) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 882810540257738772) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 7453313345080875483148) (lf 2056431) (lf 2056431))) (node (node (lf 7046766601) (lf 1135014321366990912) (lf 1044942878306795588) (lf 7046766601)) (node (lf 7315529797) (lf 136347495333934) (lf 7315529797) (lf 7315529797)) (node (lf 136905372803301) (lf 108864469663814) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359023) (lf 103364025843732) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1155085) (lf 3408241) (lf 891820483057057828) (lf 1155085)) (node (lf 64324987412501) (lf 7896071240443822080028) (lf 9003074068540780544074) (lf 64324987412501)) (node (lf 121510330785941) (lf 8855301946572114755638) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443662547) (lf 882798990016725000) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159239) (lf 819747494782369827) (lf 9003001991155533185062) (lf 12282159239)) (node (lf 102816351084699) (lf 8264979106917989695528) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869853) (lf 122604941836296) (lf 6241869853) (lf 6241869853)) (node (lf 136905708437688) (lf 1098999263142838280) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6509830173) (lf 102265520603188) (lf 7748542335944778924082) (lf 6509830173)) (node (lf 963883583311200390) (lf 7084387488397454164012) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990851) (lf 127556167467044) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 8560172032700990390284) (lf 8658034753) (lf 8658034753))) (node (node (lf 90068884532267569981440010) (lf 981902379597906006) (lf 134153036005464) (lf 90068884532267569981440010)) (node (lf 100949364644900102929432590) (lf 981890277923356718) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 120959097602136) (lf 15906726091) (lf 15906726091)) (node (lf 3522871) (lf 8707773011286746021908) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155659) (lf 3506491) (lf 945837291514511380) (lf 155659)) (node (lf 8633913990596238000266) (lf 1117010368419266646) (lf 7453376426261984362564) (lf 8633913990596238000266)) (node (lf 8781650092566125297862) (lf 954876376337989678) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250155) (lf 134155384815704) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537246859) (lf 3178869) (lf 990899676335603748) (lf 10537246859)) (node (lf 11363446580124630417428) (lf 7896134290838605381660) (lf 1062964968028831826) (lf 11363446580124630417428)) (node (lf 121510330671253) (lf 9150593966940080570422) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315699) (lf 1044928579017981960) (lf 16846315699) (lf 16846315699))) (node (node (lf 1228948) (lf 864783498371137576) (lf 7231925411090868355114) (lf 1228948)) (node (lf 9224227824150620029098) (lf 7822284270745919422504) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389402717) (lf 12818087944) (lf 8389402717) (lf 8389402717)) (node (lf 8389615707) (lf 6272559594774731063308) (lf 8389615707) (lf 8389615707))) (node (node (lf 417827) (lf 119857706909748) (lf 7748569357542543196210) (lf 417827)) (node (lf 5973270597) (lf 9150422824656682041388) (lf 5973270597) (lf 5973270597)) (node (lf 7852597349) (lf 105015978278950) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 891789697939456012) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 882796790993436708) (lf 7158066364012550996100)) (node (lf 130304812884109) (lf 1135043458626453624) (lf 945863679793578052) (lf 130304812884109)) (node (lf 132506252353743) (lf 1117015860944044078) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104396091621) (lf 81366276538376) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13959807116) (lf 3441021) (lf 1044949469739221028) (lf 13959807116)) (node (lf 135802102669479) (lf 774711497971826728) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 8265096213702441074752) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576213) (lf 1062950674377408520) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698111123) (lf 107213926809644) (lf 7453367404769078444074) (lf 14698111123)) (node (lf 1135012671898730652) (lf 8265105207707556298792) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103053717661) (lf 111063492804616) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727329366109) (lf 882782497342259212) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88858040197222780681601030) (lf 1008913531129298998) (lf 7305793459875714990136) (lf 88858040197222780681601030)) (node (lf 5973352457) (lf 7896161321232462676012) (lf 5973352457) (lf 5973352457)) (node (lf 1892455) (lf 122607492595762) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 1098955282677694476) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 828760191729549348) (lf 4764803079)) (node (lf 7583834159) (lf 7084324429206577840156) (lf 8560199086184591867974) (lf 7583834159)) (node (lf 133605361377491) (lf 1080969471201902644) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194343) (lf 93461307228168) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 878296495806578716) (lf 8560090982201348735014) (lf 12013756563)) (node (lf 66524279119913) (lf 864783491727212584) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900407449987498068) (lf 9298239982621621616704) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 7986896951) (lf 1062957271447273480) (lf 7986896951) (lf 7986896951))) (node (node (lf 121506572230797) (lf 981879287706239020) (lf 8707908131370195288106) (lf 121506572230797)) (node (lf 12953567420) (lf 963864884029014060) (lf 12953567420) (lf 12953567420)) (node (lf 53332555800657) (lf 882810539720867852) (lf 53332555800657) (lf 53332555800657)) (node (lf 1139548161054703836) (lf 7674611223571009454092) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2751782921) (lf 963875884313002048) (lf 990893079266000952) (lf 2751782921)) (node (lf 5436432453) (lf 9150666019036560490540) (lf 5436432453) (lf 5436432453)) (node (lf 1908841) (lf 122608700555332) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 7231925398996240449556) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2885902347) (lf 3260771) (lf 101160975794212) (lf 2885902347)) (node (lf 133602945163411) (lf 927827290380206108) (lf 9003074066341757288518) (lf 133602945163411)) (node (lf 64327672078421) (lf 1117012562409111604) (lf 64327672078421) (lf 64327672078421)) (node (lf 132507124990184) (lf 103365233393672) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1237015) (lf 1116982328255512604) (lf 9002893904764476096550) (lf 1237015)) (node (lf 67623924949035) (lf 1134999473396023336) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675162) (lf 9150593984532266614870) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528305946681) (lf 1098992666072973320) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1269911) (lf 116559171977262) (lf 882803389405626418) (lf 1269911)) (node (lf 125357547602052) (lf 1135001672419278892) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925349) (lf 105014769303588) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 891816089708183564) (lf 2023615) (lf 2023615))) (node (node (lf 15570641062) (lf 1135020368882270286) (lf 1044943977818423366) (lf 15570641062)) (node (lf 6241689613) (lf 1008906378532012078) (lf 6241689613) (lf 6241689613)) (node (lf 9150666052579048063144) (lf 1062958370959122502) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309875) (lf 8117450179329202356244) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 9002956945263654748180) (lf 1204357)) (node (lf 3020251149) (lf 1080983768276009050) (lf 8707755023276515573828) (lf 3020251149)) (node (lf 8781650092016033906830) (lf 1135020364117164078) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194667) (lf 666609712007053320) (lf 7584194667) (lf 7584194667))) (node (node (lf 11611119757) (lf 3252619) (lf 909835981346619428) (lf 11611119757)) (node (lf 1499191) (lf 9150539909450900865052) (lf 1044956066809086040) (lf 1499191)) (node (lf 990909030104334484) (lf 9150449853951027707962) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528306159669) (lf 882803388063301640) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1507476) (lf 963862690173468712) (lf 9002812842170206535722) (lf 1507476)) (node (lf 106115557187757) (lf 9150449844055423057960) (lf 106115557187757) (lf 106115557187757)) (node (lf 6241820701) (lf 105014769303560) (lf 6241820701) (lf 6241820701)) (node (lf 8255135803) (lf 7305577262904345001996) (lf 8255135803) (lf 8255135803))) (node (node (lf 29140078370853) (lf 131954482479156) (lf 9002947954557074407474) (lf 29140078370853)) (node (lf 7047094343) (lf 7896071249239915102252) (lf 7047094343) (lf 7047094343)) (node (lf 7315693637) (lf 122606687289382) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 7674755338759085572108) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3539279) (lf 1044926379994693668) (lf 2483101701)) (node (lf 129754989961356) (lf 6715371533333206204444) (lf 9002956971651933814852) (lf 129754989961356)) (node (lf 131956429430990) (lf 864791188308672564) (lf 131956429430990) (lf 131956429430990)) (node (lf 1135039063399416036) (lf 828743699054886920) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1543675923) (lf 3359103) (lf 127550328864804) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 7084324435803647606824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 8043744292016778559552) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664461525) (lf 111063291478024) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8043618171440365453450) (lf 819749701120606252) (lf 8707746001783609655338) (lf 8043618171440365453450)) (node (lf 1564735) (lf 8855446054063609479208) (lf 1564735) (lf 1564735)) (node (lf 1135030266232520860) (lf 12818513928) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14020102025499227553884) (lf 945832893064970252) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 127004935774343) (lf 864793393975787578) (lf 8707746009480191049784) (lf 127004935774343)) (node (lf 12101532535098593296392) (lf 9150539918246993887276) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7986798631) (lf 14966816856) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 9003074034455920082956) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 909824986230177828) (lf 11208351879)) (node (lf 7583834153) (lf 9150359765465805717532) (lf 8560226107782356140102) (lf 7583834153)) (node (lf 8929188018558074372242) (lf 1080977167783411764) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080995317913796814) (lf 107756703219720) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1220629) (lf 837759151358033948) (lf 882808892198256678) (lf 1220629)) (node (lf 12953526455) (lf 1080956277062221864) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 8265105228598277226574) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130791) (lf 108857557303304) (lf 16712130791) (lf 16712130791))) (node (node (lf 121508719730837) (lf 1008913530458210348) (lf 7305739413381651562546) (lf 121508719730837)) (node (lf 581699) (lf 1116987273641312300) (lf 581699) (lf 581699)) (node (lf 106390194929471084095471648) (lf 122604942458892) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1139544861982818492) (lf 9002776796880513089548) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 3825541157) (lf 1008911880586788928) (lf 9003074058645175894072) (lf 3825541157)) (node (lf 6241738821) (lf 102258474123310) (lf 6241738821) (lf 6241738821)) (node (lf 8121098345) (lf 1062957271447273535) (lf 8121098345) (lf 8121098345)) (node (lf 3227943) (lf 7748434233061047418900) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11476770955) (lf 3211625) (lf 111063291478052) (lf 11476770955)) (node (lf 1089971177395601554) (lf 1080949679992504348) (lf 9002956974950468698186) (lf 1089971177395601554)) (node (lf 64327403610133) (lf 1117024657037197364) (lf 64327403610133) (lf 64327403610133)) (node (lf 1990771) (lf 91265370996744) (lf 1990771) (lf 1990771))) (node (node (lf 10256777044238822162438) (lf 774711505823563816) (lf 8707755006783841157158) (lf 10256777044238822162438)) (node (lf 11585104751532957843482) (lf 7822239234749645635624) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332555817045) (lf 9298276025712291807322) (lf 53332555817045) (lf 53332555817045)) (node (lf 113643749955258445145505848) (lf 1098993765584617480) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237135) (lf 123156241842222) (lf 7453376416366379712562) (lf 1237135)) (node (lf 6912860231) (lf 7822239236948668891180) (lf 6912860231) (lf 6912860231)) (node (lf 1925351) (lf 107764957872164) (lf 1925351) (lf 1925351)) (node (lf 1126035162746568894) (lf 1098981672567603212) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 1400875) (lf 981901280086278228) (lf 1098989372370223178) (lf 1400875)) (node (lf 12249052440094292082700) (lf 1008908577555300398) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1117024664621449384) (lf 1044957722653294666) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3424565) (lf 7453376399873705295892) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 8707854076080038838292) (lf 1204359)) (node (lf 59926403964941) (lf 1080987066810892384) (lf 909834882774548548) (lf 59926403964941)) (node (lf 7583965263) (lf 1117009263874179118) (lf 7583965263) (lf 7583965263)) (node (lf 8389533805) (lf 882782497342062600) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301985295) (lf 3449251) (lf 1062958370958917668) (lf 5301985295)) (node (lf 93694038668630720082395158) (lf 9150548916650155622428) (lf 1099005860212703320) (lf 93694038668630720082395158)) (node (lf 1098999269653250196) (lf 7896134310629814681664) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528305913909) (lf 97862440861704) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3959660571) (lf 1008913530189774888) (lf 909830490230964266) (lf 3959660571)) (node (lf 139100906021037) (lf 8855364989270316662824) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103322218715) (lf 12819333128) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 8559955859918876213260) (lf 16980598971) (lf 16980598971))) (node (node (lf 88255274378863047984037892) (lf 136352529055796) (lf 990889780731117618) (lf 88255274378863047984037892)) (node (lf 7047012361) (lf 9150449846254446313516) (lf 7047012361) (lf 7047012361)) (node (lf 6778560549) (lf 1098983323579875366) (lf 6778560549) (lf 6778560549)) (node (lf 3408135) (lf 8707773006888699510796) (lf 3408135) (lf 3408135)))) (node (node (node (lf 4630618117) (lf 3277139) (lf 103365501861924) (lf 4630618117)) (node (lf 25841409253391) (lf 8264898035527627112476) (lf 1098986069003272260) (lf 25841409253391)) (node (lf 50033483997203) (lf 1135007169977434164) (lf 50033483997203) (lf 50033483997203)) (node (lf 1135037413930598572) (lf 909808493555515400) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5570256915) (lf 3473791) (lf 1062977062656868388) (lf 5570256915)) (node (lf 35737953558581) (lf 8043555127638289121320) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882133) (lf 9298122889031309770816) (lf 66526426882133) (lf 66526426882133)) (node (lf 1117027414004498644) (lf 134153036005384) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 85837127537679366701088780) (lf 864785690750451747) (lf 8707755008982864412714) (lf 85837127537679366701088780)) (node (lf 516143) (lf 9298239969427482083368) (lf 516143) (lf 516143)) (node (lf 778331) (lf 127556167467016) (lf 778331) (lf 778331)) (node (lf 139105067245757) (lf 1062926485121433612) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1035920284480454790) (lf 1008908582051905594) (lf 8707755016679445807160) (lf 1035920284480454790)) (node (lf 7181295691) (lf 8855401020266358947884) (lf 7181295691) (lf 7181295691)) (node (lf 16577798375) (lf 891820483057057855) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 891794094777729044) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 990889780730806308) (lf 13356032135)) (node (lf 1369155863667114024) (lf 837755296490569756) (lf 1044943972181147718) (lf 1369155863667114024)) (node (lf 48933972369477) (lf 1080980466318344244) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584194641) (lf 115454224138248) (lf 7584194641) (lf 7584194641))) (node (node (lf 10182981059645083369476) (lf 954870333855924252) (lf 1062952877293404198) (lf 10182981059645083369476)) (node (lf 16711622839) (lf 837761893560385576) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139083) (lf 8265105231896812109908) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577880247) (lf 945866977925742600) (lf 16577880247) (lf 16577880247))) (node (node (lf 990895282651873420) (lf 1116999921515298860) (lf 882808893003563058) (lf 990895282651873420)) (node (lf 1630403) (lf 864785690750517292) (lf 1630403) (lf 1630403)) (node (lf 15101313232) (lf 105013292859412) (lf 15101313232) (lf 15101313232)) (node (lf 1007727) (lf 9002812825677532119052) (lf 1007727) (lf 1007727))) (node (node (lf 57727112224777) (lf 1116998271643877440) (lf 945863686504464452) (lf 57727112224777)) (node (lf 6241738765) (lf 119852807651374) (lf 6241738765) (lf 6241738765)) (node (lf 108807751488355205487820840) (lf 1098986074036666436) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244331) (lf 828743701202665492) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11476885643) (lf 3342701) (lf 127555966140452) (lf 11476885643)) (node (lf 64325255864371) (lf 8264961085922410414108) (lf 1098989367538155594) (lf 64325255864371)) (node (lf 102762089264516544363790356) (lf 7822284278442500816950) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7718199347) (lf 1098969576328445960) (lf 7718199347) (lf 7718199347))) (node (node (lf 1761431) (lf 107213658374184) (lf 9002947947960004640806) (lf 1761431)) (node (lf 103916399583387) (lf 9297978760649094119464) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869909) (lf 9298276037806919712880) (lf 6241869909) (lf 6241869909)) (node (lf 136905641238713) (lf 134148203937800) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1826959) (lf 136350381572142) (lf 8560181060790966075442) (lf 1826959)) (node (lf 56630687883271) (lf 8855256905078282829868) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990891) (lf 12818513956) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 7748515293456293724172) (lf 8658067521) (lf 8658067521))) (node (node (lf 90068884532267570048622626) (lf 1080980471888609364) (lf 1098993770416734290) (lf 90068884532267570048622626)) (node (lf 44535523139655) (lf 927847081589604398) (lf 44535523139655) (lf 44535523139655)) (node (lf 7181262891) (lf 1044957723055947856) (lf 7181262891) (lf 7181262891)) (node (lf 3408183) (lf 9002902902068126203924) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335435) (lf 3162443) (lf 765703198936973348) (lf 1335435)) (node (lf 59926403915789) (lf 1135030262339436640) (lf 9002920942854914785348) (lf 59926403915789)) (node (lf 794705) (lf 1135024762163740718) (lf 794705) (lf 794705)) (node (lf 110016824881924623630630956) (lf 990868890009567240) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13892706439) (lf 3219847) (lf 990902974870536228) (lf 13892706439)) (node (lf 101717107957927) (lf 9150593952646429409308) (lf 9003074085033454960744) (lf 101717107957927)) (node (lf 48934106587159) (lf 9150512907644345892928) (lf 48934106587159) (lf 48934106587159)) (node (lf 112434528969722038816768052) (lf 1098976173398310920) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537361547) (lf 1116999921246863400) (lf 1044938479052324906) (lf 10537361547)) (node (lf 139101174472861) (lf 8265096200508301541416) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103053766813) (lf 107758515421192) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 765688905285795852) (lf 16846250171) (lf 16846250171))) (node (node (lf 30239724216359) (lf 963870386754863158) (lf 9003001997752602951730) (lf 30239724216359)) (node (lf 7047159877) (lf 8265069181109560524844) (lf 7047159877) (lf 7047159877)) (node (lf 16443613413) (lf 122608164421682) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 9002956940865608237068) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 93464394285092) (lf 13221601413)) (node (lf 4362461229) (lf 774704900902060060) (lf 9003056050843736145988) (lf 4362461229)) (node (lf 120410953392339) (lf 954868679756480564) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584210991) (lf 1044916484389896200) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 131954482479139) (lf 846774597621006374) (lf 12013707411)) (node (lf 66524816023607) (lf 9297933724652820332584) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288981) (lf 8855446067257749012544) (lf 6510288981) (lf 6510288981)) (node (lf 8121147507) (lf 945863679390810120) (lf 8121147507) (lf 8121147507))) (node (node (lf 10478164982626875768844) (lf 927836092177694764) (lf 9002947950159027896362) (lf 10478164982626875768844)) (node (lf 1581121) (lf 837764092583591980) (lf 1581121) (lf 1581121)) (node (lf 1827035) (lf 134153237331976) (lf 1827035) (lf 1827035)) (node (lf 139104664527069) (lf 9002758782482003574796) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2751782949) (lf 927847087293972544) (lf 7748569360841078079544) (lf 2751782949)) (node (lf 1053962173398212802) (lf 9150566939844758159404) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911015) (lf 909834889686761540) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 1044916484390027284) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188972292462395396) (lf 3539297) (lf 103366441500708) (lf 1188972292462395396)) (node (lf 92487031301390908245950482) (lf 1116978477548290076) (lf 8707854103567829532742) (lf 92487031301390908245950482)) (node (lf 64327135158341) (lf 1080981565829988404) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107241) (lf 129749620129800) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537312389) (lf 1008895937198424092) (lf 7748515307749944885286) (lf 10537312389)) (node (lf 16711622825) (lf 981877083783725096) (lf 16711622825) (lf 16711622825)) (node (lf 138003407855771) (lf 9298276022413756923988) (lf 138003407855771) (lf 138003407855771)) (node (lf 9150697582724241866934) (lf 1062960569982205960) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 221207) (lf 102265520603182) (lf 7305793456577180106802) (lf 221207)) (node (lf 696389) (lf 981879282806980652) (lf 696389) (lf 696389)) (node (lf 876647) (lf 105013293285396) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 828739303156154380) (lf 2056415) (lf 2056415))) (node (node (lf 57728185999369) (lf 954876383787122766) (lf 1062957276816310340) (lf 57728185999369)) (node (lf 5436383245) (lf 138546787024942) (lf 5436383245) (lf 5436383245)) (node (lf 132506789388457) (lf 122608834773062) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178801) (lf 1098981673104474132) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1946263563) (lf 3441009) (lf 909834881834975268) (lf 1946263563)) (node (lf 31339638464533) (lf 8265006121918684200988) (lf 990906273405534288) (lf 31339638464533)) (node (lf 134704470319301) (lf 9150449851752004452406) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662515) (lf 891806189405683720) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642887) (lf 819747502097350696) (lf 9003056034351061729318) (lf 14429642887)) (node (lf 138001260109995) (lf 8855274917277769089064) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605853) (lf 81368088477704) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905708339384) (lf 1062977062656868360) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 6510092321) (lf 105564055535668) (lf 909824987169898546) (lf 6510092321)) (node (lf 1035941177349128326) (lf 7822257251347178405932) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990819) (lf 129755190755364) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 8707745985290935238668) (lf 8657969249) (lf 8657969249))) (node (node (lf 129205167038635) (lf 1008923975214694486) (lf 1062970470955843676) (lf 129205167038635)) (node (lf 114912858300615) (lf 1008911876090232878) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906726059) (lf 127556167467096) (lf 15906726059) (lf 15906726059)) (node (lf 3277113) (lf 9002920916466635718676) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p34363 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc9cb8c348aa713fc2858c6718d614fc2a95399989209245b2539798c21b2c14e5395820e4e4e0b780a28f4f21443d380d6a72303dc083484590ba21123fcc8970ff14e3e0278178a71b04840a9538b868e0b829c4c5a106d14e1e02b85c507054e1619e86d301ea0aba9c1c5350f061532803c5210aa53f967f2845908de11ac7f14fe5a00e118c22f8fe4a00f401c2399226a70305ec08b8138a45711cc231922aa6ff04ac04c8178a6fb16642f5537b8ef61304282936926f305f49bbc85f02721ed640b87b4a6eb04743878433099d4dce38b83068aa314d42a853718b7617aa9b7c6470c8a16029b6c33d01ea0aaa9b5c857112b225c44a53698a6a05f4282854ca6cf0f441f48f98a6cb3fb491b845b245d3e9e7cf8f1b08b63e9a9b1c75b0e8d4d861ad835509254d7e315874899d713e42828ceaa6bb143c2808a9ea6b73f5c9aa8580a6b314f42a9430986760c223edc80b0fb54d5e0608450a6ab170c2df876e84bf061c12f53538e2e0c22227c35b089d1e76428879ca6a303d4158534f831216ec0da534d8ac606ac3ca886a86170cec185534b86761c5c18553498242055a9a3c7710d261cb292bcf4104223db27d4c18500c207ea7cacf9524660e5c9054f9587460e2c92b4f7b9f2a4d1c7bd83d11f514d1e7ca9347079e3dfa9a3c3d51f2b3e5c7ca83e51ee54d163ad86fea6871dcc396534181ee12b299fc3d707a648e299ec167020d4cee0c2806903f54ce60b3810ca66f02d401c828508c64b94977533590a21e9a999c59f0e821aca3d4c80b0f514cc62b385690e4548962e29224a65f034409c532d898215321a2c339068921f645188a510f94cae18f8346a6531ddc1a153278b2217d40c28061260e07e4992c7d30f7d4c8e2cc908aa6431c443b7531f8dea1dba98ec46f01ad4c6e03481f88fc722743f15319a63216542c89240a633422c2c6908ca62f07440e3902685370cd414d531582fa05fc53d531380e20f0208fc123023e0f023eec8b10fb94c4629a854f026e4be642a87af914a1eba95ec0f702191c4638987110b0106de0c481b6a4d701c41e1522583124af27c7cf8f244a4be49094f8f9f1e0f4c1e88f9c9f1f49ac1f48f8ea61f18141e183bf003e1c642c0434986720d22980c59b0dee179a97fc7150a3e1d3297dc11909a14be61ec83d11ee9473603883c4a38f204c42dc85d10b5470601e80bb004d46e607a82cf021946b6387811d05d9419e19d871f1faf19143b74f5f8a7a148c2a948738a7e0cec390876e86cf01041b347a58d561d2a3cdc689019609ba3c7c58b03311e363e0889f0f351e1e3c391c90b3a46b42cc91cb07a246e49808ea30f0e47242ce91ad0ad6159c1c5839d236a47041ff83c28f0f3a8c83381d725f61e1c8dc858325f216848e585f30436065c3e1878d10e61e3c329861e8f1f3a8c83381d725f6160c97c85a12396086c0cb87c50f1e1e943c391b925fe47342b583d91ebe00fc7eb8364a38b04c42984fd788aa1c9c8e3847b090e47147eb80b5050a035a97cd2f91d454bf638b876ea5f700bc83347878f0e3a8c2b5856707864bec1d491c0a5f70ffc1cb91b48f0f3a8c3c392f9874646b23c3cea300e23d7c015807b22224bf40c2801d002a4bfc8e685830ad615942d090672396075c2fa81970f7e1e1c43083e323820fac8e392fb238a0d4c33985630b524be48da52fb8ad615a423d92faa61b1d1431a530b83a608340cb44718e4e11c4350530988aa035a983c181006a087c0cd530585ee05e2981c88f10e54c061e883e9237201c47af52ff8b4646b42cd91c907463a8a97ec21320cd4bee2698450a5f30ffc1bf52f78afa15a41b452f58cbe1dba979c6870e4209c2978c463016a0362977c595050a066a976c6dd020212b2975c0d925d31f14973c8790f494b963e2878f0f4a035a971c03f06cd4b863248668a5bf1fd44588890a5bb1c5427352dba5b6086c10c8e22a5b7384410e8e5e8aaf14f42ab52d786b24b5a96cc10302f14b5e304807b07854b562c0864f0cf61dba05dc0bd017605e2969c35507fe0d9c2b383c2a567063495947d18c7205e2205c54308151e563ca87d0903f227440f52d181ea05e2964c35525911f4e44e87d2800b001400085f503f1449e07b817890df17d42f99126906f1e3c41b478b8f1621ba967c59d25991f3644f87cca59b0d541b352cb8b36167484652c98b46122c1b452c78f9a227c3ea47cb913a1f2a3f2c7e50faf223c3eb52c58116055231cc0fb01fe009a31ac6390ace18d207cc0fd01f2009a961c0f301e2009a1a3c339068d4b0638a812309cd4afe33485990cd54af602b81b8a5770c441a352b9900222c445046bb817e09ba35ac6bb0ad21ad2575caeb058a0adc1618af495d72bac63f82b9161d2bae15d82c715d53d3610d8219041a3d3295bd0b1043a3cc295ac21d041e4482959c0bf0cfe09ba8ddc0f5021946a695991bb07d246a2959c3d907a646ba958c35906aa4ac48f683e923a54ac61ec83d323bd4abe090811f25514ab61c483a3073e3b3a0cbc181032d4aae0c4857104ca06ea953d2ab254d3d467a88f2504f63dba955d2ab20f609d48ae52ab84ee0a0482452a9817e009c2be8270a54f417c8a5827b23494a96027805302f1042e07a810aa54700fc1b45009807a0392232c45708ca4022950c17f0685) (ReplayFast.packedGroup 6 0x31ac63987750a0e4dfc18d831116ca30ec106821b0e121cbc45588a110b620042a7815905dd4dfe9d88c6b18e6141c572877514e205f42a786c726fd4ec69d88556a78716ec0db53b1885a4ec29e0c5250aa94efe09184e8a77b18f41fd53bb8b8a0e029dcc81d11554ede3a08496a76b03840aa53b3825a1c8427453b195ca31bc1228bdca75f150421f92c0a75b14949ac53ab8d5e1d1a9d1d2f902754e7e07b80cf020d4e6e8e3854ea72f1d442a7537fa73e2d929bac11702754d9609d92f90a9d4d6e38a84e8a67f18f4996c36d07f9154e572805b17ba090c11e8c49063a2d9202dc55300b630d618d8b65273e2b9202dc05b0aa7312402e8ae480b7016c1a4405d84862f7202dca7118e6016c624855302f60ad463987770686204c42d805d26b631aa02ecae50aae093c2168c6e80b729c4639855314e24cb463582cf056a31cc3ba8c3515ca016c02e933ea6b7107c2a7533f9cb239541d28399071a39747278e510b3a16e42f5405d82fa31cc3ba84110a9e21543d7805c8d8f215443c87af10a620041878c3b022e1c24177813b0e5e07bc03e860d045901760be8e5b1cb212fc25c8c5918c203dc08380cf091211f4243813902264cfa02dc17d038e016c02e86c70a9a0e9c2a746c7866a26544c8885710aa1fe43d79397020e033c09c815f022e044c08a8297053a1e4436387e704c14d462ce8362a65b31cc5728557085a31bc125932d16ca1c249d1533f9cc2395c72786730876164c418939aa66f1c1c267532d882210b42148c6f18a21dcc2e986170c7a197443e872ea653038408353278e5e4c7643c8854a6371f6c3dc531190c6214a987c7910f6d4c2e2cc85e6a5f70594433440d8c9210322a9c4ed0aa54bbe3838882a55f200417652a981961a2413852a18016005c072500790f21cc27ebc07d015522ee0c4935a91730cf49a848b782fa4c4245acfe526c900b6016931c91671dec99644718b1a11c2458c18d255d22be0c692a8914b14f480348a38a7e4dfa44fc53726e922761ec933e8e271c4c7eb433186624ca244bc181266d223e10f9326911317dc98d48838a6e4bea42ec03925dd1e3e0c0878e90a30d64987484f8b164c2a0fbc18503ed07ee0c281fa83fb06140fe41f9830a07e21ddc3510775153e29a854e853b0cd414e41ab830606aa0d4c1830351069e0c181a685330cd414c4297866a0a5a175c33305d508ee19b823a833306040cc4195830206520fac18503e9066e0c0819a84c3061c130481786624a821a1c331068510ee1a9843a88730d4c21c44cd8a6e1332268c53709a10fee29d83fa8f57205c3d54815902e2052404c81710111ff640b87fc8fe7205c3f9416590ba059241fc85d107d1ece42e87b2905b2174416481d90ba213a405c85d1039002640580088f93202c3e447e990161fa23c8c8510f211e8642887a09073214441c479391061e4a440c883110120ae441882a8b67225c2d9483d912e20f23f7c8970fdd210e44b88429037225c40d4879914a228a426c8a51099208e45288229007229440147ed914a1fb2431c8b110c51e5e4588796909722c4425484191622102412c8b11049200645888008feb22c43fa486d90f222223ffc8790ffd208644788208fc3223c3f0479f911e1e7a077c89f01dd212644f88488f7722743dd4785913a1e12418c89d10611d6645b875890d722ec3ac486991661d62433c8b90eb1219645a875890c722bc3ac45b390da16ca2b1c8670ac5218643285628f7b218c2b147bb90c2158a3dcc86b0ac51ede434856282cb1eec0b247ab8f7a05923ccc7b902c91e5e3db816481df1eac077404d8f2e01323c9c799009900263c980088f231e4400447898f1200223c2c78500114ea6020848706d10ba619982e885db0ccc17642ef86660bba267c537099d128629c84a0894714e425143f98a760fe21fec53b07f910f61a9843c8a9b14d42a645498a6a15222a5c5350a9511962368464a7130d549c4538382fe4e0a9b9c33b26e54b7629f92dca5470d5495153418a824d029a9c33b26a54d5e1ad9356a6471674991533b8bee4cea08fc359023d4c4e1ac9312a39b0d648e653078b224c1a979c18d25e546b619991aca4d70d6493552f7807e4bda1b3c35506cd4b8e1aa92e2a583147c960440f8a86103a100c18b040108160c582048407062c10153a786b24a8a271c53f09c50d961aa836486d30d541b4436386aa0d8a1e0c35907810efe1ac83be8d77063435d44098a861022203c543080d10362a1840c855b0cf415642b1867a0ac2159c33d05650c3619d830c860f0cec183430586760c120dcc189037106d60c481b4837706240dd42078316081a135c18d04d509be0c6826e88a70d6c229444d86b611320d9c18903650e061ab83808963150425844af8a8212ba256c54109590aae19e82aa855f0cf415752bb86764aea139c18d04e509b60c6826c84e306341384209831608221c1c35707050dfe1ab837e86f70d5c1bd437d86ae0df21e1c35907850f161ac83c488a30d6c22844a98a8212a2255c541095513ae29f84ea89cf14fc27344e58a7e1392274c53f09d1155629e8554a70f0d5c9c3538585ae4e12976c54125d91e6e0c6879aa74b00fc96752c980824b229d1c30f18754e862cd86b2a73f08f45ee539d8152013c0db539b910e1a7a9cbc0e701ea)) (q (ReplayFast.packedGroup 6 0x10fc2565389a712049c13554138b3e1acaa03c04503554e263cd938904d94ff63038206a7eb05f421187b4a7e71c1c39753e196ca04e29e2c6170d8d4e2634384e6905720ac42c537f84b646b2639c0ed18e547d605f826aa3e7040425751f18a9a475698e872c98e714e419986cb04b60a6c637c7fd10d531ae3ba93c498b30d6c1ac84e498931b2c14d4c3ba6fe20a261ac7ab105d2f762a9813a96cb1ecc40346c7822e1c24363813a95cb20744034a71861e0d1a02dca7118d6016c208855694e3107c02d4997807e4e224cac33b280d264e0b480a88c3717041c0405d8c5619a202dc05b282e31249f0808f27e9016e02d834718924fd402d805d068e31244ca899713264f840468c3518de18ac5ee866d0cd2090c3ae86450c8e2b949af85df259a16043538c5906be4752221d2c30219044e2bb86b680bb016c02e8b65068e4fcc624405d932a01742ab8c6a80bb29c46398c3518de505c624877700b6265428991f304164ff44cb89930a8a153c299852f10aa115426487af27c201f409d813f26ea04440898c3b00ba1c84572830b044a07fc83891f50cda00e430d85df0bb6066c2c087bf0cde110c418843d23e130d6a0b8c34a7fb016c0bd93fca7c3265405552ff9086215a633c84d10a9318609d8c518f66204a4cac05b068e31249fa8bdd132a10b4635805b068e31243c1817f27c24bfc2a78853104a215c41e808f0856314432180972826502c1fd83fd18ce0ecc1b5836d02461474630815318b2033c25f835f08ee10c4275875b09514f865ee8995085a31ac02d834718921e0c0bf8a710a12153c42a88790f5e214c412842b18a2265c4c98643012e502c1fd83fd18ce0db429f8c6127c201f4050808d01124dd431c8c3b0676506a9f0c05b068e31249f0862b045d4f862168c6b14e214240bf878318e64f8461d941da6ea1c241ec872e932b505c4ca541b825a05e2a0cc08f0145505e02d834683df07bc0c8541581ee12ba154c2a904dd504e02d934902ae30ec088812318ce502c9f29411909a209a9a5c1212695503e3ad874ca5ff016c28384f118e6319c31592fea81b1b543b7540b876a502632183faa80f1c6c18494058d061dbaa01c6750f75500640993ff90b615429fec34718914fee38a85170e993d1e33c86b68f6b142c3ba854e8323045c38482ee80b7016c3da841108e605447a381910f693d1e2aa8c6a8f6b1ed46248f4727e94fe62ff82029e8f3d1c02d93f7811e02aa7a3c05b0f6a31247a38c7306424fd2893c541224d3d1e3da8c491e8e4fd65b293f3847e2f727a3cf47085a31ac3da8c490f0605fc283854f10be205440b82b500b6265c4c9808f01464fa404c809b27a54fc639793ed90f2203a9f5d2c302094f4e06f80db004d219e4168866a6ff210c25143f1887e4d020c9c3b307f5016e9bf93eb18d6016c0c9841118de15543a283f080b74dfc9f58c6b00b64f4c637842d0aaa1d1429085170cda19a462c8c670bbe1914324835f01560d8c93593ed18a14fbe01f8364a7a74f4c5b287b5049a31229f5c41f14e205f49e98b650f6a31243c185090106153c42a885f0f5e205409f8817019e0ad408753d3a6fe016c9e9862b27d631ac21685550cda19a49ef85210a2e177c322864906d20fc462c8c67077e31441af93ed876a484a9f5d37f27a618ac1f88a7126fe0c5c18e8c490a121e0c61d811702f6153c42a885f0f5e205409d9381102e01f406782b527d34f6c05153e78a2e4d629f2c70f076a13429efc08d01552656624899518dd4f4e637937f063a30d29d8c09707f94dfe02d93b126fd4f2e39084eaa7634ec4635841f27954f369e6866ca7974ec49e98c6f0f6a0c9c5ee93e127be4f2a9f1c08d0112009a9f0c411085631449efca7118e631ac285817d0eea153c42988250c86025c1fd83fd07660ed41b68c6718c21c8409693dd89d613a421f8532a7b705bc08253d989724f5e1b686cb01da128a9e9ca7118e64ec49e98c6aa7ab03d415753d38a161dd40be84230c2e153c42a88790e5e1c2461d830f18694ec602d93b126fd4f462b4826ea7633d1c02d899713261ed4193842d27624f3611380aa84d31c6c13453b18cd219b43ae86450c8e177c2c080ab011a02241108269004e4e6604d80a884d30494134830c9e8f3d1c637537f8e0a0cb27a3c7b5186b31244cac24717b9264630b87730a26046438383b50e5e4ee426847b580b61c1616c83488d8f1cbc2a9c7b5115911ce20880aa87e310443348649082631420c9c411082e4f2a08ac21f1e8d016e02d8ae5022a29c418f8321273104560c98553276231ac572817d0a12045462487830a9e073c42f8815102d04569d88c6b0a1205f40c9805b0aa60c741898b651876020c08b813b0f5a1ebc40088550a9e1d4410682ee80b7064c9d88c6b022a31240bf8c730eea2b94283854f10be205419881cf00b50dd60b7810683274ec420f8c6a832310449e64115986a26444ca93b118d631cc9bf8a7102fa1dd4285854f0aa61b1c5b28ae5032606443ba817d0a16153c42a887910461ebc4298825010618749e383f3027604fc1f887310eae1c14383870302c2044c08a84730d3e221c40f87bb0f0a0eec1ba83fca79f0814186537fa6fe4ec463593cd882a4f2e62893c9813a02a29e3c7750a0e18749e2d3270a9d4dfe20885532762) (ReplayFast.packedGroup 6 0xce434e4d7b844236226bac8950f6135ce05c8d72992316e46484d738cee10f26b3c59f0d7135962fe86369aaf205444d4d438c1a08aa648c3ff06f530466b78d770742341a3b6c7a901ad12563d3888a83f7372c6b28d4303f635d46b7833b067a0ce413591f504da02b400e8d570ae219bc2bb85690cfe08246c08d671ad61254193832502a2089c6be8d7b0e4e35fa24acd811aea35bc6ab84610ec20cec3b683390e4a35f41918151258235ec24a8747290235cc2658c91182207c45d44d7d88c2082c1138d7f0bea52d41a68467030621d444587b70c3e1a6c2d586510dc217946be54b588c220e421e84c907a247346b94df98f9606a26b2cdcb1aca164c6b74d659b960cec19e8d651b01372e12c8df90b2e16546e554b386760ce4192808f064d37e6a599497296e00ec0fd94b9297652d469583a11bf152eea488d3f07423812a5ac285296a0662a5ccd010742357aa55c599295552de0df8466a967525c6a394b31ab952d623180b525c952ce12c81fb1b8a52cc105889704b2372aa59cd891b32083444b8dcaa92f0cec19e91f49b730ceca444cfb833a078a01bc21f032d00ae01b80310056351a01bcd1d006e33ea233c467292e36e2a58c03b0062341aa57c14b012152b611782290bfe0822a55c6650bc952a62fb931b2675529e03f8784a92b15bc31b548386760cf41019483040136e6a4a8db908cd52962b7862ea94715dc3594d91867a0ce46c84de384f63682308c6110f75372e19d833d1bae35946d04db99b72372c6f18d36a943039419086b8a91301bc1044de3a9120e2c6f14db99b723474a4483891a4536e6a448397074636e2a4fc60900f60822a4ed48b0875526e017827b0f1d52562339489292a160c2ce85a30b420cf42b281b5037a06ec19d8567002a08242b4801704e65274a4d8dff072e3772a4ecd3f1a76348c69b8d071a1e34442fa834f0b52060410a867504f61eec3df8194a9375224a4d83950756378aa4dcd23072634daa4bc171067a525c9a754998ade0f0a9ffd3ff0ff5525e0f0810ca92b05c4a49c367020d524619d833d1ac9523e24d80b50ce610eaa46c78d032d4ba6059827925d1522e41c87c688ff1d840b5847f090a139aa44c33d290f171402b81baa90b00e413f92e8a90715bc00a81baa90317f48e6547f84560242a34c59d27514a8e1ff92d69b2f134c8e643298e8a05441944d95a5ca066a6c6c6e508de1a7a3f2c5a3090a4a8a0fdc33b067a032e065868904e5000e981861e8003000400181fb0fca09826c5c7250c5d362619d94749b0f0cec9fc4d8582960c8a6c1c1750145359633f826c9ab30b7c0864d0b85be1bfa233c4671ac91e7e3cf87c288cf342c6c6846707423622233cd8b1b06119c13c8d5904f64b246cb4467a8e6119ca348d0b005e362c6c181bd2902361c37086f71b2e165433a8d850331361ea40947f1b1251a46c58d8302e20cec19c8107008236543e2886d2906122c0708d970b2a19d43508725064e361aa41c59d06d13656a3f8d8908ce342c01781bd033216542c88d971b2a361c2459482a90351fc6c4948128d1520e3a086b4a90311542ce817106d20104083547f9a160e846c6547d8cfa51ee2cd86b6a8f3053480454778e8a0c9aa3ac06f04014ba606b92e90f1d51b62dc8380a8d719dc05c843a9b17119c0de833b067a09b4135879b23ea19fc0568d8b1ab2365c231828500721654a33d2e50331364e0cd8d858d3e21b43e244679aca519c19e8467067230bc6c28ad49b2351b41704d8584862f3234ec7410649119e6b28d0b03a20cf419d833928e605c408391f51b06361468594751b261bdc6cb86751aca16540178d8d0dc251ac0cc87c510da1a7c34e84670e4a36446c3814f064d51d61d58d8ca8e705c408654718cfa4d5aa37c171020d3616a35833d0672016c1708d85057e0b0456c546d8ece1be2a35cd6528cf519c6c1833d067209d413d8d851b2e0b8437b94699b1a342c1d58d92a8cf0cec19e826d23ea19fc6ac8d97050a3592206c42b08195196199870910c5518e2b8837f089612c2a30c5e30ccd50163439404a8bf1b1412d82bb05311cbe384872ea8bb168c971545b885a1552a2cc4290aad515e2168556a8ab1e8c06b5409812e5022a29c7630ccd5146096872109cd513e35586fca3e31dd48f8544d8132026c013544b822e1c2417654498db60aca934c4f1076a1054934431b86360d1aa23c6cb01da0a72a22c2db069106460f88190a887142c09d531d900621a2834d31d0e613a9675281dd03a241a2752cea503a6392a8e0c06f03164702a20c17d023213d4a1fd3a30a992d960be8b64a87b087410d8f34a56f42dc10c8faa9f4b4adc10d82191f4950ee08084b0a8731c1c63554378d861baaa1acf7b113a48641f49278a86703240628178a4eb49d47d283d3246950c630c861717952a6e283850909e22a6aa17c40f085d2a4628385090a022a42a16c00b002a0242a15c33b024205e2154d2ab055131260768c48a85301bca13c5ff04094fde20893c9265610449fb93c1284e33045e1823f184d509e20a8c0d193e08fc5d15425840a01cc03780a6a6970c649a553f788224fdaa11c12126a5508633f86b6a69314949a44b65822e1c3c27a82ef16ca04ea2f6c5ed0aca17baa0fc0ed0d9605943fd829aa83703740718026a82f))) (q (q (ReplayFast.packedGroup 6 0x3fdc1ff83a92009221e2b3888708b23fea707c12309d5221e1e1839708b23fc41f183ff20011e3e7fe83c3072e3fd41ff83a92005077e1ec901d08b2404a0c3cf1b08b23c52016c5690ace160c2b28029001e0034005835308623c5c01681df030e3c647828f1b030219cc3c787bf0fa620c4785821b1c1e3c442f987bb0b523c3c1c08499110e3c2470d8f0726764bb417182729c3715a400782f125da09ca707c3c5099210e41cb849907023c3a3c7c1d70ad2160ca4d81971e163c2410a87891e0d061e0c3878e910f075c33980b9293a526a3c7c3ab20251e261788270830f15a42b385830aca061c3c483ab1f791e261d48789200a0f647ff83c307fe0e5c7fb47898f120f641cb84311fde0e04976826e8f1319cc0eb821f032e1efc41883c5099210e424c8381072e0eac7f841878ace160c0c387bf0f12075c01b478987523eec1ec8fb907860ffc1cb8fb6830f159c2b2835310621e247e08fb10ce6061c05c8d730876132424c83c507023ee47db8063008e1e123c4c8310ace1e247ea8d7307b213241e28ffe8f13160c1d485670f1209ec7e6878f072e3f223c7d4b907b23f2a3c4c673043e075c0cb87c510da1a7c3728fd1106235cc1ec84c9078a3fea0efc5690ace0d4c7208e271c86383c33981df260e1efc3e988311c6214c47168d730992184e1e283d91c6d14c613882e305e23dbc71541df830215a42c1827b050238b47188e2f04de09c414f82e305e238a471585ab01b317d498d8f6e805b15a42b385830aca00a4007800d001602d406c8673005a077c72f8e111c9a125441d88310fb6221c298827d1c9209c42e5c2e305e23dbc72345318ce6363472c4495887a13241e2847187b2394a0efc673016a0d4c0c0828503be388c238843b087a12642648381078a386470d85a90be6132c2b18e1f10da4b9c35092f10e4a4712238c285030220ec41b88310f92221c3c7885d0d421a7c2e586130ac5077e142867303be20ec41887c9110e1e3c2ea869e83bf077c33980b5087612641c08ed309363bd20efc2850ce602d498387bf0f8e1f14418933510da10f497886a11b1a11c426481310e4a14c4778402d8ce602d42b485670b0615943c481df092a0a140eb81990f7e1f1c3e28831266a21b421e802d25e21a84264813102661c941e2853125220f6493844958ce602d42c18565092a3ce413e8f21266a20e40168f309e730ea42b3905107b2413c1e183ff072e4132790c88b1ead125633980b520b609f424a888b1e9d125605a9335005a42c20efc5831e42125433980b50ad2159c2b293d103be09c23cac8390fb1077e0e681df072e1e543ec8839087610f424c84c907020f1479c4795a2020a7c75244958aca160c7908673016a15a42b38495050609bc1388795107610ec21e849909920e041e283971e73425c1ec908e8f2b0b8c14787db0f2a3ce4880829f20d6417c7b782f12069440617190311ede4094178901e9edf17d410b8fa8892b02d424a85650b063c847abc673016a3d3e6c690190ce602d4798c43b09320e04791c39721213c8605a828503ae519a712c39724b11e2633980b506a63c847918e2503ae06643df87c70f8a20c499a886d087a00b497886a1099204c439284ff0f1138967988e249e7f0a7c0dc4e258ce602d441d8e2508753cc61a986731e4602d43d4802d1e613ce62d594069e470a14141826f04e23cdc7928f23051e0a7c1788f1d1e3e060c2d581cd008a17d49a64f219e7209f41428f209e73077433980b501ae1e8c97388310f8a10ec3c78e2589320e046bec3971e511e262988fa081b315a42c18029001e036479c8e2503ae1e249748f568f1302d479c81d7290a3d8c7d781d704de09c47b7828f053e0bc479f8f4f0b56011410a81ab1afa065a06cc0b50ad200a4007835301b242ec781818103ae52148e79283234609bc1389205051e0a7c1789101229216ac022806103561f343c4528383ae00a497440d98ad2159c2c18029001e00349418e6129824c1c3df883101b23a7c6b984c9078a0f6477040d9816a398498387c7266a03640998efd1d6e087ca6354c987023b52a63c13116b609c41ec83e3062e3b84773853308520f0aa60c21f04f23a7c75b94c304e239dc17182f1038a530474554c384fe09bc14f8ea8a5070ea41ec94c307564a0aa61c3ab072e49dca45d4b924b53eb614f826e9e2f15a42b28029001e002c78b8fad252e02d42c180290ce64a548578fa30302087c142948b10ba10f43e387c509924cd443692f10d4211c409887250a624a3aa45c28520331db441d4f17a032406c7df8e3f1e2e522c24c83811fe6126c808548ba022522c1c083951fe553062fa8197264a3ea2a45c67308624bb4a6093070f7e20c421d80b92915530613d948b84de3f4a7d6c43129160e0424c92ed1f5a530ca60929e9f5b53047d654c3816a530485c94c3298b4b9498354c384f209bc8d054c1816a19cc21d883b0f52035c13e828504de4162a45d48b1f1242549319265297f087c44b548b816a126c1ca8eff1e02397471086730302087c21d948b10b952f607b84aaa977116c22c901aa8771b74a1d54b98ace15941ff837f002a0f0a9a4c319269152d601a802f1c2d1f3e0d482530fc21f3a6e5c03d01ca360600e80909aff06fc0cb4d7d8f9a1f02194c22706760ce4194469d8676) (ReplayFast.packedGroup 6 0x11540208029001e002c1a9804d1c4e38dc0c0859500c6035c3df80950bde0a04138826f1c6238bc17182f1053e38ac71482131f52065ca5487d903421e4206bc56f0be20d4c41887bb0f0a10ec24c83771e410256983819b1c82084c2ff8e2a809b3c240ef856f0ce61154014804d04fa025480c825e812b077c10c8896809b069406b8595009a02542f8867308aa0d4c41d87b908760dcc005856f09320e0476985ff1e0a39fa0d2c02901ae1154142876c81af013404a80b70ade17c43398455030e0104014800f00160d4c72f8e531c9217fc0318e4704be20ec419883510721ea43ed80091092208472683d71cb639642b083f70f6e0694725828301ad06962bb85f104e209bc171829f03fa069472243f79cb21d1422a85871cba0fdc26480d701aa1a5409884c70a8a14ba1fbcd071a1215bc2f883bb07ee39547fa810e84bf1154005843b0ac2396204ac181030a397c2ff8e46809b02dc026818108e101362c685f10ce60d4c02680950f7501360268577001e1efc0758e471c921e2472640eb843e217204ac029016e15bc339845500160d4c418843b09320e0404a878506ee394414294c4812b018c1b98eca809b00a42c685f10ce611541a98185042e025402687ba812b085c0308185005216342bb85f10ce61154007800b0f7e217404a8e48809b01840c287d31f5201340fc40b78aee17c43398455008200a4007800b0bfa182412f80b71c4e397c72380b50b1a085c0c28061012b18143d1404d86a620c43c2843d087603ac04a81a506ee46b4401804c816f097c12c800b001e00a4020818708aa157430485fd0be219cc1a981810b2a19bc2b180b5016e1efc3e28d0319fe390471587d30f7621b410f888f1f521a8434f86410e121dc4360886910060bb212fc04104be19bc05c80b51c5919be22a85950016003c0148041030e157433985fd0c12158c3e2886d0d3e1a843b881810be20d4c3df87bb106215bc21e843b0a6e126438383810cde1b2473f849b1d091b26364818100c2223c3c283370c8203ac04a81a506ee1e4c3ac466f9d123b4c03083770f09158e983819b04263a2212fc00b001e00a4020818708aa157430485fd0ade17c433983531c4e397c7238e49016a163410b818500c218140fc8e590ac210ec41d88370fd200242b1825f034a0a3c0dd8e448ac3126424d85608c0b15bc2f883530fb21f5c41c879110c210ec24c83770ac115762ae85ef8bde09ec13e8e268bdf38b41428e488abb18242fe85770ade19cc1a9827104de0b8c19d855d1c4e397c72380b5050606140308f6f1c961f6414f88390f22391421d804b093215861c08e508abb182430286010bfa15bc2f88181050a16541408d051c8238ac717821f1ede0a7c3e987d71c521efc43081970b5606f46ca8e3e83bf061c0208029001e00340058e431cc2350469f81df1dc21574781821f0b223adc2b087bf260e065c443827904fe06f47808e9f1d5217bc337856f0c0218146ca466f837a34fc6a083c3078a1924979931f26e23ee22b0c0411c8602d47308f0908aa15747818eb703be3b84007800d0fa620c42b082791d3e39dc1e284c9087a19bc7a74e778aee18241388e8b05c63dba2b0c0290082390c05a8e611e1211542ae94c51e0515760ef8ee11cc2010472180b51e1211540c3800f001a10c42fe83c5099215743e98831087a35cc2b0866f1d3e3adc78c8fa71d161e8e7d482e304e11576784800d03be3b842fe83c5099239840c080411c8602d469f8d4108aa061c0148011001e002c1aa835308621efc3d1827904fe3a7c75b8ea91f4e4bcc78c88871f823a2c780855b0aba018421e883b0fb600247d48fb105c61604135868325ea17bc16a85e48f471e8c98441df8082390c05a8e611e1211540c38029001e002c1ec8f031cee0f5c77e8ee71dee3c040ef94549b2b4c7c2f541df80c6060405a835310621e147d881df0aba3f520efc0b507ae3bf40ef8d949dcf02d40ef92e5110d39de1ec8f0300c639840c080411c8602d469f8d41030e00a4007800d00160d4c13c827f1d3e3adc7548fa707ae0f3477e8ee70e8a3c2c74585f71fea3c042c588870f7e1f4c7d482e304e209ac337829f1e7239da7fac6650c5e15bc2fd85f9263e52aa7eac43b0932126ca644fc184fe3aa475b82791d3e34fc6a08887032e3c040de85ef0cbe5014a618fb9837e39da7d8c5bb0b7239dc0258ed48bdf17a42f785710b6a09c417a931e9e9f09c417182f11e9d3e9e105821f04263c0c74585ff1e2d3d5e2dc837e9e9f3dbc7454f398bee1f4c3c287bb034a2222798d2eb260d03662c6827d1c9209c417182f11c8e061406c43f787ea0fdc1bf8e509e430e0471a4f1b9c6a126c71d4f198bfe088c7859451040d3c5e17882069e2b38fc788c6e51c753c2e3a28e1e9e13061c1b14f078e2a138a782c213112d387e2ff82230c6d386e2ff863283bf084c0ef85ff1d15221e2c5819b032e09e413f81bd038a3a7c7548e77053e530c2b881b88f1f17f41e141df841618dc3a28eb6830f00fc020800d0b4616841b0859d005a061c22d84631dee00340c3846308623e9c006818703be118c22d929883bf00340c3845b08c64a5c231845b03be0e5ca4580aa83bf0f6493b4187830e52ec8084187830e390c22c8e3a830f159c0c381df0f1e221c7ff83c3072e)) (q (ReplayFast.packedGroup 6 0x38243a384cb0e4e33bc25d8cec8b4f05cc2d381068baf05cc96481068b97172c70485d7098d184e2b294948baf382c30283f68b97382c2eb8dcd0b42172c9718d528baf07941e78dee8b9707946f78e0b0b9638241fb85d70c0b16849d445d787a637322e5c1e507ae37ba2d3c48103e9079629f854303ca4c4c6a941e59b6615846b181e51c1614f429f83eb07d238246e6814f090e14aa2c3c7430a59158e33f82708ac3033c1fb455d912a1bba298c75f2752053c96485a10e9111c60b9810c85430a842388495098f373469c83a11c0112560bb85a109234b8c05144718ed2199a1fbc173020d0a8629e854307ee0a842178df688731bc4202d36b0a910fde0b9853d0a8214fc2a18405199e0ed46f79313077e07946a985671c160fac1f483f71c111016202842302e6041c202877f0a7e150c20e93131bde0ed403e80cf0a82150c2788e09029a2a1c08c88b6883b05dc051440582e614f42a0853f0a8633946688ce3076a13c46f78e0926260efc0f28d530ace382c1f483f79b9a4ea408343778e1e4c749bf4373913222440ce885b0fea0a740ad8550854314f42a0853f0a863384671841d19990a0e0bf87830e0e13cc19893ed0e59097e1d183971b8e377c1be837b040f002c2b292cc83eb150429f81f483fb054c29541f5818211320f2c53f0a86077e2fe83be834b1dd439841a185ba0d22099c18903c9036602b93ba81af14d42818691116602569b586ea809b0b4c1584007800e396400380411c4e077c784804d012a0a0c7258e4d0bde02d46838d090ce611540c3800f001a002c218849101ae394c1e183c50992136426b851b087a20ec3ed80d905c60bc42e58e471cbe018431b820b03ea08c4722829f255609ba06cc26b05460a840bc84050edd035e0208e27012a0a0c7258e4d0bde061c00780d710761f6c06c83d91cbd036678587451c8e18dc0c2820b26762224171823104d60a7c72240d78082389c04a8e4d0bde02d43398455030e003c1a9843b01ae097c24d8e450ae2169c728818304e203642dc82e305e2397c72e8e470e8a161ca54820b0c6d02560208e27016a19cc22a800d012a397c0998839092904ce0208e27016a19cc22a8029111639640d08e5d203210ec12f849b0b72394204ac0411c4e02d433984550052003404a8e53078a132480c843c812b02541eb8e5b026639320d0c5871b1904ce72c87d90082389c05a867308aa061c0148f0b0e8a391c31b8185041622241188e452032035e0208e27016a115421d825f0936171472840958082389c05a867308aa061c014800b266a20e4978843d0876393409881330992126472d87451cb218bc297825f0936191c728837d0b72109c335400783be3c24003809501ae0a1422a80292989035e0ef8095112e035c014800703be3c2422a8095050a01343398187001a082c0d085950f8e222c35087250c6e158c78b8eb4834311543d340d78052001c0ef8f09012a01340c38041001a225c105821f0426165422a82850ce610c424887a70f8e1f9c44586a10e4a035c31b82610ac60b8c10340d79d1a3a747858e78816f012c0d44095800e077c2ca86731e1211540208029001602542f7821903361efc3e2883110da10ec34f84991c76126c3728e3528da38fa04ac1df0b2a01343398f0908aa0104014800d03420254717828103361f1443680d70d3d02560068041009a068400381df0b2a19cc7848455030e00a4007800b016e065c3df87c50f821f4c418886d0f1610ec24c8e3b093638d41c085710b4e16e404a8e3f1c821b942eb869b0ca2362a05bc1bd034a3cfc05b41a58ae209bc14f80b7837e38a2003c1df0b2a060402686731e12061c0208029001e00340058353086202e405a8e2d0342001c3df819b032e0a047188e2f034a0f0c1e292f3092202dc72081fd0ae2169c29882710fae0bc443085f51c5507f60de8d051a0207f471f81c51e7e38a20fec5e90bd6192498f41a5834216540cd82811c5e38c40cb8e3707b2390405b83d71c7902de0de8f0b1c56213c0df8e3f1c5216ec79f4007801a010402680b5017238b40ef8f09001e1f4c4188e31000e390429885710c2619cc22a80410016132421c849907023c6a003c0b50082077c784804d034a0a0471880b9000e10c405b8745092102de0208e2f0fa634146808e2d0b2a061c014800f001618dc3178e1f016e194471585710d061a1c97a8e3f109e074c3e0878b03fa3c442eb41fd8b5638a414f81ba834b115433985950052003402080b5017238b40d0819b0f8a21b434f81a501ae38ba0d2c00d001e01040c38673016a02e471687d30b2a00a40d0819b0f8a21b471881a508aa1a84392800703fa14c405b8e4083fb010471884550ce61654014819b0f8a21b435087250d3e34146808187007e0034341868703fa390431792f51e2907f6306822d05e208220d2c4550b2a1a7c37086a10e4a068431b8e411c761b9471f80950ae217941ec83e3098a38dc71c8b61084e0f0a0d0c20b042638c478b8e2a81af1b9c71d40b78416387c138826f1c560b8c14f81f5046238a204ac5311c6101360ef80410052003c2f88577009a02e405a8e2d1c4e02543df87d304e238c417182f11c56084c7d440958b2a15dc04a828104e209bc7188e2f05e20a7c7158e29042635fa026cf0903be02dc2bb85f10ce6) (q (ReplayFast.packedGroup 6 0x195e32b868f258b0b6494152b788064242941c2dd0bd9425e00592e48caf1a3c16c865683534b1c0d446578cae3aa42b585650ed61da496286531cba3f4c05092c9211200fc97281792586005403790410cb640bc0e38faf84622a9a32dc2a50371195e32d8657256d196e85b865b21511a3e975859d1d52159c2c18565235a17840f090972032193c785840108063ebc9419309259641fc81383d9030616c4793875f02a240e4191823105c62cec3478e36a6130e2c1e88e52a12f159c2b293231cbe0e2c1ce909721524bf6201864ea123424497e8e4f070e394297ec395074241f2978d3ab15654bae2b292c50cae194c8538e5d235a079c9739095072a42ba974c17f20054b9e201805706fd4b96036814501214b261d090aea58b42dc72f83ab21614b0685b924f1cbd4ade32990a6a5230db4a0a8b8ea50741f41e8908ea1233964842838b212149f62ce90611c96195c83285670aca193c20190638716418a93bd277156140662b3856520313c863bc8f20a4f7224444d87f5102a0a740ad8342a4ef0db455a524f872e425a880c75d2201481640a8342a3e70aec1628b6aa3d71dac3b4826f04da0bcc0618178a3b705fc7e051c782fa3f028e2c36d094546b68d68247049e2a9a8d6caaf048a2d028d1c6c50dd544662ea8abaa2031a5c3498bad20022f2284fc17f098a400a843cb6320bf0b143828b94a0b70b241a48b94a06b2d5c1238b3aa03b1f4c4445019a792193a802d383238e205a801c7832802205a800c5210e8d3ff638793109ff72d6c5d88693175d3fdea1984529fab1d8c37c4fd38ace15943278f6f813a028a754cea91edd3f0626284c70aa13ee65cc824716a13ec636286ee9f5f3ebc84383d520fd3ebe1e883e5213d157642b86c50ab93ea63628b7a9edf3dbc83b4fa7825a13aa7b7c59d1e9f41b47268f3f874241ca79ccabb1e63090c5a64f2b8aca193c102809d00de028a790c6c50cba1bbc44a887e9e372164440865c9e330f4c93d4f179cf60e8c88a4f15998e33143498c469e233c44662823f18553c46126824118053c2e5cb8247169d3aa62b390791d52084473c875f206d3aa63298ea89e133c2483f83d91e4d3c261f483d11e553aa62b38ea90b4641b41f483d107ba3c948378e8b20e13aa62e387631d513c1651f8247148d3b9e0b480a29d5f490493e83d31f5d3aa683d86f920e61b945e34ea5a1160e8c72f4e8b880249aa73ccf25043a41e273bc3d11d5d390600a8204916700bc4594e3d806a3cc271cc035298938de1a894a89c6314e4a0f40d78ee2035a717c4f328710aa602982a89c5750f495b4e2982fa510a443c0c7110d21260be88488f8313d43e04037806a00da713c33b25f903ae0c080ea9c1b025ca054e0b823a4f9220dc41b267d365610b8d94962f03f458b404d81ea0132704c03b29691ed60be87b491130614444485d8302217240bc783102d380611294289bf7120ca38440d813a10326fbc53f258137be10691189b9b373411f824311dd3736483823d127136ce0c6818b064a0cb4090830c83b73a940e781db1cb9365603085f503f1363e26983c49b1b053c0724d8b817603926b9c6dd23e5358e2da85b70edd035e26080d69a1b14746864d538d8a0a6a69cc54f10560ff2686c43f09cd34163bf861720d24fd2273c12309cd340e3b1875d0d164dba680c5730ad617921c8c05506f90e161c2839d0722482a1c2cecf070a3b0267fc01701f6518a677c5bd06fd338e3b587630a8203fc2578c3580a205e258bc1ad056107660ec8ea4950f026c0bc438f99c60e3c61a8397162d0e3e6718a871d7a0e3c7624ce399de30d46718b1699df2a1c75c4ce3986a0ea49044b17962e488a61ac39d186933862d581a899b7336c13c8285231d336e802827b1f993346668827b04f23fda668cfc9050a45e2667cccf23420a147e94ccf84f609e480d4ccda42209ec8af4c3587460e2c9274b1787520e449064a87950e3b941c48ecc950f0e6c1c28ed0932f0e8c1c590ec9167070c447d48d00bd222e9aa92a50371221e0b6816b280a09c2432c543013a05e23f3c1670fcd21860c483570b8a1c42424c4f50a991ea625d87a8906f20dc1f283d123d520de8ed83d523a520d612d828a906719ac0f386470375208618e83468fd3192c2c047e782aa4b1404392c28fb71d743a347d7822e1dec0be84f50a9a215c4298855112a20043d786f1235a09f409c47cfa7d2022c04393ea8f8304643db47b982fa04e23dbc17d02751ea63bd94368f4f126ca3547a38cfa114a3c9c8950dd51d963bd944088bb265c22e45d78eca0eac2eb4791a64a4cea3c5c29f0d751e265978419162d1db60a6852a8ecb15042a18d25270e34323afc06f04091d660a590088d93168497146c184621f3a34dc53d0a7e1a6a20ec07d08391a6e0a7852a8d2b16ac02281cd0351161e0a7853d0a7e12242c341f588fa07d2337c7430d71190661a83fa8baf15042a18d8f270e377a265c4cb1ae5172e33f85a7817e09c2298c89510c9131e9b586ee85430b4c08641e5898e14f429f82a103ca14a4295853107ed11763af853d0a7e14a429581510e91079615085a71bf6175c70685cb0c1a07946f7875f0a7e38243a3845d09961c9c66d42a18b4e37ec2eb8e0d0b9618340f28def05421d7c29e87650a7e380437c83f7090e) (ReplayFast.packedGroup 6 0x171c1a48411037a160c31d864f0ebe3c2c1fa888b0ef216cc1dd8ea70cba3b7c7818ec7110a0f3c373885b0a9219c65c9824716950eee3bc860f0bee3a8468f8d1b1d7639f4764806905021b8c373819507621efc40c87d3103e0eea2fbc3d11d960e1c76c45b39e161de40ce81bd0302160c31d802f032e1efc3e9881f1b6e197443f887b069a374c8d792411b9e487489786e300d217dc1ddd33b10c61c3c1dd434d869a0e2c6f29137236e379c93392490dc617dc2d9867110c536de2c181bd005e065c3e3879d0f7e3c2c3bc863b0c1e40746db8dbb808e017a6dbc81f0fa6469c90391251b7648446db9010a03b0e2c1d0878a8ce319c43dd50118dc61b9c034933b075a0eec40c870f10c53d2e926838b2441217673f8e6b10ba3b2a77cc02f032e1efc3e187d30fc23be47a583951dd64384118912a9e97449486d885d240d3be601781970f861f841c583a11dd63be411883d122613be61e890e89dd72d2c9748250863f0c7c80b8e891dbe3b4c444c231016e4b1c444485d846222223c5c3d124850d460de85670aca079c327875f27924b9c7458f4b0ca60d447688edd07a23b142d1803f06ca3c0422a878b0f7e20c41ea8ef9090e11ec7798e3f291e3baa3c5c5690b06065442e827b1c7e1e2c74d4351a03a45041a88583005e065c3df818100d20f441ea92470b4600fc1b29253008e0e543c2928f090e11ec80880b52509494e92e9265090e11ec7f9889724a5491e906839524653d2e7a5924724c60e5494a5247875638928a0d135072a450280ed247072a49ca7a5ced31dfe0e4c77a4f45a03a065a709ce131e8a0e5c7a5543987163e2a6fccdf90f7d50a68a3912f071244da7d5cfab1efe0e247c5541f89861a4437851ad9f56388c1cb8f8a90ef0ea41ce91ac90e3000c3e1400590e221dc3e987c9000a065a80ed01d0f7d02de2d880b6a8171fd414e5407a02209e48cc52c9818e4b229fac17b06614fa635487daa6cb1ab45c652f1a52a3e8c1f49232852f0a5c7e95283909a203a84bcb0d27d13aa680b90971d510a5e0ed8297041a086c2b385650c9e1d7c80c84031d1244dc1cb838b235b451c2ce912ea1df0e1c7694bdd82322f749f95099a02e3bd484bced3070e3b1a80bd017241e0e5491a501787160e8492c431fa1ca39d41c590ee852f159c2b292f121320d1c1a4807d202e2f0414b831f062629345c2817d235a045c3db87af10aa4064208854f0ef60b745e34297a02e076c84b81bf21320d245e08b63039e01f45e487752506293414b841120310a5e0be87b52776215c42a82790ff21ebc71482cf02be0a5a941c3470ad6159c2b2876b0c764aec043808b028a2e145b187090c9e219407c863925062dda80bd099068e425c03e8245202e0c7c1898a3f16962cfc721c77f02fa108c284811726c917be2f78e4304f23a7a80bd097048a42640ed81d30c76405c51f8b5116961dcc30b93f508463c6aa00d2cb09d1405e1a392bb02a2052c3478b3f16a2405c5a54297852e2dda8d6c75d09da14143a386af1759426684b8f31a35a3cc45ca50979576425c2b3856521322ae4978d4590c9d04f609e8159027d426603e93e903b62aec84c8a29068e1dfc0be940106262ab408b92f10f6e1ebc42a84230a9d4bc63ae84ed0a0a4bc2a00ca2915522aec55f850b05ba2af43498d04a1330d1c95d932b02a2052c5568abf1552426480bc6170ee61c24211850718d61cbc80b8159114209e495753e9a35a2aea880c68d22014f96637945ea6f703449bd510d84b644329e8c7f91aa54eee28587b525f204fa84cd3591571410e02981b89d4b3a9485b4f1f9e3e410a7dbd0991f6e09f482653ab8a2a4d62851d2a905653cde8458f3707a6428a9d4c2410496173c5684f27843a3c9a95bd0a9043a3cb20edd2b703b54e1e36293258ef63f02586cb0d049a09041258ac6a56f16742b3856520324adc3274f39825a0c320edc1db0ace15943278fd3264a4062586cf39161a08fc567534d80ae06da99fce450392397232dc0530cb54c963af840325814c7672c81c7205540fe8588211207d4b0698e92c1042241041cb903aa087410c1078f36a6471fb43fb531d9cbe4c6e1088e469e3f08741088f1e9cc317bc7305311a152084481e53098686355c37750018eba4002956cef3255a3b02975ced51e020e2476452cb825a048c19547f38fe621aa964c2f304e141962b385651116193a831ccbf047e3092830c7ef0f61416e623823f17b53ce6124823d18013aa677a9295074648d2445c4292031195e21780a883b73aa432b8f390aca076c0f681e30bc216745e390871c964184831839d25ce41920edcabb0aca076c5e3905b1c96071c8118fd32376222a0edc76303b2166c37e41d983b2076a941cc73176d41ae3b886930dd53ce632b8ea91e721c14941870505ba2f1c1678fd3157615942ea8e5d038e222c8174f398ace159479c859d0c9e027495b80a89e733aa479c85670aca1dac0f382d30c9e06ec0058053009e028c97288649e73195c79c8b94915f1aa437c46578cae0d2475486572592159c2b2876b0ec646b42f0906b206a3f4c93e8b1727aa03d43278865020a01b4179803d115d49f68f98b79056e2e5a835d27d20d5418e83090631c954b260f69097869246b2445c76b0eba1da4445909703711a3e55482451675))))) (q (q (q (ReplayFast.packedGroup 6 0x510e29a863b168a2d3c59e8b3b09821a5c3bd83350d8a1bac44c889110b6218c9b48a3f25764cac59f870916a15106283850117611f060be87c08f6f1edc2a54f5d81a2045c20c84bf02fa14147ae47c18a96215404187af0f8150e60398204a7ff2e449dfc82b1c194de6121900515712c469bc93bf047e08f458853bf980a0924569537996a22afc1218b98a6ef43d41189138a5f34be411e8b3308322c6a9b2d03f0ebe3e9297ccbc508322e92973cb9f17062eec963ce0b22875044706512996b238345af50a9843642a281fd143207d303e60784191851420604b8c3b81da30ea3c9c6c50f253dd6840820d04323dd489445538e0e0464396855302713dd63af8f74a4e749cc60b913d8d32016a854d13d041a42a2956c41315d94a162098bd2a4e71a4c3488bd4a4a749cc11e9252a4e72ffc1248acc991f323c65a525d8826334a419c0a9013620ca7d3c2b50d1a1bea647c7310e5e1a646478cab087e3e9a5fdcd0d17f5494e11f8b0a98770db43658c3aa49b4934124823d18054936568823f161d491e32485670aca44c48f5cfa50ebe4b048a1c20d0436450a8dbc75f040a46be03980a2a3532af45cb8243169d450672c81d31de544fe5a58243172544ee4cb90e2a2630dec1bf800b00a24434671510f83a606fc739510da5ca028a87bc4fb0a0e2eea874c507157142e620f8413173d42ae97381e6a14f104c5ac4095812a152284bc76325ce06ec02984b098df1c1c63750878d261a445ad50698e1231ba80ed01d04864042832cb3b04862aa282bc17d0d8a3f02817c1d1215d407655c9019882a2ac2808cb43082a2d2a7a6c1dd038e07448174f1f841a3a22286cf4d1e3d0fce286835f07e540063579000a00f22bc6024fbf8a3e4efa7ddc1f104b6443a7dbc1f122193e565f3825b17dd3e1e30e8513027a154c3984f618ef6187434985070e613d769bb854a9eb310c42584f3189da143c3ed86af17553cae89d83a322513a6e08082b29bcb16643308de497e32afc5568aab15722ad4384877518e52cd689f823121ed1d2e3bd86931df1076e2b485670aca076c3a58e9b0e0a06841a48347059e3cac327809d23d6516431a932b06261d145f88b35165e28e457f877b098a107c445c083022e222a795c74b06920b3c1a381a10e0a3a6c0ed85990b3e15a42b3856516c62f1c55d8b770c9e2d340da809d033e47ac2ea90ff205e09ec8634f21999e33441cb85ee9d371d2c3828e9a9df3142c83487b49d371d2c74d874b03b6183431d8349056a3be4125824103420b3c5618acd15a23bae2128eea9df31d2c1a482b503b6183431d81a1059e108477c8245169e2d2c7758b3c9df32ae455e8aab1dd7131476f4e9b868e3a6c0ed4377866a0dda753d3790a9d398659a823d1855347e97c854c999f333c68f8ea72171336e66d90ab1f7609f4828468f8d1e092c1208ac08f6f4be43db45ef8bde39825f8c23d184a2f6c5f48bf114ba063c12d850920ad3b7e2e78f209d4f09f414290589d432d843498bc49d3718d43a293588a631c1c2984c6f866a1b2c63794469d03397413d8e9a987730ec1fe4e55a11207447624de59bca07740e98e549cdb059c1594e2380160dfa6f3c17d26e9379685381d11dc9373e2848dce9ba71e0c6e7d39b102d36ee3bf85509b6f1dfc2a44d1f999e3efa68dcc9506da328a668ccd11f6d222e0be850927461542444cc2f18f631dc63c86970a021014a1b487fa25a083484442978b9e0a5a43bd3ff288d058e0b183fc90bb3e54956474b8e96207e84b8b0d1e61206e1d1839720f9206672a90810746429a3a5c56503b6167c2b3864f0b3207b40f3809d0ed61d7416980a3037618d4005801500a6024443292e5028e1d2a2f0c4c5063f10649744297898a17820edc56d03b60c7c10c820d04360a5c2b385651032079c40d875f01564b9c8d6481b8aca3a248a3839710ee44dc973913c9033159c2b2864f0ada076c18f8219041a086c2ce856710321d7c0558e231efe100ca1c48199d1221dc897838b227a100c89b46e399823c8463d45f7849a09042e78c028bc31dfc78d85508b674d9437c43bb8726483a1d6d007101d0d368d48f611eb20f447ae431f8ada0a5c1a682df069a0c7c2b68297178e41941d68bc0875f166c2ce8ec8875b0ad4262841f0e0a4ba45ca434d863e15b41a48b95052e076c0f685e1178e1df42e385670aca193c04e888b178205fc262841f069a154442b881b075e0ec41b580a9080217dc8438ea6869b160c0de802f032e1f1c3ce87bf03da17845e385670aca193c4458bc1098a0d245ca817f013a1df40f1819d0b36171c31d841f0aa2215c42980a925ce10041d6834d0ebe16ca1d6c17f098a1df42a88857103636ec1d6434d830240741a6431f863e3f4a1a8c6e31d8d0c7e80c85670aca193c20084030ada222c40c83bb056a104414b81bd03b6160c1a8875f0b3a078418f881f1cd23ae475d88891cf9207e01d81970f7e1f0c3e987e110ba0e1c77583d11cda08c474048198ada076c2c18297037a0eec15a90190822159c2b2864f1116100c200881903ce16747958ef9063d20662b685670aca193c04e81db052e0eec0f0835101451b8e76f83d31c450eee1dd8fd28b670e2c1d08f8707d20f4c92443bb8ace406474585650ada076c14b81e325ce07b42f0859d0b36) (ReplayFast.packedGroup 6 0x106430e874b0a0e297c95d8bf30e12096c39793c702b322840ac92ae8e9710643ba850b0f6a215c42a884310f24f6460e80f727e63be4611941724e510160ed870503420ec41f8834900b60b3c32485690ace2c645688b3915ea025c20c840514764aec101826d160207c412d91090c3a19847db44058eea106431d87630a1605f469c836b06da505459443f18a6a0ec41a482cf056a076c324863b0ef60fc411e840517a62f345ef84c50baa10643628fb11f8222440be946514a64aec5e7440587620fc411e877b0a8a0d2416782b503b6192420292bb0e96303c5f68bf5098a17543628fb104b63f04448815b10171fd46a9474b87e20ec43bd8349056a1a4c26285d50e961bc2202c3b107e208f43bd854506920b3c15a81db0c9210146078bed17122982202c3b107e208f43bd8349059e0ad40ed86490d2620fc202474b912621e47b0440597ca1d2c52a43f18ef614d41a482cf056a076c38286490c76202c1f88adb15ce2b54262809708321b142028a2d25762b5ca3288531297141c2a4440588321dec31d87630a1605f469c836b06da505456e43f18762076c3828349056a0b3c40586490ad2159c1f892bb040609b42028af7160613140f8825b221510163bd8693080a20fe362894a880b1a4c3bd92ad28cd0fc620281db0e0a0d2415a82cf10161dec2a283b10c9218ec3b1883f0d8a2bbc97c8b1b147a131404b817d0a121f0469c8b2d06da0fc45954aef8ef61a4c4a5cf61114e225426286ea880b076c3828349056a0b3c1d8880b034219242b485670d6a1fc420292bb040609b44a58af71f762c0a4a5c77b12963eec57c841328cd252e3bd92ad15de13142809462880b076c3828349056a0b3c1d886490809202e3bd85350c9218ec5648ac115862b4c26284190d8a1a4c37588991122216ca3287b5101520fe57b8a2f0e962bb2405ca2b25762b12202c7f10ef61014362880b09821bac44c889310b621e49b48f611479202e5898b25146a1d2e20a861d0e951fc634b86931649101657b8aef145e1a4c04180d11f0d0ec60ed81a1080a252c0ed8649080a0ec4313932b068e0c4c5df85650e0a0d2416781b5056a159c41f87f110152efe3ae90010d5e2d2c52590b90e8e3cc428d92e690172d8459d8b5916a6516c216819f0a2e429c1df8b5f076a43c23f8c1db06920ad41678347080a0ec49958313107e15a413685650e0a06d43248bbf0fe231cc34b880b0e86516a639cb9b16de2dfc0cf841304b610b486247f1968a2cf451f87f1167d2efe5a58b7517062eac2ea819f04b61a5c864859b218d20fe3828ab915522aac5148aad114a2acc3f8c697098603441af850f106a11e441f87f0876310140ed81a10762252ea2b8bc287632efc31d81db0c921c141a482b5059e10141d885310b06515c19b8bc5173e252c5ba8ea121721dc42ea853b012e1b140cf86e91132224441687dd28ca218ca0493b104761c0c1b78e36977f076c38284050faf515c55c4531954e2d2c5a18b3d16762d4429d83350d8a1dc434985d526b21ba428a85308763076c38281a106920b3c20282b50c921ad41d887d716c22d9c554908710151f5e0ed86490e0a06841a482b5059e15940da840507621ad42ae94570fad202e0ed85650e0a0d2416781b50c92159c2ea880b033e43fc331855690172db42168413284a2cd23ebcab916ea2eac2ea819f06be439c2ce90fe876315940da8aa716862d1459e8b510baa0d7c261877108263ec444c880b07623d342ce93168abb1a5c7fd45318a622d22202c1db0aca1c141a482cf036a0d1c15a81a10c9215a42b3875d0aba1014313932b06261abc136874709da146c1df87d7169e2af402d8b7917462e1c5df819f04b60ed486147d78a8a42e43bd87d715522d4c5208b898baa415a3ebc77b0a8a42e43eb84c50a92215c4298895104a212c5c485d51f622da45b68e0b16e52e265588e0d156d1f5e5538a3f167e2d2426285d50fad10162ae8545068e0d2416782b50342076c32485650c761d8c85c9443080a2f2c02d8b7917461dd45c48a4f25762e1c3848c73177203dc89884ae9713025c28387750c761d8c3da817d10a634e4412836d1c1a2ee41f88bbe880b076c324854521720d2416782b50e0a1dec5c48b6715522d4c26285d50a0e10147d84b8983b606841a482b5068e19242a290b9288615742b28705059e06d42b6856b0ad2159c7ae92bb01c209b487b8abf16f62e242ea819f04b6431c33190c4a1ef1dec2a290b90d2643f43b5875d09da43dca0087e711460f0a7aed441157e17547ae54678a0e43f2a21cb4f16762d44a20c5070ef61a4c87ec4c528c53d763bd8b7b20ae29425f8c75d0c762fc46868ab68abb15141a38349059e0ad40d081db0e0a1924a2190fd26560c4c85c94410a02157402d8ba3170e3d74527455d8ef613042a48857112a519c2ae86970baa2aa2a33c6f10dd61b142ea8aaaa8832acc5b78baf14921754a0fc6c50ef6471a87ec5450aca06d42b486b521725104280941f17962af402d8b790d32067ca3390fd257614caa33cb7900b609b45c3825b2191507e3bd84c10a92215c44a8fa916ce2aa42ea941e9f53215c44a86970dd651547d4544197622ebc5ad8ffb0eea1314a209463a8aa15222aec77b09821a5c2a4855d16a5515642b8855112a21e43758755268d)) (q (ReplayFast.packedGroup 6 0x69431380b7047e19243bd80490a1e177c35f877b0eba0fc4381854910a6209423a84d50d5e1d1c28d85270e9629ec3e08c988e9718ec3b193b11c1a0dac1b69415195d11d63bd854910a6209442b8895107a18ec3b18697012a1ea43628c7918ea03dc1af93b108ea0dac7ac44d58ef60fc4381854910a620942b3876b0eba18ec3b18c9518ee50249d88e0d06e60ecc1b58d1b194a1d243a380f709623efc45184d50f364f3c191470389da14043ed86af18ee0dce362877b0d1a1bac1b981e68a1f08fc31d8763160a143c2a48853104a4ec41b5836d282a2c22287c4ed0a021f6c3578b06834b131405b80d3047e076c32480490ace06942ef829b0cda143c35fc2b503d9143e3bd83b90a1e15244298825194218ec3b193b106d60db4a0a8cb68a1f1d7427685090a0213c45428cad197a048c9da8e8b09d10ee6283825c8537177c12bc66105de20ca0d2c0b701a608fc3bd86e10092076c324863b0ec62c445828693012e141c0d2825d033a0ad445c8aea81a7076c324854521720cd40ed829b0c4e192405b877b0092194431d8b8b04ae24dc49d87df098a0edc5c686970a020d7c2a4885710a620f4412847508f250249d880b501a60ee41b88784876f1d74357874709da146c9ff8548853702dc14d8335858a427a14dc1db0c920cdc3bd8535009219442c1863b1716095c49b893b17321f7c26285070a92214c412940927620edc1b787bb0e061afc43141a58a92214c42a87dd10f208ec10881a484bb1a4c3bd9462812b1dec34b850101290956283939b066102de02481db0c92194431d825d066a107c14d8627098a4ba45638bf704aa1f7c3e583b1016e2f8c1f8c2d30f0d02de3bd86c50dd62264448885b105a1fd42a8815d02b60ff405b829c87631d7434686970e8e2fe427685270a3629643e08bfc866b0ad41628ac70bbe07b214dc649098a4ba45638bf7180a177c349829b17c60bbe16981ec853713143bd85350eba18ec19a86c50dd62264448885b108a218c3da854927b21c1c52c850317f22fec5fe425d8092076c3248b41058a1514808909e81df03dc99440e982fe373a024c1db0c9215a42b3870503420d241a382cf07620fc43138313040609b4024825d01de03a411e87f284bb189c2b3825d047a2f64452842d17aa4a14336835f0b3a3dd212ec70514c103be024834907e2076c31383b1056a19243ae80ef047a063c12e85d505361014346869705de1d1c60385211811101612d86c5051210143f5815f10150bbe14d862728ae0bba202c2890fd61fb4400889305da1d4437442ef8eba1a3434b8747182613b428d8c2126fe2b94705429b868e0c4ca2b8bee84bb0b3ca2b8be681df0d242b482cf068e0c4c136856704064cac31385650e0a06d415a80ef04ba0a6c57e8af9114a516c2168afb0e861a5c2098b3484bb0b3c382874a81df1c145668ac5158628ac4528acb0d2e0344041850f106a418409e4049869215a4167834707e20c4c13681db0ace080c99586270762068438286490092016c074823d17d6303452f8bf3083205f408b825b010614246f387ad0f5e200442a939705d903a602d8ad115ea0a6c58040498a6a0d1c1f8831326560ec41a482cf03b61c14324863b0ef603a419b823d00922b6c56a8a2d15ae025c0be811703e2131420c855110a61f74400879704760a4c1744049876203a411e877b069215a4167834707e20c4c13681db0ace080c99586270e0a19242c1863b098a012414d8af903b61c141a482cf07620fc43138347062603a420c863b0b061924995877b047a131402486c5056a28c40be8fc10b8e491a024c3370a6a28bc5748aed120223f40be81f1022e025c20c855110a61f7440088250f2e08ec17782e927620124386870b04ba0dbc1b680ef0f790a6e0f8825b1f6e086c81940e98ef60d1c1f8831326560d2416782b503b61924074829b17a62f3452986c502fa175420c8fc085370ec40ed864906920ad416783f126560d1c18980e90ef6189c26285d505361b147d888991122216c3fa84051f82153420884ed0cda166c3ed440582b605f46a9825b14ad0a6e5f28a5517c2106444540e98ef61c1419f865115922b145608ac31456096c362817d04aa1f7c3e584c508323f042a888570ff2517c14d80e919c10fc61d881db0e0a06841f884050fe608f4a2b8b308fe7515c613440587e20ec40ed8405047a1fcca2b8bd88fe7076c1f883b1080a08f43f9945718511fce0ed864906920b3c1f88405076208f40c782b50c762bbc95d94570d261dc47ca8bef18122f9c14483330e1214ec36287f295df159c0ed864907e210141d8823d031e0d1c19585d528ae1a4c3b8834706920b3c15a875d0c7630245f3853b066a1b1437488911126218c3f687070512308412c92cb236e0c32202c3f103b61c142028a61a8ae2b82202c1db07620fc41a482cf0e0a192431d840514c24aec57782b50d261d2c362861d28ae1dc458a8afd08261c2441f872a94c3076c1f8870514c22bbea2b8b3294c30ec40ed83f1080a1c141a482cf056a192431d874b0d8a2984a2b8a3694c31a4c530841328ae2c52530c77128ae18742898731162a20fe45388ab112a20b437586e907264ec23a5d45715e11016382945715990fc61d88349059e06840ed86490ec60fc402d8405047a2fac6168c0d0eea) (ReplayFast.packedGroup 6 0x2d0a5dfc6a70e8d2e265a4824717212d4659e824716d51576843855d16cd2cd659e824515552cb62fc86309657091c5a142ad831206341564b258c061d7a58dd36b03592c665a3824515692c56285869328aa1532587ca29048a28fa584cabf048a2d42581d4650e1222843964b01968e091c5c74afb8b6a179a57cd44d02f12bdea25811727c12bd62da85e48eab2ae41228b4a8e531dfc3488503129606b43aa86530e512bbe5a2824717192bb62fc863295d32d3c1228abc95cb2d141228ab28fd319343f44a618822295e0bf8783057e12ec52ac5510536215a4a5c7710d221baa4a1d00d08ae3faa49dc0130042024249bc35f2465240607691c48537225414d868d286d23f649689290b0122be346868a912703dc6ac488b927224f42c044418882217e25684a901fe0dfa405c35b06ae12a2344c18d06b61a242c047f392aa255c2c047ed929a253c2c047df9282250c2c047c1828e02423dec76301ee1be433e84ac8f770afc7d8429b8d9603b43ae876310861fe414d47b581ea0b5c0864753858a2aa2378c27d20a91bb62d98bc309722ee22d9c4c5097a2ed226ad0950716422223bc5cf223111d6817914085371284624843104b21a2a0edc441268106b637887530dd903be3a186b48093076c024841108ea1354024841103b611d43dd40b784862d12024c0b70092076c2b380ef0cbe177c33194250a3e1ed2077c1ad016e01240ed80ef047e11dc14d85b30cda10b461381db016e19b42b385650ec642ac9b29415097a3062077c0b703b619242b287bb053616cc336842d16962e7c5e18097173e18ec3b190ab03da50541698bb501de2dd23ddc1db016e01243dad4570f0f44fc55c42c38ec60dec1bf93412722005c671847d028603920d6c0b70092076c2b382c30cbe198ca1281ad0a3f42a498842c383b602dc02485670586147c14d85b30cda10b46228cc10f0e330c3da86af26ca130c65347b58586147c2b281db0c920a6c336842d016e012462285b319821e1c661875d0e9244c43a3856723d616940f681e7098612f41698ca7196211ec84b478783b619b42b385650c3a1a4c3c385a31d4a42ac1068219235a1d7ca1447878aca3c0c94f83972156499a28fc2c309ab076c05b804908ef515c92942c383b602dc02481ada8ae2e4a077c4bd187502de20f80b70092076c3b182c301de06f4124823d1bca49342ee8bd1031e06b430e9006835b3f542d18ea481df0b0c05b81db0ed603bc3c1817f047e11dc2ef829b0b66016c0d68c2d09aa153c42f8815102e0ad415b91bb17d5135627685010fb61abc60b41ad80b605fc3c1856d0ad618742838e2f0a9e308c42a885f10f22054398833124e60ad415b81e317d606b407a81051146506a23bc1db058603bc11f80b700921d8c56885dd08ee22bc588447782fe1e0c3b1861d0a0e153c42a885f10f220543988fa7066103be16180b70092076c324856709aa1e1c2ef829b0b66016c64f80ef199211dc3578cab097e4d9223bc049016e076c16187b50c92327c2b2875d0ec61d243a3851f150605f423b84b92262505465a447788ee152a28fc56706320544101850c88ef18ec3b1885710a620f441293b11c1a0dac1b68cbb196a146c28f80f7096232ac541843106be11da3dac4ed0a021f6c3578caa81df1dd428387bb0e961ed425c84bf150632d40778caa8f7718743ae863b10a62154412887928124ec470683b306da323c65d478783b6012405b82c3161e17747ea868d0d5a2c1c25f87870d522c423c3c7750a0e187439888ab0d7f216c3a544d598061e1c56342c3816e01240ed876309aa1afc0de82432352177459d82c3115e2d42161c17f0f06141c9cd82c306611afe26a817f0f0602dc0ed86490c761d8c3dd87bd0bbe0a6c2d98ba3012e1afc5e587c11a720dac1b69415177111de06884768f8313b428087db0d5e2eba35fc17f0f06141c2a7885f102a1afc19847bd83b602dc3dd864909aa05fc3c18545009218ec3b18ab12352025c0698d3909da43a455f862727d11eee5a78aa70f0f17742d9c2df03d9135605b804903b6192431d876316822e2c5cb85dd09aa4ec441288530b661d2c4578b988e971dd44a545b38ec612fc2d947038ec6342a05bc41f016d10e620c8b8a816f02dc02484390e06092411e8bd08e0710e405b8703047e427c15a82bf23762f32381c0b70ef601240ed86490c761d8c5e88703053630f4262878718961d2c27685010fb61abc61f4787898a1dec31d87630a0e1d2e2a48853104a4ec41b5836d282a3102381c049016e2b62287c243167513561b59290887302dc3bd804903b6192431d876316ae05fc59d8b59098a1544429882527620dac1b6941516b9034e1b5941524ed02de02481db0c9202dc06983b1049208f41dbc41917ed0ec62a290110832090c5c540d383b6192402480b7058e1dec3ae863b01a6092411e8bf7098a17541dc8c050c4e0ec4378889910b620b42a8854902ba05f427883fb14b22ff40d2c3b31f7d034e05b82c7213e02dc0ed86490092175426282c70ef62d045c580d31732189c1db8b8d0d2e140421c40d3898a1dec3ae863b0d261bc444c885b105a1ed42a493b1148e140c279836d171a2e446868b8e816f01240ed8649016e034c11f81a508220fc423ac5df053619b21f8c4191609069626281db01a6))) (q (q (ReplayFast.packedGroup 6 0x10e42988501012a15243618853171e20944208e0d172114c61638b110a060972026c89304760a64323864500921d8c298804d16ae23f45208505200a0ad415f8b5303da03d49ea8663020a099c80480aa809b191c32287630a9a0ad416291f327aa0ab458b893d148e01342c092ab26f6045c5be454d8d2e1dec2a6855d1486291c36286eb1132216c28093828abb1a5c3bd85050ce24da22a6c6970c8e19143b180f505a6013415782ad162e09642a688c70b0219fc95583232349153634b877b01a24da442b87ef051514c6298906516ad14c616385310a9a1572338caef10ae1e4c5b5455d947e090c523454d8d2e1dec068936910ae1fbc44a81ad03a60a32298ca29155e2a9c2829378858f0b1c1628aae85332eac262864916b62e345cd82c5063e2e3211dc8930c8e19143828349059e06d411d8bc3175e12fc5a78abd06920b3c5bc819f00b62ebc1a38299149e4cac95d8bcb0d6a080c34c86708533016c1678b79175e0ad40be850501a20a641898b8704b62f4c3d887ef050e0dde0e88e6e8533016c5d78bcb0d6a1a6487d423b86920b3c44987050c9218ec1bb823b26564aec14c84c116962e7c55c8b7516c22f145c183370a761b140cf87710a990a6611d88930692191495d820326561ad42ae87050c8e0b3c0da86708477224c1bb87050692191c16781b5068e192431d84c3059e0ad411d8a4b147e28a45218a410ef6067c36286970dd622443fa945f053a29140ad831301ae294211dc2cf056a1f7c5b08b3b16b22aa45a985350ef64da40be8337012e067c362885710a6035c3fc87dd10c614c414c823b05ce2d523efc2cf056a1a5c06887df062622bc5a58ab916ea2e0c0cf88352646517a457c6970ef64da49bd8857022e22548d18b688fbf1a5c15a86b50fbe2d2c55c8b75033e43ea3efc77b26d214147d4437786920b3c382863b17562d145598b6f16b614d43bd8337033e1b141bb932b25762ec45bf854d8e124f921bbcb4506920b3c5b787051566067c3248b9b012e012432386450fbe0ad41a38a49098a05f45b786c5168a0cdc3bd853516b61d7431d8763162a2ec41898b7f022e0ddc12d945f05d238c45d487f50a9a2e9c44884ed088e1bac9c488ae91270fcc5a68bc717822eb45748b95178e2eb42608b63058a224a580c50320092bbe162900495d313043bd83490e0a0ad41678abb16ee2d8c0cf86c50d2e1bac44c889110b61fd49b4945f149a4aec5c24ae58a32516a4a5c5710aee193a49bcb8b076a2e4205bc0b715651106220936e9263192485c4893975a14048024841888e37da3f3cb3d16da2dcc20a8e0c8f330c948d240b7816e2e32094c12904091cc69e887988e5305bc05446ef926224bc9b7468f8d1a1f6a338d145216643ec0df8fae8a630c4c5b344a18ee22f921f9c7630ca214c440f84330a620fcc32880490ec63c2c2e78af5094222949ac8fb9165a185c77f9295074212f491e8b0108f64d02250c0490ca214c457a8f0b0b9e2bbc2618363126d0fce2988651103e1d8c1f9843385be1ed437f810d0b6a106e07981bb03c50fce298903507e6106c070810f0a6219c478583f3083603842508425056a10cc7dc852701c24ca49748939127a1f9a219c6930865128625d9391160110ce3bf868f1132216c2838db6883714c481a85310ce23c140be84251e1610cc6dd88570efe106c8dd853123e6252a219c531098a19c220dc5310ca2207c1698b510d8a0ad4782867102fa1dfc6dd8857112a173c37743f38a6219c457783f30e5240d42988651103e224c58084b5084a0b7c20d8f050f6a2d4436580ed0866128442088530e6110ce21884331bee2e2220dc4b50efe14c4328881f0ed61da40be850526d203444298855104a1ebc20d80a300fa22dc0f1811125a22b9220dc093013a106c59547298a6219c4394903495cb1dac3ae876926aa06ec02780f3014605e4082807d0222033c09b494b912a14c45a886c50ca2207c3b5875d0ed21bbc2e381eb26aa06ec3aac0f302191ca62988aef1e1613043bf869708461d5444c87290a623c2c34791ba8eab216c398c5011b6d1ca65a891f323451a3e328881f056a0b4c37586c516a10fce2988aef0ce2194440f8fb90d1e224c58084250ce2140c25a8db710aa208c42988250ca20fcc59586570126106a347c531206a14c45778fb91e161a3c2608503084636dc42b8855112a21e439491bb23e51a3e26085030ca2207c15a82d316a21b144a5889910b6108c6db45318e0a2b943aa854506920b7415a863b15d20b3c452877908422cd49ac855716121a3c36284ed08521a4c30b8bcd0a6220fc39847558e0a2c3c572834905ba2ba43aa80e1179e12ec9c88b18979f0d2416e8ae9059e2cd43628b0f0d1e4cac58486930eaa109429a877925762b9415a863b04ba1bac279889117e251945e74b0f8e0a2c3a174c25b10ae214c3fc880105d12c3e1a482dd068e0ad45748755161e0b3c59a868f17d62c241898425098a05f43bc85510ef2215c42987f9112a20047d885d1154e2ab408b825b05d3517c11882e897d71a4c2858d0495cb1c141a482dd0ca201245748afb15ca0d8c26185cf126d2f960be8b1496572cac5c54be18b8e1be21f9c09d014601f430b83f297a7045c9974bcf848a2cfa3e8c76b0ed2028c0458145010e1f425e6cab1048a) (ReplayFast.packedGroup 6 0x111e290945a8323142c0c88447100e08743d98de6888f064495c872e858f0b1c02644338a6a3ff442443f3a73a0aca1d8c50b1a3e38a2163d149041a42ea158c6030405099e10d823b842240da0d2c509116d035e2a486eb09da1a3a05bc51b025d013602683f3016e178c38140d38a4e1e9205bc3f30c8e1924322804d00921d8c0d080d728ae1e1c1d880d3016e076c35285310dfa1be425c82d70cc60b1c0da844681a701340d083f30c920124322864701ae515c3c383b10c7612fc11d82b101a64af40d240d38c761d8c5578aa71562034c0bf878304cd0ac6323876301ea4e14158867f273a198c37d423b809201341f9864705ae06d40d0864501ae192431d83b1097e10cc23a81a58a6208ec0d2824302fe1e0c3658b430aa24bfc48044758f7a198c2234433809a06841f984bf0c920ec415a8aaf02fe10ca220cb3b04862d5a163c6470c9218ec3b188ef11e62aac16384411569111e85281bf21e910ce8018aae81af035c44543f3809a1d8c0d08433103d0b0e20c836d04cf1bbc2a840ed8b6a17a2026c3f3009218ec3b1804d05862d3c5e3895512ae19249b78ba303b62ee407691a904ce2de4a2b8bc3097210e2133d36f0ec603d416982ef27aa0414331826701c6513405440ed858601343b1804912aa0fcc5e3895726de076c5dc86491746191c5a7863b06921c1415a82cf157a2de40da819f0d9603b4a2387fb108a20b42f5837b06da47149d883a521d90b0e02683f30c760b0c22388a526b2155c28a945708222d3440f8b9517922ef419b877d0a6e1c1c150842916ee2e8436288671c19111e161804d00921d8c23a86450c8e1534223868b05421e4c2e38663015205bc04d80990f32041c4a6894f28351e6634587630c8a191c22386490c761dec11d817f0f321b0c3d490b91f811ea616282bf16a51e660bf877b173a2dc420c86c5057e3f023c9c6470c920dec31d82ef0f262d2c5ba8b9f176a025c2d9841118751e4e323864906f618ec3bd8793047605fc2d984110aa2214c41292e9057e2db459e8097265908ee5c5841904751e4e3248b8f173a2dc420c82bf25d11bbe41593b08d17191c324876303b603dc40584af26de19c600c837e8abb06240f3454d88ea191c32282c3009a01243b18787088e15343238645009a01243b181db1016035c49c936e87630ec480c454d858614c402486490c8e0dec2f585b30c9215342ae82c505922aa22d9c0ab25c60e3a2aec41125d115365c58aaf06da175484a81d11da114c65c78ab504862d1a23ac2c3009a0fcc0248763169a2f0440f8b9515ea13141778b7708ea2edc07b941726522ef45268b6309ea2bba23ac4c512a6254431d843917421934325809d0b0229840544439812e106461d42a181ea0a82161c04d06920ad416782c3114a4d642ab84ed0a2a515c20883f3009218ec5a68b7716c62f245968bbd08521b1488087710e0e2e8441f872c858701340248763058619143238439088f13142d981db0fd910e616186470c921914382804906920b3c026863b0ec617ac0848aab11de23cc163858103b62ad2163cab9154e2ac480c908085870fcc5e084c507e61c1455d804915f6042623a81dd22810136084804d07e6515c5e34109809a515c08442ad817e51e214cce23058509960bd834284772d045c58b8f21022daa084c04d07e601243b587690ec62eb4084881f172a2bd45d684c312a625445b1905f0d2e08ec526836306be48dc35a86b7278215c42bb842925a908ee34b877d02f60d0c40888950dd61b140f682d316ed04261f980490e0a2bec55d84c308ee11d2026c893047601345e18baf097e012432286470fe646a41328a4f172e255c4aa805b021249f4580854d27ee4ba2132c76300b62e5c3c1817f0a0a4da442a90050f5e0ad493e8bd327aa09945c3404d8476224c14c84c30099069659e8243155505660c481e281af035c2c08dcd1249035e493824311e50136449823b0532191c324864500921d7431d8763009a2d2c4a6894f173e1fb45b08b930f0e0cdc29d86970efa0b1406b8a4b02122dd436286eb1132224444d8845105a1fd4431881502b224c47069409034a2eea0acc6c516c22e4c162877d0d6a2f141a1870702b624045dd8d53176a0964223868a81af0b143be869702f60d0c40888950dd606b436285c705de2dd2026c89304760a643238645009201340ac8b5712522cec49688fd02fe090c554810916a61b1415682bf01ae2d9a156cb530092191432388fd16761dec32489310a02152452b885316ba2094420912882131dac3b4876301ea0b4c1578109162e099c06f88b115f10566026889304760a6432386490c8a01243b182c7056a0b148f982ad27aa2d0449e8b8b04b21a242c0826516fa05646fb8b9109de382c20a914282b32df434b8b990a061c249a3815923e10b1e163889304760a6434b804d0ef61924024843902fe2c04298854d1262154442b8853112a209437587a90d8a1bbc5b888410fcd1536324831f174914c6449864900921d8c07a82d3055e07b4a1086632172470a21cc6970c922e2c21c8b6b0d8a105404a44399272191c322893d0b0219243b180f505a60abc344867f04ca1e646fb83bf126e46f2163c8930476013416382990c9210e40bf901d200510e6163877b0c8e19243228049168224e449e8b8b0b02)) (q (ReplayFast.packedGroup 6 0x231e5498a9914ee2a8429c8c6e826b05ec1328c51026922c615d88af9902035c53a488b8c761e2444982ef111630ba449ca5914f610e453a488b85de1284640485782f6318413245b38b6633023e0cbff1962326c04b87c0908315f413747e9a5d21fa442047d18ed61d743b487d08f331dac3ae87690f3121261868326908f1a64757484199e24ba466243b9997e0ee4663483fa4764a741c49260906733c466087e9848e309a3eecc69048e2f623e8c1ed03ce0b4c3cc47c1993630ec63d47a999ca091c6584789996e29f42508c408bef334c6738c3b190d16ce6018cb5193e10e463f406b80da01ac0bc44a3a5b638ac1d58fa4884b1dac3b482b128724c120b1c0c705e609aa028c05106fd051e361836d02c6128a04ac095028e013419f924d084a494c2fb80a90136207c3238649009217ac67785b28bef0cfc40f8661098a17da2a8c06d0f81051e21281468a9b405c2e78efe884b02540268049084a515c57d8551015210a414c8aed0a9a15bc2de91b704cd15460508556884b013402480ab014610b404c855084973c7c72f4147828e012404a865115f6013412582410c764ea440f8ad1159a10941a482cf098a0ad45618edf0422086ca1e8b25208117de02693650c0640fa2a8caed0a1a14c6301820485d3071c8188211203d051e0a38095009a398402680950bee207c1a38349059e012457d877b098a14c42b785bd0c9a46dc133863126560c4c0848acf0f1228e45718af315fe05f408b82e90aa114c604a881f068e012457d854d0a620d5c30c864f06fe15ec2fc800b002a026c3e88603009a02442864619813a100c05445f7965e08f46124531809a012429891b70bed153602680490a9a192c04e91b70152100c2fbc63304cd1536327837b0a63180c2fc8267a582083410d9147226e0e5c74441478092025432385eb009a099c0a3924c87e32cc425c8b2884cf099c0a3c147068e01243b194150c8e19241ab837f0016005400c809b221a14c20a3c6490c8e0dec32291b7028d0bbe3bd817d14a9051e02680490b66198428692e3028d099e3228649009a494c26282670a9a1914177804c876f01dc0bc42ef8cc24d92133d25307e208f41db4147a582083410d9428812b01240a3809515ea07b415a804d04ce08fc12682ef0c7630ac5f487a90efa1b14208842918160a6460d84bd187624040ae9205108d0a663b1941505324d6214dccb50986328a133c2670092051c57a8705009a2bb414d86190bee451c10690b685370254024814715ea1d8c17787a908521c146008cc5053612f49ac8cb3282a0a662de82988f531dac3ae87690152079c04d8799a6aa06ea14dc705028e012404a8af505de31f431d84110852327404b8c3b19661ea414d4413a82a131425c8ce8812b013404a824d028e1c1483182a1009a093411f814718562fa415f84c525d20c7c20893c918150256150809481af05f49dd4095812a1c1406b8c02858f31041548ca281af02540a38705009a18ec6008bff17c62f4415d86191dd502561508705028e01341209063012a035a133c603236d035e0a3804d04821c146638c7d198a416c15d80d7013a02a426284110771035e0a3804d04821c1482d8f1500922cb463e879901ee0a6c2bb860308261acc99482c7065a099a04ac04d0482051c38290630e0a051c0268241198a31f436289d513a601243b1905b0576035c3ee829b0fd202740ed80a9098a32a420880948fbb03dc3ae87630bf2104c9a09391282e11f46fd87468f53013430185f9207d0a6e3b1864f0b7a505206bc705028e01341208cc520b60aec362877b13aa274c0248cb309761e643f4809d15ea0a6c054885703ce10440ce8aed288e4b7c06b47998e0a051c0268241198a32cc25d863b08723272209c5f90c0615dc3828147198a01340248ca90d6e1a5c1638211043641120a3d457028d0aa62608094828f0a8415484130cc6198432291b70c8e01343b5875d0ed2079c2868799037602840798179028a051c3a644138c8a1924382804d0ed61d743b4876310664bd43ee84130c92013411f870285530aa420fc1ed0cc61fb2154c645236e1c1402680490eba1da41698637083e09a415487a8900f30245f38c3b18311ea605480ab02d2026c04c830b061a0cb46d9826f011615f4013441f8c8a012431b82d3236e191c382804d0ed61da419292b524ae201c3228649009218dc02687a90fba104e20f841318110ede1db8bfe8f5319143248705009a1dac3ae87690ec608fc3d481ed25ea198c38187dc8f530124169804d047e19148db86490e0a1d743b4883f04d218dc381851f0553198c3d48121061a143405081e7055250aa41fc04905a6013411f8645236e191c32487050ed61da419286370e064ad428f9257100f198c0f387990376022c04380f3150e201c99e482b84364482403c76b0ed202840bc87f3828202423f6c0a90fcf05bc08647df84e20aca3eed4250a3d1ef626284a08f5301343b5875d0ed2079c9aa87988cfb123c24b867d0d651e961ad835509191e6628681e7285a06ea344c689092509a6012802304d24dba3c9c41315151e1e32286368e07107c2098c9a8df7274420a89c08ddf0e8c70e468f804a0304681454da14a08641068f9b0ebe44e229bcdef20e114c6324876b0ed21d8c9b7863919fe2be223ac52528b5) (q (ReplayFast.packedGroup 6 0x1cc0bc433386661b1415d825b10d61ff4404815f9aa6057c17649378a361d1a44ecf7b286a22741f583e7243924c63bb8e0b27721cba3e8c51b0fa10eb628983ac924f355c0d649019aae41aa434c18b0451200e12d88691006512a0d5c04b035507be40081ee91e7185c39747938efa1e4a2a3c54d0a8d231e08c8856854b07b415281e6916318b42c0425582fe1e0c12a48af8ed61da4326938f037503a63c180e891270c9c115488b8d8a0afc34448898efa476a43bc77b0832471a420c419283d20ce3498b0286f30de402c47e98716496a3eec0c109191f463ae8bbe8f83045c3db47a9871233423c9c77119851e262cf862e8ecb027421480a6894301dc250464f8aea15ec32747038efa0d0a371c53920d119fe33f826e8813027420446898efa4c2232bc09b00b1193602987988c3348c4778838b24a917de80b8ef48b67501c857454d8a9a0e7c1d58eaa8a9b47741d08eb28a8f47e48ec83a31d6112863018208883f21942174401870a3d2c77143739dc648841d1928085374d6421742998b7a0dea07ec09b01fa016214bc565118d095e33f8688827f062c11640938126095c09f84110152026c04e829a827f025404982570bf2183415087050ed61da431d8763027e01f404784a10c9a027430c80a9282a10a4a558401083e07b40f380cf25b20ad40ce8111052e1fa49748372852f21dc371877b05320a5c76f8a74852f05f414b44a18c9e240449b413f8126095c0518fd301362bd43e84093827e1044054809d0126026c14d44138efe06921b9c77d026a1f7214cc1a5150104fe0498763027e505430c82990cad04fe04987050ec624c41b9809d015210a409f8401880220cc20984b9183a091c65a4401898a12f43d48c1887730d043b28a1c868313142d9413f86e602740548429080224c404a813f01120234047809305421dac3b4841f01760d0457a8d010ada4b0c013810d03c201621a0c0cf00fa1c143b5875d0ed218ec6c5885d25c6120424381e703da23cc271819d25b204441dc83410fd10ee61dc88b0883f02240468107083e2bd4680856d2585107e08380f30fa10dce4988095027e0234047807d01261c143b5876912020dcc079809b020e04340548179019e0ad421781111b164d644528515090e217420f84a1124e04d43bb878119ed128642e877d097a1284123854d0c2e307a250c1351529107e20f84bd193e33145418cbb1322332220fccaf14fa325c65b899119650dce049829b92021f4209fc0a30126027404a809b0fa21dac3ae87691ac6193c301822c81271c1404a86490c8e515c20f82b50126104405480ab0cda05bc04d809900a201f40478373274a041c38180cf027e0e14403925c827f05fc3c183850a8e13143c9826518a204fa049c41f056a515c32482a1012a18ec14d8889011a02241b989310942024c6738c87184e28746698a1b0f82025c1b681070bee0ff425a882919ba1fe406e941b288e51340ce805881270dcc044808f00fa107c15a94570ed61da43be80930f82041c0678807013605e408884bd0f11201e25e85b313fe130ca0d8cd681270dcc047807d083e0ad4a2b864905421dac3b4863b0f82041c0678093013605e40888789026a2a2452d908114ed1e2609a8a9281270a84324945706e61f0408386450f321e24044808d0eba18ec04981690142201c9bb818b044208241638308894322241b9808f00fa0a6c20f82b528ae0a843b587690f06128497487650f82041c067885b1082026c0bc8111026a12e454b48418c920224047884090b712e450248418f0605fca0d88171022204c421885b0a9e4d746418ccb27b233623e0c16f01e61e263e080a88ecb12e450345b3897a2802250c2b5213d0b1e05f88408537515c32482a10e0a18ec1b9829b198232d425c85b285370dcca2b864905421c1431d829b058d0dce32386490ec6505402880a90cc642aa14dc88901120234a2b864905421c1431d894f098a254c9618107021a033c15a863b0e0a19244a789310ef60224047807d0ed61da44a9829b002e026c02c900902f20784088888b26de0dcc2d2848711e61e243b28893094205f465082c318090dce1b986af115d222e324875d11161a9c9af87db016f0c5c05b429b856a191432386490e0a0a6c2ef87d092a7271c4cd89bf08722582444c0a30156026c3e0c6630fa10bbe25c8cb4853718ec14d82c78f8212f4658429b8c76253c2c0941b05364f4c163429b89760a6a163c77b0c76222436282c705de224a4a7c9c9133a27044b184bd087124de2df81e68fd30ad43f449318b7a18641bd46578b7a18640288656925b166457a492794be091c5514877998a330465a8a8318fe1dfc0be88768fbb1f7454e46e3997e173c37149018ed61d743b48d6315ea231e2b3864e8ecb312c6228a650ee21d9245bc77719e922c66628cc919822a0c3bf87658a0e22da1a0c3b90efa1d9415f82c5068230c461b83b114c51d969748135118d0ee648087650d260ee415d88b118f51d966618a850eca32f23eec24714b50ee61dc890125d21f721dcc3b90efa4ba446382651022225437594370d8a32121dcc3b90b9e06b444c889110b61fd449387891b7605f4a238a74924f32c4a238c7a92033114621876514c923f60688fe684af1dac3ae87690ec64bd412b484190825132479c6af0fb5) (ReplayFast.packedGroup 6 0x15ec2b6862e81ab15e42b5862e819715bc2b385e480cf0b14349828a80cb4dbc333402b88ce34740e38045167e07ec6d08d470056374459e8d990bea1fac065820b19f20cec19783391ade51bc1158591000a00bc0a5811b032e0354193806700ca1efc2d785ad0e4a1f4c3e5861f03ee069c32a82e70526096c4358a5317a205ec3d54b3f80fa360a59ecb3d1a8e0ceca4f8dbf00560f646e84b3d9af636a234ec02f00bd032e0658d891b05032e0158dd106760cf46cc87eb04222cfc59e80cb167647d412d8da0819736a419e8b3d06762cfc6ae80cb1b42096c59d40cb8ec20cec19e8339019652446e28dd7064a0c8c23187470a4e2d12015c4671b52250c6cc87eb1a3a01140e3869d0416089c6a3802b035235ba34ecda91286366434e820d1add1a766d489430fd61a746eb8d6f17f651ba5fec3ff07852fee19d833d167647d46f149438446361a08dcd9908ce1fac0df811a8fd7119c1188d988e571cac809923508c24a1a395c94308da116c916430181ea0cf418046ad81ea0cf436e83018ede0acc18088868bab190c840455f898a1dec2ea82c1033e3ec47e0889102b6502a2adc17701510bae29e854305d6156c2af81e5075234d22adc42f1be910f62a0854317e10bae2ad843d1b9200fc175855f8ab610f49d28dc8887b10f469a455b883a3542234c231035110f62a0854307460e2c0f28bf11bc10bb601e94ae85d71da45c386668167108c0594289a4b6117c92841f98ce610f20d4c0610235057e09380cc8237046c2ad8559035207e208dc19701aa1efc2af87d303f103566fc819680730aec12d86c50e121dc4349815f0fd622444508835051241ac374872d0e5611a42c286ad100a512c17682eb023608542ea8039032e1f1c99a80d48d5b1a4c384825b0576057c3f58835019e1fe46a980e7020d057e3fa880102bd1a9635686a50b01055e047815697eb4dbc3354bf382fa50fa5f8c5b906f52fb62bb86b880eb01d41e147038e5a4fb43814beb85ba0d125f4c5a306c52f969f8834296e32dc42c04be382d213aa5e7c71509d52f3609693ca8e331c6438e8580808301041b446d58b6e1b542c04bc98bfa18cc5b7926a97831b449a047318b2e35fa059c77f0a9d02c60bf8dd2815f02c405780b30e612efe19e86d30edd2ede02b8bb6977b17742ec85808093012495f4bb1a54a06ea5d0cba1050a09ec7e3481ba24a44b41cb8e7c89ab2ec440d84d4976f17141bf4bb19cba393c1c48e50975b1b642574ba985f24ff25d0cfb504fa412a5cdc56f0ace17aa5cac5951b252e2674b8e91070e3a3a342c69122791a0634286810edd12c636a876f0d0a12c25c3c5a125992b462d08ad1259919ee2dd81b88cf319ec33c876e970b1c5c1864b7f8b3217925bec62b0cd91b3e36786cd0b012dde3159460916318944584b7385ae22e25b8c01f07892dbe21593c896db1a8c37c41c588ce35dc0e28dfe96d31b44257429986f60a642e0c5c10edd2ce66b185e48fe31fc459c4155a67a05523f4d2370fd23bda59cc05b16461a6459c47a3892e1e8c24748678e12219c3f24b678e12219a57ccaf9247d19c62ba867096a312d44fc4b4d8d8612f48e24b358aca15bc3184809831a03c407a8808965b01041b24b2b8eba199a594c75d0c7a199a080c1011ae64bb458890a296431d6c37c48858bba1764388463d8bb6177c3884161876a18f43b9861709f61c1c32e8885103a20b4268816107f528ce5158a39048e28ca58cd297072e496a58bc77f0eea331a48dca7f198613fc65c4909923624222c4c5970b111e4e3bd8792925b197c49647e58c864ec201bc591006d11763f2845c962b1c547df41db8daa076a588c5c5269918063008e8a961f0c64a1146418a761902584c5991fe9100e2018cee8b6b197c2da43cd9f1e0f2e1e683dd07c60f2c7b94b03a4623e841e99270879b2c0c1e683df24392c0e7bf83c71f2d2c0645a8fe508da115c8074afb8b3218ca26ec07909ba04ba57cd28b08c2406a57ac243049e3052579c66301552bbe33080aa95db32c425e8cc0951b2a342618a9e95d316fc0da4ad1801a1e3a48dc91b0486093c612490992122c2a564c77f1e36153a08acac9042a0452564cf2d042e40f2561d39302192aee2de92fc954705fc0be8a32953b0e8c1c59264952f3d34887933e952b2b2c5838247164129de122824f12c1163e16482c116d516262c78589216d298e2c585910b2e48f2530c5bf036d295e33986751d291a860078d8083af19cc35041cd839a3acc72681c51ccd07360eb9077039a40920ebc1c303ae435252ac23f1591294625e84c313d525d628487b782fa1eda2dac5b50b3217a248dccbf048a2ffa484cb2f048e2b3247bc8f71212275412289629213093c121897491ef246c47b82471211293639489930152219402848b3808a22ca1f8c3f1097a13145934a498a4215524abc9571cfa3a1c1cd8e8292af3cac1d48956948f291c91a924108b248b2523ca4708ae11ac9464a47a532117c9434a45a56e086c7ce8219256d2906286804c8f8305f43e0488b82f6222a226d43308992816008801f0121217e3b185bd10be0a623dcc11909ea1ee24e3ce211efa0e2c7c44957873a44b2094d37302524d4a4a9d4170a5d0eb61d68264929f1fbc41a480984de15f496147fd8ed61da430182090942)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdfa003c3e307b2001c0068009001e4b342ce9177231a52e48c1400f87d60f641f1800f000e0034004802d08aa00cc067807d259a168c075807b01f652e48c7918920a2336c08a80ac81f711540c29173209a33443728673043e2e52075c03322fe03ec82740ad8dca19cc5ca402da59a00b423d9171230e52e48be402d82be462a004c1f9005a003c004847b000e003422a8181043e0a1407587bf0f8a21b4056889703ad02b61a785a9072602b48c841f9a0aa0e5472441d7a59e464a056c58d0ce618440eb402d801e0024242919b072a3a7a004c3eb1d320fac0fc4007801e0f8c1ec83eb005a15bc003800908f646048c5919704260d8a004c02d0ade0f647eb800922fa02b48b8821386a64b4a056c0071fae00241ca91908013001c0048213008e003c22a83eb232e415424280ad2335084e0049173005a0fac1ec800f0012084ca5f83608427159c2b78185259a002c1bf83ff22fd0026003802d0ace15bc00783d907d60024966800b072a06141bf83ff230212148c24185a2ea12148bc4009800e02d4016800f08aa00cc1ec867304260d84827904d0c1240cc0c2806100110d862b3856f259a413c1a9c00b07fe0dfa004c353008e126c004883b0875001e00783eb005a159c74c847b090a3a5400392cc805b003c1f5802d06c23a6423d8e9486c300b4007836108f646441f583d907c611a48be83c307fe0e548b8436187d60f641f1802d08d246041e183ff06c10d8e1ca9174805b0f8c1ec83eb005a46048c583c307fe3a641b0d17503f30e548cb402d801e121405a8455019e0f8c016905119b638e2016c00f08aa121401692cd000e07e41ec8361297e46145fe917886c3413c5fe904c83f3011c0fc80ad072a41520fcc395233500b61f183d90b4616740169185231e4684a5c91790726466a016c00f0b3a0f8c1ec83eb005a11a40fc847b233a465c1c9815e83f316748be919329720d8a0afd181297245d2016c355001e0d842b6802d004e010c2ce845507c60f64056904f20a252e41ee40ad816a0d4c0198181050a03ac71e94a70f7d00b6007859d0b46159422a803307b20fac01680ad22fe45f4827918301f74614339821f0dca0a145ca40ad802e02b406783c50992057c07d838107ba07e48cd91a1072645e21eed05920aa0e4c82641f981d61efc41881f923260d8e8c8839322e100b623d8445078a4602007c02d001e0d92109c2851c7100b6231821307ba033c306807d26a20d8c5f48365005a46441d59192842711bc23f83dd07b20fac269821326a20eac8c1446f87ba0fac8cb83ab26a24672231c47f07b20fac23784d32322118c5f4919a89a745fc109919688df11fc1ec83eb08de116c26984e904262fa48c244e997d2467a269cbe9232911fe2b4836288d3462c8bd8d8f230d0f761ec83eb030d084e2698450830f0d8c1b285671d323a4c00681871b1e3a520f9c27b050a3f120f7cfdf04f245720e2c6d316e506a628986c726ea18343d681ef0455068e27f8bdc8337159c5f641838a9a217201bc3cf07aa48d201ac76b08ce36b401a8e030bea35dc2c880371a9a35ec6ce8215030637f40cd93591bfe071433382310ca6001461285070c3d066e01b8d4d07ba4e940154183806e35346d68151181900de01a8e031aee119c19d81bf006e1efc3e98c011b3a527c1ec8dec806b35dc6d6846706760ce40c18741064a089c0df8d4d006a11a40228d2e830738145a285951b5a250c6ce847f06760ce40c18dfd0e8a0ca41928d4d041601840cd41839c0a2d142ca8dad12863674233818306760cf427693590352084c2748b6116aa24ac5a984f103e6068c0cf8b5f032a4e243df94031b4913a66058dac842736b40d484ed26b2250c6ce83dd005616843b0816b16762f6410984f11a9a2f5c5e484e8835336b44a18d9d07ba00ac233820b044e353401a83d707c208c40df81a91bda37cc0258a531bb911fe6d6846706760ce40988327181e4d646fe847f1c06250c3a08d9d1aee38145a282310a122f6223fcc0f1bfa4d6419c8dad067604c419383dd0056119c3b0860d0e8e168c6098d4d1af6367411883d51bda142427e93a708fe3082609cc0f07d637f22fac33b0bea17cc6ce949f1bd9303e0988c0d1b052d1619d833d1689303619c833b1b5a0c9c3a18e050e8a380c2c6832304161c941ee802b08ce35ec6ce8d770bea06fc11880050c3e194c9d28dfe9817250c1068d9c88d3082c233894308d23672603cc0928dd094e118825287bb0f74701946f180e35346d68c0986760ce41138d84980f36b41ee8e0306760ce41f38dfd029e51da34ac2310d2930061188d9497f71bdc0f143dd82e21d9ca378bfb095a0f741e88df31bda34bc1d1838b1bfe32446ee4bfb81820fa41e883e51a9a37b46fe84d308fa365c2bb8450968b0a1413d8d5f23ea369259fc5710ad217aa59ec54128192ca62b4862e832720b40c94ad1892e363c24944e5824e11142724a5387fe2b42479c467038e341a435c4f1076a153c63384d08fd72cd498547ab8ee623ca3cfc73b16511956574934f0cd5085e10b9112876f080403983b68bcf178c33645af8af615b431b45ad8aea15b42f2432f823604fa145cba122da09e47f6428988ae11ac7cf419b806a066c3cf808483f750c45e3861d19ed07de144920a834f15d42b685e68237) (ReplayFast.packedGroup 6 0xd6420489c1083209cc4698b15139a0ed4934921306df149c1af89c484e707cc4e8835706b210244e0841912c6025c321883b0a6a108c4ee83370afa009400d83550ae60d6c0be85090a96214c41283fd1c1a0db44e689c9179a24ac28d8479287609cc4e28111037626741af879721ba0a4c8b141f38846277421a89cd06ae0d6421b86490846277421a89cd12c60d5c1ac8411085a10a44ea89c10c7e025c1da8e0d104e2094411887b07de07cc46984fd06de220c306875107da19741af8389138a148492241f38c92108c4ee8435139a258c2b585790a4a4d240f989b10c664b1c190861c87df108c4ee8435139a183c1f784f71ebe2712324c42313ba258c03e860f08ea023c3ea89d48c1f108c4ee8435139a234c27e83ef8846277421a89cd06ae0d641f78437881229244e0860f13890fbe21189dd086a27344b184110852270470683b5104e208c1f7835f086e14844e2461d86aa0d641eb83e723a511e61ac835b179d07f622a84ed06b20d6c34687350e8611e427580cf03f9108e21188d30df61b74324861d0dca14744e2869913011b9637283570f56270420688a88f57273437d884712c51b763d589d10846234c27684f30db91bee3d5835706b2104420486fa9153185c4ea46498f5627443ba864923aa22f2423d3bf11791876372860d03e61b9421188d3011e187449e449d893a133a372c84713aa1eac45484110df60d5c1ac86e4917b1eac4e8883b0e9522a63d589d10a0e1dd4324883b112f4c9c2a448478e4a194406a88970846234c2be856b06aa0d644c093932652271435c8846912f258c21188d3011e1f56120893c8f57108c4698519139a1eac29189c50faa101c4e0860f876a183a3eac42311a61eac291872513aa035430b89c50e4a15f42b5835506b61ae452347ab8e4a1554a2d89d501aa185c21188d30a32273427d835924f20ed421489c08c930d641ad87090fa9108e392842301aa515c392842301aa0d5c20687aa88470d5c32487ab084610344ea47ab93a205f43ba851312c60d641ad89c10df6153c4298855104a1ebc43c8e0d281227345e6941d1361108e32489d102fa1dd428981310e4a258c1aa835706b20d6c31f8617084602cc564885510f21cbc4d88bcd0a5e497c1c492388c931eaca2b89d4880f0d5c1ac8649084e101a3d5c35706b21eac4e0842908111eae4b186170c7e1dcc289835506b20d6c4c88417139a2f344d887ab115622a441688810fca19741c4839324691446288894311d5183e4e0835506ae0d641ad8896886f0d541ab8359243249141c58eda886b145c495436f917a0d2c1aa835706b20d6c0f985210a2e27144e6835f076a481c90e92151ee60dc41b7860f0c2a10d421b808100fe4c3a4a9c9c517a626020f9c35506b222720f7c1f303dd252675b8e8d04f6393249ac35906b6046408b8949179a24d2263c4c70a91250e51084f5142924ae1ac835b1e0d144628884ff0a162832288c8e109e62372281c5030a22142c4f9450391ae140c4704883a77a5044441489786be481c1b694bd1391202e1ab880a8dbb1b744e6483b86b6131425c89d91782272228cc5190db91e9635587a490171af4361941513911f564d88707179a27323e6c6d110151d4e1ab835b29791d061ad84bf098612d450e8bc114011b9632484068dbb048c62c46c78aca15c42ec80648d530b5c08546a38ea62af2329cf091e6d18462fd8b3109862c7a2fdc4c5097e2c8a2fcc4c5097e32aa26fc4df025e0c8499845f58e721dba2d4c9530a651626334866b0b724df22c2c3152719157e215866c8a9b1cec309450f859e4db2274c6c50abd135e28688ee89a728c451e8039145d12160be84f51d4d11fe04e842b014d087e30382f90411084e10f821707a611fc0df821288ff3cf40e98f1c88f7092428740eb974203aa234c46915b111be48c88f5048e241a234cae3048e2b02231c5f90bf61dba222c565294910ee80a8fbd04f63f421f1c6d3289d0f762b394a2878b2ea43b7436382461c8a1b0c8250fc90d4e531858921161614844434f8d461aa42c042c195ea2fe41228ca88517088ca13421f843e409c0e49088843f074c0df90e2842f085c0e981bf21e5085e85081c92051084e0e48f3480eb027403a41f9812a19aa0ebc62b0455061e04e86490856102a0b0c41702c106161608c2e82bf03d48214115809a199a07dc6dd1d3503ae145908c815b473c10b8f6280672bdc30f400f85a6521a003c00707d200cc860800f07c6458c1ec91611d1e01141cb80ad22be4a8c88340ad8392300411887d50f9a3382019c00f07b20fa4003916107c6458c019915f072e3a3a019c3ff176d00b62ee86ce801f0fa4003916b07c6458c1ec9161001e00b48af83ff1eae00541e0402d87d2001c0169166801f001c1f483e322c60fac8b4916707b2458426b84d9001e0ffc019400f87d2001c6d1802b22ce003c019d15f005b0e54747400f9ac60a647ab805101fe05e2004c5710ad21792003c3eb001e001c0168b2c800f0fac1ec8007001e00cc00483951fa100ce0c38e2d005b0d9c243859d2339003e004800707b20fac0078187005a121c1c99196805b0e4c7e8400f872e002600383e307b20fac01680330012462c0078fcc80673f240079174805b46047e5800f890e2cb2004d4b907fe4b34005800d2932)) (q (ReplayFast.packedGroup 6 0x281c9c289a106aa0d5c0d080d3056e10268a68387229d0ff61ab835b06960fbc13f83f5a29e126c8a843ef86ae0d6c829849b20990d2e1ab835b1f9e126c7e4431986960c643a98984863315f4012831904de12f402d83b185ae1b4c37e431986ee0d5c1ac8387063245ba1bbc35506ae0d6c8b2849b22bd0d2e2be80250ad61d0c13986b306960dbe354826e869715f42b5835506b20d6c35987cd130a0d2c24d91651eaa0f4c8be434b86aa0d5c1ac916f22be0c661e98f5285971154012835500260d6c1658d8d16010b2e22a857d0ad619ba147c16d0edd09ce244804684c3164c2c6923483ef048418241ab81c2123a0c0cbeb01a500de93a8037242e0f647bc40b98342034a05acb030356485c1eb8f7880d315f42b58f5f0d71018e0d0832680970b5c1374047804a004c6c6403787a2018a019c35500960d5c905856b0ae6217401980370bd61f34023835706aa012c76081d12121011e1ab891106da1034486403780960d540de91d900960d541ac921706ae100442e80330cca17dc1ec8f79006e1864760920b008e0d6c913857d004a0d2c0a8893b04160884848912b030200bc2c88069032e1efc3e98785267602e4171827122cd00ce0fb820b0ad615cc1ab835510ba17a40de8d0100963b04905804706b6489c1ac9217069651140698261117e09cc2fb80370be60f647bc808f11ca05ec8ec8221212244ac017859100d2065c3df87c30fa61e14981933b017202d4019427383ee0d541ac804b04e6485a130c1f706ae0d541ac804b242e091c13085f704e703548ec82270e8a3de41eb923084c307dc105856b0ae60d5c1aa885d0bd206f40258ec106b2485c1ec86151ef247641109091225600bc7a241f786ae0d542b5804b06b2485c0108579002618cc2fb803707b218647bc809102a247620d5c3cf07ce3e4a0ccc7750761018e1f48f928097012c1ab835510ba10042b58579212209cc0cc81fd00c60e2c73781ab0f961efc398820b043617dc332863280c706640fe835506ae42442cb827306b2490c0fb806303c646d416588fa83ef0d5c1ac924306aa2174200857304c1018e1aa8357212206646ef835b24a207f4139885d080215f4012856b0ae61bdc92d867300c609ec8b991e504de09c416a82f50bd2198c5df419986aa0d5c42e84010ad615cc1ac819903c217a433285f703ee0e2c3c541f786b20f4476c419986aa0d5c848859704e6012c42e840106b20a3c1c581d1248646d41658319033234043e2895b0ffe07da165c27f050209d47f8925b22e647942e582f105c60b2c899428f86aa0d5c848859704e60d6476c8ea3039e0a3c13f828104ea38ec77b8b891d62172c17882e31d0a0b2e1068791032d0a3e1aa83572122073c2cb827300962174200857303321f144ad87ff04c207de47d86e10bc60b2c123898e8097006c2b9828f03760d5c1aa857d051e0094137909103ee2e241ac8ed90b2e09cc42e84010ae60dbc025827b06ee3bda0fbc35b06ae0e2c928857d051e009413791730cee0d64921803106aa2174200857303a207dc1b7806304f6496c1bbc6f704c352ac1e885f680c7165c1ab835924860d5442e840106b60c640cc8d010f8a1b8437b886d00c507de147801b0ae606ea031c1f70d3e496a025c35b1dd202e433b83591db20d5c76781810af20d2c0fe8e6f0332012c3df87850fc601a403182611d0a3874171948886df0d5c1b7838b22e646d414890ea86df0d541ab8b891d460a4473743198cca0f4492c4273806200ec72c41fda63a06fc1bb41f38b2e065a0d5c5b10355055e80a84612511034e0f989d101a6234c0be8273082220ec4b1802506aa004c284854b10a620940fe89cd1c1a27044c0831902ae271429580e506be23f218cc357013a0d64207840d012623da0abc1570846277418c89b1062e0d5c0f989d11076034c469817d04e61044284854b10a620944b181fd139a38344e0809d06b2103c20689d50efe1d7431d876310b2220435587490c1a2f8432e431986ae07cc4e8883b01a6234c0be8273082214242a58853104a258c0fe89cd1c1a270404e8359081e260420689d50efe18ec40083370afa0094171843304e2202c9bf89d9270a26720fec1f313a220ec06988d302fa09cc20885090a9621543d7842313ba0d641ad8bcd1256146c4a989b082af034c469842313ba258c010857906aa004c1ac835b040a24f40ab89cd179a24ac28d89b1138a02440f8835f01063d0a0abc96302ae27040f989d101a6234c0be8273082220ec27a93bf0a95055e4b18357081a09044ea40d392c60d5c0ab89c1081a27543ea8963066e0d5c0ab89c1081a275431f81f313a21dfc1ac842313ba2c544e6827309e2104441d854910a614d42a1809d081e07f44d8870f10c6202c4ec875d0642034c21189dd02ae27042a1809d06ae0d6420781fd13622c544e681f313a209cc2788411107610344ea877f0a92214c425876306b6271444f84a9139107f60108013161e2024a15415786b2108c4ee8b15139a09cc20881f313a220ec4b180210af20fd41f789b10e2e4d2c18c812102ae10bc102852706de3834047935f138a20a441e81fc87df258c1ac842313ba2c544e68273082207cc4e883ed89e24b1a0abc0210af24d2c18c812102ae08121b7c42306de2772139c1f313a2108c4ee835506ae) (ReplayFast.packedGroup 6 0x28044fe80cf02fa046432983cb1d4e1e0c3bd80d3140e0c4c18e89850412251416e827b04ea02b2025c04b04fe2822025c04b000e09643928a070afa15ac1aa8359130a1acc3498f5123c20f4c8f7427f809614841dc404b8096236400384ed0dc22fac06982871412148428d8a0113fa09fc1b7428784b226140c09385134106063bb835906b6096c15b89b527ea2f34409880f13fa1ecc43c87070a9209f4396404b800e13b423c85230a3a28044fe804b130a06041ac834d13c210541da80b104ea41ba025c57d0ad61182003c57d0ad6012c3a982870696236423c800708c2001c23c835506b60fd4070849287eb2824244868d130a14744fe8beb0d52034c1fa89a0893f2944503400793d611e4504857d0ad60d541ad8007140e1ac434891f708ae4782003cbeb01a627ac23680070a3227f41da945913c111b61aa835906b611b2003c9eb08f22824276857d004a15ac1ac835b140214a40bf834d179a383c4f08701082a31ac35c8271000e0a2223cc35506b20d6c29393ad162a27ac50089fd0982281c5f580d3069a27841da846da3d2115c8e9446181c20dda219c4b913e5103625a88d6881312d44f743f98c2e01a4523434186ae0d641ad926d09364922143c287097a0d021bbc6b326c10d06143875306820ddc504852114a10dde370835506ae0d6439294571406035430b8d010b9e48f478c8faa850f1d4c025828706960ddc4f585210a2a28241f7c9fd28b227844c8945714050dde0988455004a0d54009837707de03947ec428986aa0d6c1448f7708b23e021fac2b708f10fbe012801306b611541f742878ea6012c143828107610fbe1bb845701ca3f6a1d8c74113d50dde1aa835b08b611b48eb42878ea613b41ac835b050e0d2c50089fd02fa2f3428d89b514121c24a25877515ee200406788a126c21a34396434b80960a0218cd2150936481a140c35506ae0d6c140834b07a6475c24d91d0850f012c1438319143a278c4b88beb01a60ddc1238a1886ef0d5c2064319850e1d4c025831909720dbe4f0834d92d60d640c3824714050d2e1ab835b1ece126c7b4431981a62fac1dc42cb8f0605f408c8ea70a9e033c42a936110f21a3421b4287899204c43a9804b09da14bc13f8a01076a0a061ab835906b6478c24d91e884ff05f408c84150502034c1438beb04fe281a140c415076a05f408c87830a9e214c42582cb104a0a02165c78302fa0d541ad8a070d56124c0678ea6850f034c5f5897885031344266875709360fe213fc3b5066e38343218097104e1904426849f0999085e1a380d280cf0ed4977404b8ea60c64165857d004a15ac033804713d6085c4fc804b0d720dbc1a583ef050a10ca025c7430596019c10b89f913d615f4012804b08660ec4137404b8e8a0b2c033821713f227ac18c80470afa00941aa83590ca60a14140834b00960d3210bca5100cf15f42b582170dc2019c9b087430d65019e10b814f00ce12f446c40678632009424482170afa006c2b98067237206ec137827f05b20a1c219905d219206fc48842878afa0c64012826f042e1a4c25e801b0ae606ec4d0896b1412244418e819f128a020c79d427f8afa0094137835506ae09fc373840884ff15f4012826f22aa10cc15d89a080cf053c06784ed01a60b143be817b0686204440987ef0f66019c2a485930976152c2118a14842f0c64276835906b609fc15a8217019e053c1fa80d3050e0b5c474837710261ecc9c08549137a2f345094377902e4fd450e88a5144d0a1e0a783f501a6033c15a84ed0afa006c2b986bb08c20b7c0dc8377122223642c987b10fde1634143459386b20d6c9c08549136a2f344fe4377803615cc0dc83ef06ee31242c6890286ef006c2b981b901a613b43fd87f50f66203440b854b06ee1524461858d83a206fc731454b89da229428d88e1141a15260bd81190271118650388e913560fbc0bd8c490ff61fd43d9880d027a04e49c08331043224d44de8317144d0fd62be801b0ae60b6416782dd123e06e435d89ab140e25e41f7819f03a2398a10bc27f056a15f42b593610e861acc1fa9385042e0b741bbc0d3084627f450a89a318921fd4406881727ea283429188dc842f09fc9b0868d0e8615f42b586b307ea4e1437b82b5003615cc16e82df01a606e4230847914120ddc10b8c4888f313b41418437114e22b43fc881518924fd4500852311b1118627689ad050610dc4d388ad0a4620549fa88cc842f13b41ac87fb0fee1fd43d98879101a205c21b8a210a4623ac08c817b02760f4c10b8922886f1c1c3bb872c88470d641ad8bcd0a3a0c9a1fad3610afa15ac3a186b3004a012a13fc3190afa00941fa826f04fe281c36986a907fb122437e427f86ae108c13983fd086e118423c83d31eb609fc787447986ae0d647f7827f236111861aa8357234e09fc7f0443786aa0d5c84843fd86aa0d6c24d83fd086e0e1c841443786aa0d641ad827f1e263f8c1e98ff888470d541ac835b084610dc24d926f1f3e0f4c917443786aa0d5c1ac924b1f1a0f4c908442386aa0d5c1ac8423086e0a048d88f5b07a6469a21bc35506ae0d6483e908f07a63ca2211c35506b20d6c24d83fd0502420c84d83d31e5d0ff61aa835b070e46aa1fac31906ae0d6c21183fd07de1224219828107e910ce1ab835b232a126c8bc44238632))) (q (q (ReplayFast.packedGroup 6 0x2cb4083427f84fe27fc25a89f084ff12fc25c89e884ef100413f827707320e1c7664289897e2172143c0070e361c7c5de428394ae3a7c33b8eee850309ec5ca427f84ee3ae41c68ebc84ef0e541d383a1241109d60c6818b0e420c32139c0eb0f52333a10bce6b1ce60e2473441e98c8610e20d5d13b132e0e5c86d418184422ea206ac3a32269034e1ef845f1f3102e638b831726bd02b636282bf0dd501a67579367243e0f647c0404b906e47b48ef83cf23fd011e20a83ec80670c440fb4025858a205a00dc6430585004e2168668800f00cc3a9800706aa0d6c00d80d3015a4d644708013091a123c034868d019e28840128511141a011c3d988ab086e02e2023c549017100960698007015a4d640238a19002601a4510801b11c2262c1ad8355091e033c246868d0afa00941ac8bcd09c626e41389385134e096ca2588050fde20d415a82b9268a178c48b404781a6001c0569359002601a4510898b0512006c470804b0a7215f4012835906b609fc3b98047179a138c4dc82710e024e144d386cb1005011e0698007015a4d64009806914421dcc13f801b11c20d6c1aa848d0d1a0a2402585390a22283408c8707268622ac450881d093a218a009c01300360094069800726b227cc02380d51441011e069800726b227cc00d88e1004a004c4958a0d09f2011a06ac503008d034e25c804a80d3001c3d2404b8036001c1aa835906b6236402589eb091a123c34680cf130a01a4500817d015a1aac504850b0eea154c4fe8bcd136a172c57b938504b62682056c3b900d3001c9ac404b800e12fc9ac8a00808f0394003835506b611947f3845b2451006e00d800726b20ec425a800726b210cc00dc00706aa0d6c0d54007800e012c3a9804707720684069801b0ae625c412187b5122e06ec16f85e303d1012e3a984b900d1011e3a980690972001c3a983b91432011c003875307721d044f98a1901aa001c3a983b905be262c03484210096511415080ad01a5035616f83410ec60ff40874047922e0684023404b86ae0d6c8d9849b237d001ea2b875300d20d5c0038d010096148406a84bd1446289c30b827704ea0e1c931404b897a2d42003c75300d20d541ab80070a42145406a94590302012c50a8a1106da185c80b8ed2830303541aa8357050e09dc80b90ee829b05ec3c08bdc80970d5c1ac83b505060db410b40078ea601a4003807d09da0d5c1ac804b081a0684069817b029a27dc18c878106da060420483b50506085e1d08eca83030d641ad8bcd086a26cc9e289fa829b1d4c25a806880971d4c03484b5275a03543a980690a3204c402589f713f6185c13a8161063101a60a6806901a606841dc414d829a01a44b580d3000e13b42ab893b0822515c410834714060354504830f0ee6185c31f89b504ea1cbc43e865c829b001c0a8821700d3001c03e84ed130a01a4500878303020d2c50382c5029a23641b78857050228220a6c57d0ad605342938376830301a45008985000e13b413982cb03022682165c2d707c60ec2139ca01130a13b42be802506b20d6c504834d13c206044d0938504e22f344fe827311b214b420c82ca84e705343544181869a278415b8419016101a64c2800709da0d541ad83bb04e606040a6852300d22c044f54181941226142be802506aa0d5c46c9457140603543da861704de268480b81811d3909ce4c28007004a0d541ad93ad0a42236449d947913d6515c0688b0104e60d7c7ec43bb800e01f42768a070efa0b141dd93ad086a236446389fc8777281c003807d09da28241b788d90a46127a1b7c693058a1df41ac835b02f6215c381811102321c0427589fc869727ac2608a0686830d5c1ac842f013a103a140c1190a3627f2056c2b7134d011e12780d280430b7c08740078682008402380ad0932001c12c856b0af20d641ad83b90e8227cc9c289a7050218dc4c5825b13722f3429780e10b090a060108281008d0d0625c802085130cdc4b8427f8c7e25c2056c021015a183402340ad84fe0084a2b8289015a10d420483b5096a0c66a2c89de85130084a2b856b0af20d0431782818e8a0a0213fc02128ae1484056c0d5008f0d541ab827f008e0a0c1ec80ad09363dc2143c9e70c2e2792141c35506ae0d641ad8318808f0fa41e8804684ff0d5c1a0827707a60e1c7c5427786aa0d5c1ad922d0936483a13ac35506ae0e7c1dd40ad86aa0d5c1ad8f85070e3dda025c8dd0a461022023c35706b20d6c7c1849b1f2100863a9835506b20d6c01089eb0096280402388d90a324eb44fe80ad080e27841da835f242a1164034921e815b4eb4504835506b6280c06a83f8808f012c500802128ae27ac2b5857906be51644f080ad0106251402392b108da18bc1da843513f9011e4f5835506b609cc0238b0084e7280c4f5857d004a15ac1aa801306b652843a18a0901aa185c39540ad86aa0d6c1448f651eee09cc22d8f0c8097008425f89ea8043001c0258021015a0ee4291851511b227f4504835506b2515c50180d513220f3421489e0815b001c0258021141202b450085230a2a0fbc46c40ad800e012c01081a101a605fc504825906aa0d6c4c2842313fa02b4346827704fa124c198814f102623643d987b8815b27f45048283270a0adc4d0402189da00842bc835506b20d6c3a187450a4e148428d849311b2) (ReplayFast.packedGroup 6 0x4840c5822b0c5621a403e83b102ca2424073c1a9024200cc0c580e7129a273c115862b0523091c50b40e7876204840c580e710d208ac03e862b0522234472189d281674e8c059429180fa059211ac24711c505963c18121006615b40c58011048e238c08b8b650a12283c88e8bf30e7e146c89189f506d211ac88a40e783520ec429a818d031600cc19b8189127223140bf8783022e42f4882823501ce05944098343056a0a441ac892e81cf06340c480e7052624bc16982aa876306a40c6818b02424dcc499818d031604849b989af071b06340c5812126e600cc115862b048e26ea0d4c18b206e082c5028128826709e47e14121806604cc09081f10416062c2d781a9224104860908133068e00cc0e6c23f135d06a60c58133006607c410d9036834706a428581a28353236c27988de834713fc5054121834606340c58305024204cc1058a0483470d5c099c1cd0266068c16f857f0ada24a435981a90719068e0ac81cc826704cc0e681890346078a1d6c0330312062c1dc41a38afe15b40d1899903520e3416f86b2871b00cc0c4818b0719068e434808f034506a61b780330312062c1dd41a38eee0ad4434807d076205ec0d183ad130e09d40d4897c875b0dbc0c5822b006606241d683bb84f60ee681b823120490eb63bb860d07590ec616f88cb006615fc2b6818903161acc1d888e6826707341a3893902660b7c1dc4133831608ac09983b9868e25fc4ed80330afe15b40c4818b13ae1acc1d8c693071b4364118912286df00cc0c681890316441411890be826715b42bd81330bc618ba0e6c1cd068e241c0c4836f204a0744733436f8066062c11881bf206d07360198243039a2484477890510d201f43bb808f118205ec0d441cd839a248401983470486276a15cd4570a5d07361a38033057207340cf83b111dd0ae61b780331336090c47f41cd831240940c690bf06de0d1c1bb83b1071a0ae413d90cb21b20b8437b81cc876306340c58305024209d4483891311821ddc0bd81a2871b06340c583050242232c003818903160634182812102d20c1c3ae8275068e00cc2bf856d0af615d41c690d70a26434c12189cb0c5e14bc5b890d1076a26fc213840a871b0d1c0c58d4306ef3734019436f831a06240c58307060a1d6c736436d831a06242874359831a06249b6429581ee2da211dc189152d04e61738293052a4bea08ecb850645020e0418a0b11be13e44f840838106236c27788d4810713d428289ec806700cc09c8925010625cc126896081070d6408e8139124a062c28685af0e8a516c4b7823b1192020c2848f49041a3cca11dc139124a00cc4b0818b06b2143408e85af0e8a516c4b7823b003e15ec5b7895907860db458a80b109e225b21acc23b023a04e40198961140a0544a2d896f06b20dbc0584359823a04e4502815128b625bc00f857b0a0e13c44bd896d16de0f0c58a423b823a04e42088473140a05442aa896f082a2dbc4b2411d827224940c58357023a08ec106882a8477062c11d907886af062c09481f79e4a083c81b4129841a08647a0411d827215b42bd8633027200cc4b0818d003e15ec0fb88c90b5e04a423a8b6f12be25bc4b283c30f0605fc20a8b1512da0474387886a83ef04e40988a04827300cc4b0818b03ee23240bd813906ae25ec3bb8229034601f44b682750352257a1abc3570272063a0d1c18b045608a4306807d034504e60fb8139000e0d5c1ac896f085a516c0fb88c90afe0634011856d0af615d4008862b0a421d0c28b92e112ce03941b4895912da2dc4228896501a203ac1da8fff08be3fe21acc35706ee07dc464803312c21e0c1c6897b06b218ac4af813f12b2045c03e836d10ad0e360fb8725027325ec464803312b20c9c09c827512d90dde0fb88c906ae13b4284945b12dd07de1ab837712de07dc276945a86ef07dc276835706ee141c278897b12da18ac38a874c86ef07dc190850712f507de0fb895f06ae00cc4b081c9064225ec4ac877706da023c23f813f12ca183439788ad126220544b6881715ca25ba1add20120ea09ec8ad4359831a062c18b9372827300cc4b0817b06b2203c43c8813103a1ecc40887f906da062408c84ff0e0e0d6c9a38139099e25dc13e8431038a2f044ae8c4912d10dbe4ac836d806625840c482c5056e25dc0e2895c86b713fc21b4359806625840c6818906620ad415b936d12b907de0c6818b062a07da1abc97300660d5c53b88f486af15b40c4857503c6079c16f85e48393023c434418f8316075a019c18d031200cc287895c806706841ab803312be15fc0c6818b12ee063c4ac825b00720aec8aa914b2206411c4bd9333063a454c10a8924831f25dc1ab803312be06340c482b505b2256447a825b007225ec4108925031e10140e4902086af0d241ab897b12b200cc4af82cf05b2257447a825b06b2063c410892486b306340c49021038e39221abc1a112ee1a4c4ac4033831a062c0199373068a25ec1ab857f0ada06245f582d90d6623d486c907b03863ada1abc9590d260b744bb4033831a062c0198313061e24940c58a050b5e143213ac12d04e90d562b6857f0d71029600380df27a6513404380a4869b001c05580a901364f8a131c26306190d2e3bd8fb086830c2418286070ebd0c6610886c08597198433c41579fca22d458081568587)) (q (ReplayFast.packedGroup 6 0x311453f8cc118f61a4c28987930d8a04f46ba86e8827305ac0b681690e0a362c16981e1056a176c2ef80bd02ce033c0ae89cf188a326c5ff8c7b1986009c131813900b207cc346848906d6503c3f283171052253c646415d8e0a05a40b5816d05a6078415a820b0bc6176c2ef80bd02ce044406785c7034604e43468679090604dc0ae86bd0d861b141a79341133d04de5418c0313ae327c0be80270a12016409b836b03270d843d6415d856a131499281ad006205740be93151132100452c86430325068e6508c81150a210466441398172017e0f8812e80074ce40f0803d00da02f44c993a50cc619942168b6f0bc6176c2ef81670b8e194402f8139007a05a40b5816d02820b4c15a8411037a059c088807d1b16000c0ed82390ce25054255875b08fa120c21f8747034626645128335143d068e3bb81a30162215c46f413986f608cc32b8026800700f40b5814102da05a46c5833f056a0fb410580bd00da059c06785f10aee15ec35d8027008601641bd8003027208841fe81ff03e604bc25284e3091209841e5906d20de0f4483c43cb851a3aac98c88b2851b0e8473b8eb484c3399c1d090ce827315ec115860b04c6001617d83268007126422a833f0416214498992d703e604b426c843f04561af4193848d0e4a1a3400281390006439486f90c10b22187ca35883910e9000e0e6859707421f0c0018e74827339141d09026800b082c00281390f06205c40887ef112a0a34374805a8273098481c823117b22fbc613813917cd09861d08e5f07ca396a002c005039a165c1d087bf0f8620c4981861f1dda51ac74e400584c222cc73e8ec70462001430f42618ab21644360912e80bf0cfc01e814103c20fb410593a5037a017c130822b080221441e5926a8803100420292351d82164445944058b2e22cc76c83d11de910061fc9084879717c43059313025a136419387250796421485883e521590f2e1e585970b2248d21e5c8b31d823bd443881cc84c300f40b5814102da05a46c583ed041602f403681670316088416392d707fa01640f9837b094a0f2c0ff812f09c612248fe8eb120e6098445943fd879a0c0c09743f9a1620f4484e405f807a0fb41058031837a39bc870902b006207341c587c721d61e741bf804300bd0fd65e88c3d185e175462043ef94b229d453d85d514f90fb603687f2869f08e438985e4814b036c05243318b7a1702162c2c512020cc2003c007069d0fa600388b087c7001c36343df800e1e7a016c00700590f4e00386a4879b001c38c43cb800e1b52032c00700c90eee0038bf48773001c31e43b1800e22121d6c0070d9d0e360038bbc86df001c221436d800e4faa1b4c0070f9d0d660038d0286af001ca2642e7800e4f4a172c00728350b1e00391c08577001c9f14291800e4dba147c00711750a06003932084c7001c38840f9800e03e212dc0072585095e0038638804f001c0134239800e160211bc21904363dfa11ac675050108ce11984c510b508ce50d84bd13fd08563ae866a83e705ac14741658ad205920ccc17d0331019e27d806681cf039c23741f18e2a24da0f4c4b903d1001610a800483af049413141cd807607ca0e4d4b711e506a63668b6c83231e0c58b418180de06020c7c17d1d4d05962b88256828f12f40a3413985761012099c603084904860c682c6803712e400d40e58eea0642002c5910009034e2df88ae81671df43dd401f806604cc09c80e50166048400f857b047e4cac06989cf16de0f0c4df8b15008e272a09cc0e516de0394090818b03ae0484059857b003e0f0c58a80330312062c49f8947076a445c11890d081cb04e405981c901ca254209cc18b006604cc0f89037016607242b6857b0c6620aa099c18d031604849b980b30066072499581cd1265039605981210066091c995893881a704840598033003e15ec9e0842708220f0c4df8b1513964b1c27b8f5f138502ce069818d1196062c0909373119e02cc0728133068e234401981f1118a063c11a4133831a062c8828133206d03960118011114a0392069c0d3031e059409c856d031215d42f282df03c505960b280d3031e0d1c2ae846e82cb034c0de818f03122a5c09cc56d0aea17a2073c1a90065034e059818d031604849b980330afe008c2b6801f0af6004450280e712661d9449f83c30272111ca2d842d12820da42768517079a251c228873f076a4b1c8e980d323d104e60c6818b02424dcc49980330ada15ec319895127f6105c4a384fd258d039e5028356816705940c58121046602cc1a381d7133600cc12389a8816705940c6818b02424dcc059838d068e26ba059c18d031204e485f80e705ca0594148818b046e08ac1ac81210c5621a41a3807d11a20a4c05989d2846f06340c48139217e096c0b28033048e063c4c6413981ce0594148835906de00cc11b82390a6a048419b818b05ca096c09c81d705cd0d660bf817d068e2342173c77f13190a460b28033068e273c0c78290846708cc169835885271424468423386da0594119836d02ca00cc0c781a9848606a2119c46f031f063c090416581ce059410683ac82cb00cc0738233031a062c0909373031224cc4a68535068e24e46e6878306de0b9c0f182d305be24bc494833312a9039e1a380e7006637340738121031608ac3158165120e06a653b89d282cb) (q (ReplayFast.packedGroup 6 0x80c2878599014e140c319450f89de082c1848e79284e003483b8b8720da0e7c839430989de086c1848e011d6a143c70084f48a1f13bc10583090ebe159c10d8e011d6a480c282c3a325c6477a184c21904360d14277820b1eda02ac28283090cca078c58645058432086c7b6820b09de509c0068b871eca38541d18f6a8a07197c25840a7961a199405344f9a74a13de79f906c89eb4e948ef83a123f50c262dd801f284e17fc2cc801500ee080c11c92ab0e360c22279ca55160913be2779037041e3c9410890790d923d3a277c20d043604a489084eb8d92445473d83a1223513461ce8e4c899f447c3648f16899b0f3c0dd44c9879e08e2258c01f0bb616641f08238894f40d45b142bfa4fa2d4c5ab82bf00b5127e39d8416893b505437644718ec619a2124c47100b508f6124823d17ed0a1614291fc89372d8420c8b58892b102c1374485917207142db85ea826f005c00c80150bb204da23cc1c504c217ac2db830088eb0f340fa447386760a1c12f4471898a12f462e446f84be1d1c19d832688db10ec142827923351196253861a88c7118433693a50155118636480aa88bb10ac9704261867a03d40bc412b803a04ac97984ea83df07bc1308fb288b70ef438e8be3081d116617892a888a3097c032840280a7014c0278178889b10840a08178888f12bc5b48f4688871224a3c420595d62b5402d82bf15b1019603282048663019419842cb80ca0b2a21ec06508c510e603285f4878b01941e243b780ca0eda180c065060110de032844c886b0194258443380ca2ce2035c06500d5109e0328680884b019433c429980ca0a62211c065176110860328d8a883b0194543441780ca358a20ac0651c4d10360328b0888170194a02440180ca50aa163c065058d0fae032943287c301944ca43db80ca1c4a147c065051d0f3e03293548793019498f428180ca0a021aec06525e90bae0329066855b019496c40bb80ca02ea12fc0650edd05e6032817883eb01943408ff683cb0194102837e82ef15c42b485e882e712e466c406580ca34c42a0854302e6097c0f2417382ee0f22032c3e1079e01946a0835d17d23482032c173020e34242ca83cf055a019417581f51a5a19cc22c83db0d3e22343e484011a120ab403282eb08ba181467e93071a790f6e03282eb03ea34b422c83ea879f0194175817306ba0f6c690435d86ba0f3a200cd21079f0e1c1e743f7823212121f5c2ad0a7a150462a84bb18a50f9625d805a87b7121c083417782ee0f6a1f0c17707560e540f283cf07b74e9405143c9887a0f221ebc5710d6d0f261eb83cf1bbd0ab603282eb02e6041c156848707ae05cc083806505d60ab424383c9079f0f3c0f2843d1a4a0e846de42ad855a019417581730d36041a1e4c2ad00ca0bac29e853f079235840a7852b1a62019417584871b8e0f6c6ef83a3087a07921edc06505d6121c1eb43c98792381c1428d78879f0e7c1e743c9855a0194175858707ed0ab668c83db00ca0bac1f083e507920194175841d07ee369c1568d4e87c30f841d581e487cb12241fb43e19b5e0e840b9810707b6166c23886f707920194175817709125084a3d8da325ee028a1edcdb50792367c6b682851ab602fc03282eb083a3514a3c84871b5e36ac1d08d188793158412c83c907ee0f6c1f08d7900ca0bac1f294691ae10f961d08d0887c309ec03282eb0b0e053c703806505d614f429f83e10a550f6e03282eb0b0e09641f2827b1c0e0194175858703ca0eac1ed43e59af207941d58d0887930f941e48d6c87cb356c03282eb091214f429f841d0eda35121f0c06505d6121c6ec8387087a37a21ebc3d71a620e2c6e343c9879236d21edcd4104f6344a1ebc395070e34821eac5bb0bd10f3e6e383ab1a410f2613d8d9e877f12f466b406580ca156c29e8543085d01963b483cf0cce0f242a1853f00ca0efc1ea84951b810f561e485430a7e01941df83cf03ca0e8c69443cf8792150c29f8065077e0f3c9d283e51b8237c41ed86651bd50f3e1f58d4b0cca0f846f543c98a8614fc03283bf07920f541e783d7080219941f593a51ba910063b48669092a370a1ebc3cf07ae1da433381e5092a35246b88d21080238046cd4401805e213c1cb87bf0816175a1f3c40118d901962ad856f00ca17f41f385410a860dec24a8ddb1a520e2c6e043e780ca12541f3440b8f961a521f3c0650cca07942b783cf0a82150c1bd8dbd072e3482032c3e707d601941f28df1079e37521f2c3e507aa3702032c5670af615dc9d2806487d70fac6aa83d71be10fae1f583d51a950f9e2b3853f0a864c4c1e083e7001a4b321f3c3e71baa0fac6a443e787ca0f9c6aa44098bc607b2203c4c126d110165888d72880329b427f8c6487fb00cc4cf819f121d0f2e2ca88b2869f06245fd81e6834713fc0d14335887e12aa190c3871f1109f600f8321065d098e12d8106840b015461a407b80f618241024261a0f609f482441db82ce054c0d6c0870116096a0d1c119266e4a0c9fa416d890651f20aec5750ada17aa09cc5750b7616e402c8026826f177414383cd025d00c60b686ac8007050405e806d02d2059c088803d019e171c03e85db0bc6264c5b78411085a199433193a507da082c99c82b503c20b4c001870502721c940ae8137098a00c4200931325ae04b4449415d8e4a) (ReplayFast.packedGroup 6 0x3945b781a91b063b9c9c9841d082a028c04c828b041d06a6072813316de01cc1058087011605140a581a903ae1b24a3784eb03f24cac2d7825a83f3082c1bb83c309f1075e07284c903ae189c971820c83af082c0fc41a980e604cc0a2808b1c02021c072820b03ce07b40c4819d08ce014c01381a9014213ac16582a50a96184a0d4c19d08ce0624039820b042a0d1421182cd0a56075c192413381ca01cc10581a90cce08dc9c98133148108de10580e50cce19b4592942d0806099a0d4c0e500e606a40558d830856028c04d809905160da4105861306fe0ffa0d4c0e500e6082c0d4833916de08dc39d942d047908de0728b6f041650b430986c906fe13e20fcc66b00921e1a0d4c073046e0394105832d06460ddc39d8627067650b419583bb035207e2232c4c5207d1056287854d06fd0ffe039820f0a4213ca195c0e5085608f6364850f09f108de0728073041608dc11e8667012a511419180e50416199c322850d1c820caa1efc32d064614143108503082908f607282371dce082c03981e703da06240ce846707fe08f4211861307be15021ffc19d08ce01cc105832d0e7614ac2a04237841601cc072942d046e199c04a944506460cae07280730416079c0f6832b059a0a9c16a832d012a1052195c7990ccd08de105942d00e6079c0f6819d08ce08dc39d852b099908de0f3832d0c2608f40dd40e5841608dc195932b0c6a01cc18880e506724e4c1db850c8657039411b80a301363b9c19c939310ca01cc105832b06260edc1ff432b80e608dc07280a301363b9c19c939310ca082c31a832b043a143417c850e87ff14341b4c20f0e76143a17bc14b06d1039611b8349046e0b3c072423d859a07b2072c0e5007e08dc19c807304161b2497192e50aca159c3af82670a9e2932032c0650701039611b8339041613dc072932b285a06cc54b84f9041a0684105807306720c4c995942d0d420bdc50283ff085208f41f88381207e060419843ff847a0df217bc403261a1cec287833104be0ffc1c08465094a138c251423d81ee4e4403582e520110396105863505ee039404382010479039617b84f709f208dc19c820d0822082c31a8073285a0394214850f030208f217bc4f9046e0ce4106820b0c6a0bdc11ec24b047a40fa17bc20b00e60c44a16840301420ce403782f702f211941e2454980a606ca072c20b285a06cc54b80e504822b145158acd15a61c240be93c6847b0eac1d0887e841b13e4105823d149a08342b7875f12ad13de27b8236894713ac126c06b025d08de11b824d0a922c340f381ed0aa6083c25180730b4214ac70f4553961a079c2a48f6f176d08de1268549161a082c0f381ed046e14ac31a424d8a923b9c586820b03ce521c126820e8a9f028403291270701152e0ce84670e764b942a04549961a079c0f682d30a9114ae039820b0a551526105948709f21b242a1c54304cd13e626a84f9041a380406a45438ebe00fc2b392cc8a571cec2954541879e108a10cc219195208fc60a453f84b613aa295c19d08ce0a9c16a809504bd092e125821b263514a639e825e849b028ca41824c89d702840bc424da87215bc2114219849a09045fc420f8a52086410784eb0a560e5c723453d8a06097a29bc2e5020d14b6032837c864314b4190885c843b38ac96d821d072e46b410d8f28843b086410e8e2b249e4b6a0dcc3cf037114b67b88f7d072e385a295cf29041e40ea294ce13041a13ac6be8e108a4f0b9c08345238e3608e2236cb3d0db208e221dc43b08da1bc48594321873e0c82290c5a11c3d146654d90048a230fac227450b99ba337c2858a8e8a1f0cc41bf43a387463fa471f838b1fe50e8e28783a3071238d2287ce33072e3f82282c323065a12545c245038db61b5c11c42379c564b6c1d182371e4e3a9227cc4d504363aa227bc2d903d913d6379825e89e7135442e8219138e0eac1c98e1889d741041078f3489a30bdc0bc44cf8e76097a232c05508c913260ba80a889631dac33343c384ae0e4206ac81b0786035473f43c387120e2c74343419f461bbc7bc40e595fe2b3c51c8b2f01ca2cda184c06f0682080208fc071078602442b7811f05970674233817901f2108a11ec819047a393c1d49088847b0e6c1ce8e5c8423167c31b862705961ccc26441f783a6074475940a7875a0a02039c34700e6029c73c84f90479029e03980a70d923804836823d042219942688536814f084411e8073041607dc2ff94390962029a108c4cf00e639e411e8309041635ac83c8211206e2c943af856f0ace181c1e485e4899f01cc72684cf0d9213da267c073047a16641058e1b03ed08f6039823d1cf2082c83c8211206e1d7c2b390771c9a4b8c1d1906c847b01cc11e86c90a0641b21a2c5650ae20eea11ec07303ee082c1a24129847a13ca039c21b0432133c0398f6d09ea3ad2039c347099e08340398e0109d501ce2cc820b0252509c2ff8073014e12c431944ef8cca02aa258c65f284e17fc9fc80770961133e10d820d041613bc267912124063ad43af85670a09133e10684ef1c02133a200c65b036e1004a1644ef8432086c10581291eda0d168d79426861313bc1a2830909f313e472644ef89de082c1a2875f0ace0c2428792e320d9143e18485039c9a0e8c83b4345841613bc18483451cf2509c2ff807300ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac33686c9071d002e54b81bd244a0674233818916de004c0da8549036615940b48ee700da002c08f92e301224b94091834709aa074c24f81d1094a0ed476e41cf8026013202ac0f5020d011e0de804700aa17640af810d037a011c02a85d902be067423382d7020e19ec04d8053054a028a02ac1d9008e06f416b8ae90cce06f402382d70caa48940ce84670312068400981b30a9206d400b8ee70ade15c47d682a5042211ea023c1c9152e011c2ec8b6f037e2b0c08693a500aa42420dfc1bf03a2073c73240478026013402342878cae0b92023c1a1152e06f41e48307008e0ddc1d8404780262dbca2b81a1038a0ad40de81fd0dea17642ee8287003e11cc1e68046860f17645b78295272201440a080a2808f0c1c25c8bb3173a2e040238b4689a31bb424e84bb8eb611b203cc079078112de00580530aa24b943a744b380a606da252cb9104862d2224fcb8b04862d0a1b4c66b06d219a2013c0870116009a1c5c38b1ce206fc72d4287837a0c941bb828688f711ec7908b5688f73c8423d447595d206d4309866688cb004c026866a88a3061c6b292e0880f1dec34b8b1b080d1056212947a83ab098428183008397105425f84c3178507060e081d5039640920e0ce4d0382399a213cb9717460c7c5e1441b8836109c5e184b71769109e21384b31771106e5d7841b17550dfe75983931d5905062ec837f079207940a0813688774af4376411d823a0cb20e1c4670386072c0e08d06857b163c5cb82bd16f1070e2338d15038635a221ac19d036a119c1e743e596c20f945ae44278982106e25d8ba6882b2ebc2628baa88070e44201440586620192201cb1128920dea1ffc3d317d10fb637a8472860f2d2c5cf8643060d0f7e20280fa860f2f145c98b4b15722ed45ba8b830eee067c37141258616049424a8306878b32846408cb703d230121ddc0f70b42524a1dbc5090a0228d21d6d2bd07e10e0e21286b086532b5c56d8ae11582011c56f42f9886a2eb411c42e9875a11ca164c33b02f106165758184800f007c0038748855f00f4210405580aa03dc1c1423f847e0dba038c07109b20f02125c0a1021e1d54163421b81f62edc6b942079dea389494a4205836a081c0d94185840a016c1648184828b021c04581450a7d083e2db86de83c707c425141a9a8a61bfa094c0071fa903ae1d083951999039628182ae812b17bc21d83a1274a03aa039c2f903c5004e07280730416083c0948013012a2c3419c83490dea0eea04ac81f06720252009c0131b06086c094820f01ca01cc1058b0d0692028c37a80990a1a14c41e24129802603942778013041e0394039820b043611740d0945724a604a420c824b0cc614340d482819b060f24561424b8026291210dc20f01ca2e6c009820b014650e4286401381ca083c14081a1002617b204ac3b70fd5004e00980e50502083c10581a100e60ce41b4401384160a040d0820f01ca086c5cd875f059e4d3c125801303a20ba2009c0730502083c10581a1012a004c33480e501422e6c3af833906524b9401e933c871707440e3902c8653449c1f8903e8503083c586820f0416086c072807307160ca432f859906ee176437a8473064a0c8c140814b28dd0ca61c5820f01ca01cc10583288717083c10583770436039403983df28ae1bd422e9253025210641f6847328ea0e2c19143ed81ca082c3318b250a3d0f7e10580e5041e0254926801324a62e6c3af84648717083c1058377010e022c12d8073028a052ca3784eb10ca0e2a1e1c729020d0eee21e8afa876f127c98542f7a6e2512210dc349043508fe01e810e8437083c105837700e60bdc10d8c07041e2c34105807301ca0ddc17b821b0cca264c70085990cbe08fa194c65f0cca4e942c4937d06d216dc23383291822516c0df941507e200d210dc20f01ca4e94586820b285a0edc2158f5704350ede1078b0d0416515c334845d24a62c941c5c1290832147a1b4c599173617ac24f8636868b0d5c054420f8e0a083a175c77b0ee233ca165cbdb1866313c2ea8c5e8563166c21286b2843333ac285420f85d6083c16580a31b06026c04c834505ca08641b482df1e220394039820b01960ac42619439207d0da61658ac2868b4e54165c07304160b2c1a28103007a052c191833b04050d1617582cb01ca0b7c083939128de03cc9d280e500e6082c158946d04350b2e07281e30b760b2a195ccd101d60e2c2f742f98b76108a175c0e50bb6177c5b782eb014602ac9c980510cca041c1b3821a85d70bac07286650bb6132452686c904ed04661f787b70f82046464542eb841601cc07285e3012a19a49d28b6f0bb60bac0b3817103ca086a175c1070006052c10e84ea85970a8420d810c856316645bf8b350e7610ca152c03d07d90a2e23a825e8437424410d909884cf0cec12f82eb0a4508fe35083de847b13441db4237875a1be2107c0330482083a0d4c6070351087619d8322841f00cc11f89d2841b1c8479c420380d602420fcc4252825075e2bd856d0c6106a617c82028267109c22740e58266028c07281a916de082c28694390ade014410e413381ca06a4336807302660514258820b03ae199c18887630eba0ac4228826683af039409981a9010e022c03981450cda12c427581d716de082c1bb81f90786150a0ebc1e70312096a0d4c20b00e6) (ReplayFast.packedGroup 6 0x1f5c0058013004a0d2455780490f06025c3518013004a0d240058aaf02fe0714018842b15622edc14a8ab500362a9a04bc00b002600941a48aaf00922aac15b8aa8809300941a48013012e03342e3804916de0294216843b054202cc5e18b93173e02bc5ba40b3802603340248025012e0294216843b0822171c1a480b3172e2dac362834b264a22440ad87f519f60a72059c013004a025c0528411085a10ec97440af8166226442293d7257a2ed2052c0250092056405480ab0132026c9ed82e5014a372a024c097004a0d240058013155e2af40578013004a0d240058aaf019a025c5b78ab10fae2af42e3817f08324c9402486c526e2121455540cd804a07b404b80250692002c0098aaf157a1194057c411085a427c55c4097804a002c0099457012e178c55c80af08564af455a927717e212e48da40af8026002c04b85e328ae2ae40128b6f1562009c20c829524ee46ca04bc0250812515c01283490016004c5578ab90f0605fc232842b15622a9c00d8ab50da21bfa03fd1c9236a0e5c7514027a7323d5a012c013004a009c0f0811500260ad401382d900fe1044215842d05a60b7c0128189033a2edc0f080af08ce1984313862109a2025c5a58b9f16ea17540918bb4812f004c03f842d0cc200940ce8467056a0624208842b176e009c0f082df05b20b4c05786210c4e13440668b8b16d62d04321809718762e3c091c3bb10b90336009807f085a1984012819d08ce0ad40c4841108562edc01381e105be0b6416980af0c42189c26892e8815f03345b08bc317262dd45e287930d8a1a4c93d86e920d60eac0fe832d06fd02b6236825e804f00940ce8467004e0d1c1678ae9036a4d3c23a86670e760f3a040c3b1079101fe012819d08ce013403f81e105a60854266407f804a00c6018804d833a119c4c9805280630674233939d278608541e74025856a002c0098025006206843828347059e4cac55388ed11e22aa455e8313155628a419b8aad0d8a045c0268411085610b45588ab90a76025c32185090ef613140be88770f8234e40c783330b92173403f808106e202bc385870d261d01360098705068e068419c804d06d100c601282b50016004c0e18411085610b40e3812305a602b45b5893916822e5c5ab8b8b17261b1426281e905522e3c5c680f7006a041c99480dd01c600c41ab9126815b10b42158411002608445a58b7516c22f0c5cf877d0c86095452582651022204c4218895105a051c3f28e0d176a0dac5dd80f704b202b434b83351755096619a81ca84ab004c2168b4b08562e7c3218097178610440fe81e70b8e02cc44c882d07f638341d98b15177507f637680f703f90846208909f085a10ac208801316f22d3c5d181e901d22ee452780f7063e07f699481ca82470ad45578ab102462ae20e3c2b505ae0b7c5558aa7155e2ac455c878302fe025c32181e901d22ad4514829506d634e42788501156e4ebc55941c3804e079c048cb6f0152026c7ab8090804f009c5b782b50016004c5578ab10fae048e2f08abc804f2dbc15a800b0026515c16b82df15722aac5538aaf0f0605fc55881e908322ad414a836b0fca481441740258016004c0128705157e004c382800b068e2aa40d08abd059e2aac01c8aad062228a415a87bd0fad009615a801302460094208842b085a009c16980cd16962dd45e28b6117862e4c5cf80390d8a1dc4349864317060cec0e1894d0b8e1ba444c889b108a20b440a81470fca38341328bb506d62eec52580f70cae228c29341c383ce009a066c0cd16d62e5c5ab8b990d8a13143a5936b20d5033612a909f1795009e216800b00262afc557810b1571009609182b5002611940e182d316de02a405589930e52026404d94570b8e071c3c98025129a2d2c5ba8bc516c22e4c5cf83370d8a1a4c29d86430dd22264448889b108a1fd443188150e0e0d0c1328bbb02b6292c5a68d53014a009c5da825908920332012c793098a00945b58b9917163ec420c86bf113100960bf81fd004a2dec5d286c5083222220fecb5309364e1a0e3c955084e14dc0e541c3824611942e382b50016004c5548abf155e2af43eb80258d261314493802482470ad4005801328ae0b7c55c8abf155e042c23285dd0026002c55c8abf0216114485c82548217104412a409188c609da023ca4d04ed00c60b382031dcd002e0de800b0062070c02385bb0122042c25982a51dcd011e0188349008e004c08f91bb0579047e0df8e4b038e408a018c00b008e06f4018819d0b76119c04882a726e22cfc5cd937d0b364e74331825f033a119c2dd93c30136014c0518401285a12dc1b14091801606f49a7403180162dbc0de801301220cf48dc80f5023e198c09180a1274a13ac23c8301054a00c42cd875b05460a6419584408247004c0238091023e10b400581bd02ba03d4108411f8122002c054809b067a03d4055806b037a011c0ae801328ae07f2048c00b008e06f400981c902ba047c2168091068e0c1c0508145024650b40b3806d03f90c1e0098047023e10b400581bd02ba4e4c108c0a30132026c0fec10703fa0b940e541238392449c37681fc823f047c009804d0cd1047e04883470016199405581c90e5201ac17681068123011c0de82e08017076454b800b054e011c0de801316220244216849d0211024654b81bd1622)) (q (ReplayFast.packedGroup 6 0x1044005862b08ba2084117822d062e087c96b80490412143c333825f0ace04ec223936309da02c42fc80368123178c094406789b614ba013cc3d1896019c6214011819a001c01380110016022404680e901220284208801f04b6041c5b78347056a035c01a81790006514c0f38bb7282a046206bc00b019a001c0748b6f004e08ac96b8011011e0224046801f04b6041c2a282b50026035c0f093a5000605f40bf87670ec2119c0158c110b524f742cb8a9b116634ca06bc00b04560d1c25880d72912159c971854681230244336413b8aee181c107825e81d3002c066808d0112023c0088027003e001c31186c904b6041c5b7926b01d204ec33281e7290e217209dc545068a037409d853324e248c41e3927e81d3002c0468089003e1b24314862301d219942a340e984b6041c05484c9068a048406080dd0d6a00641ac8198819b009c005822f0022009c00f85450016188c31480ab1b063b9c9c98aef0856199406680a3020e026404d807506ce0b9429981c507c24ecc9ab819901d1071604c94ad0015066625d934081ef4a3c92a83971de1033600f80ae810301f420884eb25d204440968a9b0f6e2a14541825d14c9009e00380810016089c04782b5019a0b645b783272966035c0f093a502fe066407b9391004e000c275419997e20e1408c417f80164e945b7808d01120454050817d2722000c893417d8a8a2fc4119801904b60a1c131411596de06d206bcb6f00160234044808f00fa19b4a2981e7082206245db825b04c6505427580cf023204b454d80b1078a131406b8a82804f1ca42388027095d03360058081000e089c047807d056a0b6c2f185e728c2117425881e708221914323864d1faa13ac0c4948707a604445b48a91022a02c406640818016001c04080ab0cca08b409f842b08222bcc9c98d830bbe178c15a82d9014602bc083809901360c9c172821f03fe02b400c8119a5d20f141fa850704ba300c63f8cb503d2327a040c0ab08564e4c00880070016020409f94530146041c04c809b05ca2cb40749415176e079a074c37d00322172040c0ab085610449c98ee71b06004400382b500161834311862915de079c0c4948705f20b6405180af020e15040298099064e0b943ad870110e6006428c83c50a0e0092008c2df000f002c00888210102001c041c2e1003e0ec437b935e8103002c0be808f00fa0044315845d10420ad4009831704420b8407486f70bba4e940ad84110142198c0408671052a020c233803509720ff2041c6f70dea151415a83c90a521c540fa848d010609fc058811881031bdc37a82b5076202042378467039200ac60884ed0b2e02c44598ac70462343a0adc00b011a18ac22e80a90e520174013809b020e056c15d81210d1d03a6005808f0c5620845be866708222ba454b817f118203a4483417f801618ac0944007801618ac410866716560b843228647000d05f600580110c5604fc6c180ab10420b840be8663010105f6008800b0c5604fc41082e102530f8c3338645025104ee2768a9b09ca2a42085c0ab0cca05fa008c0112716042c008815d0b8e0ad40058b6f033201f40478089011a4e9412d934f038a104433180a105c252cc158830f09d6044408380cf084202ec172812f0cae0dac5f89417087e1af424684ed02761dec26284c6827714d409d8a5f154a2a2c53c83370c861dd4433413b82fa04ec06b87ad19aa0d8461641c7898a016a0e2c10b0332070e5b793a5036b009c13b4199821600445cd800b0156028c332809902e708b4104830f05c1050603b82088217004415a810b0312007c54b8141124224742088507098a097447c410b96de0044005810b02e6023c044808d04b6066417280dd05c2026c19c8347061e05e4113812f1656514c333941705322ba402c4199801605cc044808d04c505ce08580a32726026404d8536821702bc00581730cda12c40858089011a02842108262821705cc25880af0022004c77385490a8a14cc35a810a82e702bc008800b02e6089c9c54173801618a42a285330022004c6c18aef0146026c0d9838302172a5c1db85fb1de243e485683cb2525029624783eb0f45006625f84c502e5004615a800b03420294008856d0032007c08586f70dea4b345b78f57052a056c20886630cca04fc050808f29660c9c12f827505f60ae454d81f5055a125c05881571385056e008856d259a09da085c01f0312068415a8a971242241c0858141a79a002a011c57f031a008c1aa844f02ae09cc4c140a58342002c05285dd0bb21bd45b780af02b6198c3328267064e05fc0508089011a096c131819905ca1bd42ec8545269e01641bd8141282e16a454d8db083331514299842103920edc6d8417f845e002a0adc5d90156132452693a504ed033625c84bf1945029605280cd0cce1914258945307c6151400586f9015e0ffc1e98533028e0284044808d04c6096c22641478146048e03a889c819b03340524115a5d20f140cc83ee819b002c31186290cc208dc05982270d92151a059cd8301464e4c21280990136041c17286b8815f002c04794192726026404d8526814b002c1a68b6f0cda0854335801708c21dac287838e8093002c9c987fd045900c610f822c804b1dd444b400b80160a8400980250692012401882be812f0d7c0154031804a1024005c00b0026) (q (ReplayFast.packedGroup 6 0x2c001802d02b20234044836e805b000c016800b01220234044804502ba0dba05dc0c702f101d612f80a100160234044808f04ce0f3405d402d82260244016845d00160224001823f257a01d401940bb84b60db405d84a2822701140058091011e00b422e81130cc6000c9a781bf274a072484885d917e23d5c0f286d1026e07ca089c0030fd900b6022934f0bba176400580910006188c32f82270cca007c11c802d05d21324212840b06ba4a9c1e69481030e0ca40e0811e81d30efc66e407f953602c2022c045003e02440058089000608fa022c0910016000c1a48651044e08840ec80e9030a0eb4022922500fd03a604880030016089c0d4401180224ba448340d7803e0d5a022d1c923963a8c88880452199025604c820881234e4c001810c808b01142d5831880eb245447f890b03d2243a014cc451862016c4458a6c800f001c014405d95e22ccc5708b3100722bf2003c00727ea05ec2898c60809705ec1624047988a31b453683e702f61ddc5f24029848630a2003ca5b048628da001c00b0096000c31580290112023407481190bbe01740508007003e08ac13183b903324d7c3a68db90912044a003c02928ae012c001800b02324e9402e80a10b8e03a4047807d1042001c15a80130ca20c5c1108147033226944e78a1b11be26dc0bd86c50efa1a2408b8135273e08ca014c003001618ac22e804b0e4a06f40098651027e02440518d832726026404d810705ca0b0c06b85df15e63d5c117822d062e4b5c10485f10aee04ec35b94bd01820d5c014909100d216540cb87c32606187c80b83508007012c00580750bb60454044808d274a025400f826304b6000c02380cd09d5011e2648046812b012c03a8115274a176c2f19457000e52cc023866301420ac40cc818d1312025400182ac822b012c03a85df28ae002c05593930856199409f822d25ae02bc05181070132026c1b3810b85ca14cc44e4075809601d416f80d680eb012c005810b011a01d400f808904c6033c12d807d015e0b7c1a39457000e0ad4311862903ce0674a4384670d9209dc42e866109d60be40888082821701d40518099013602d69c9801f020e0b94161854681673f74839827922b1029e8fc8eb1072e479203ac04b05be01d406b408381062bb409a8793116d020e54f84bd152501d60258b6f05be0b64a2b8007001618a41138e1f15de028c6c18ee72726079c0fc80990136108c0838189176e0b942b88bad05ce2cb435d8533064e083442e8063951a201c10c8cf519ba1a1441f404b8016012c41080630106018c005804b1042515c00380130ca20b842ec86f50dee177403a8221274a056c331814707b605f405340758016012c41082e100c618ac09f83b115e60a02031c00b009618ac410800705c202d4094404b8016012c031801f068e02bc0858089011a01d43328663274a51fc170810b0dea05b203ac04b00c6070c08540638096515c003800b02de01d40c48a1f122a04fc04788df0a260e2c297827500c6057203ac04b16de171ca2b8007056a002c057807500fa0224046826304b6033c9a794b3274a045420880a10cc613ac05d842101660aec0d0830f0cae0ac4097836b17e2505c21f86bd091a13b40fa817302fe064c0cf8899038a2cca0facc2917ce309c5ec803917dd067e0b9817f03261fec44c81c51912324c0cf945e838b1dc434986e883271ecc416813d0fca2a220bfca9f19a6064c09e4173866e3134636805b187214ec32187e50ee22d9a03ac0af009605bc0058af30146026403a80b282df002c11384ee81670b841f6832680eb06845cd8172809701d4059834702de012ca2e86671faa0b82025c07502de19b4005808d011202cc00f825b096213ac2af808f28ae08ac96b817f094204b4297804a82ff199c0b7c0750166002c0468b870a8d051e0e4816e8167002c0468089011e515c00382270cda157c59584b10022098c050825b0176108433382bb15d2195c42f82990902120c2d2868a80eb001c00580b5016608bc00380b5016602bca2b800b0c4618a4773939315de028c083809901360b94a56807507c2359c11b40b5a8ae0042059c17f001602cc33386450c8e02d4170830f009102d6a2994570df20ffc1e98533028d02ce0bf800b28ae001c3118629016601d66c18ee72726041c051854906ce026404d8075152e0b945988b1f0a66130c05a40b3801618a470f8623034208dc19380b30cc209a41a6417f80160c6ca2b8007015e05f601989150486273a0b6c01f08e65224303825f019b00d401583a11a2d00460c48a971229001e003800b002218ac066808d0112117415a80e90232078402e80a102fe007c12d8263077206649af8767006a05b4256817c82ff002c9d2805d01421044074808f00fa20840de80130ca20c5c110816f02fe4ba40cc89af11a20a4c3e0419980160234044825b04c6000c0bc416f88ce00ac60894b10b2e065c45987c31a1e1f84129405d801603a4049805c8233002c04680890c562df459584b10142046400f935f0e9a096c1318489089904660058b7d014218ac33384b1011a0224047831703ce06243cc864d04c6005c22684a30fa207c4357829081d318ac5bb85e301220d3c7ea40cd80160044315813f000e0ad404880a302de05d404c809b020e0b9416180cc81af024c33340cd8156) (ReplayFast.packedGroup 6 0x2b720a6c20d0a5d05262ce8040828f12f455a413b8ba62f1a09bc0bb04dd04d61a480fc8257052c00f81ac825316e4032411f86e6047c779839b1d81047e1d4839d246504667918e58822b0bf40974113a5da489425484ab0b86410a085c5b90bd10396a2880e4820b29b46328c45034631b2080c14902f1030e00980c281fb000c40f40c3806623bc12289508177030c05d40f994d629cc533816114dd025e04b8468818f031c06182c904d90396273832681732b442498577077a114a04bc097049e09145e840b592961092057c339092a09ac53881ce812f311c1218bda812b066c3c440918e6e2c82041c09700fd019e19e853c80c7019c031824f146502062b785670bd101fe1608a9480cf2a04519824314b9018e519824514b101662bb8b28809b125c249851508a5012e379843d07a5004617d80108093007c0ed40478aee0592022c01304a100b63bc82ea802f192c22d40118192137a005c4ff0299001e24984970a3a114a001d457000601149c28003067a002c008808f011a03d4003862b002e19b45958667020e0284275844d0c0202f407284a301720c5c0404017800603d4022802d0092002c003862b000603d4008808d011e0cf42b2859b0172005c050804b09d5005e00580070c56000c07a8046800f00b400180f5002e004400580450c4618a4113801f0a060acc026800707be018c1f8404d8cca013200bc007000646e407a800b0022023c03e8045005a0cf400b866d0abe041c086841109d6086c06782b502220fc4041805900c707dc72681dd20ed0166193812d00fe13141774017800603d40058011008a00b419e80b50456018c21580a109d6092c331821b020e005c12f8bf1058e0a9c02c406383860042003c00301ea004419e800b015e13ac00380630c56041c05e806716564d7c040c4430e99019e00580070022000c19e80f5015e13ac031862b008a00b404a804880c7001c00f801100060cf407a80af09d60284215800b011a023c0228107043602f415d844d00c6188c31486610d92140c0fc81f3023e019c0d8828b0919018e003800301ea02bc022806328a60acc2158bb7014d018e0058007003e0044001833d01ea02bc2758107017a0aec022842b04364ce4050802d17e2005c0488058802f08ac1818062800f0044001833d01ea02bc050800b011a023c022802d044e001c18b808128a62cac33382b30c02298400b84a3020e1134072c1f10a36120c27140818016001c18b8011044e000c19e80f5015e13ac050808d011e011401680490b36012e08380bd03c61132003c00b0022089c001833d01ea02bc27581112372023c03e8045005a02d4a2993d5056a0c9c096808101ca0f7c0038b27146e2cc45998b0b0d86012a003c52f0226001c48d40e5988a001c57040b580160044001833d01ea02bc275842b2372023c022802d02ba041c99c83df017a100c19382bb05f603f4048c2a7012102be00180f50016011401680b5003e0d3400b80af0c4618a428182b316224f0c230838e815f000c07a8045005a02ba05ac00301ea0044022802d0016089c057c66d08e20acc026c04d27850256031859b0171024633181f280c72e6c0a0822a808f0114016800308e20fca008c04500060cf4005809101564e4c21591b90146026c04c80f90c5618a457781f90022041c10d836706fa08cc05782e50a66006405a8063044608341934025803e0b9c0a94011804a000c00580f90c464e4c0228629012a02ac8dc8411012200b400882b3031202ba008c2b5054e140c54b8010804b03e40558aef001618ac001833d0c464e4c0228629012a07e421580a30132026c77391b908220244080875b0e020acc5db80b5056a18341118327041a00940728f20804b011c54d92e9004a312a080c33d04be140c0c58849003d03e67738003067a4e4c0488045005a514c59582b3096615942b8828e81cb0d9c42e409581ca06241554091808a00b4001800b01564e4c215866502ba2e6c024859b0b3a08b411792d70146026c04c8209062a02e4085810680930bdc2f54045820a0124022809100060cf4369800b011e0284044818d011a03e40bc80c70576040408c80c701290406331813704bd025636985630df1012602280950cce002c03a8048812b041400180910da601140c6833d0016198c12f840b071a181c1164091820a000c07a8045067a002c0948045022a514c082842b000603d40c6802d067a002c04884eb018e0aec138857126720a7c07e810106f50246022811528a6000c07a802d067a002c04a856f0aee3b9c25980910fbd04560828045005a000c0058663173603d419e8115025301d4275811985e60bf4115411581ea0cf404a888709d5025611680950145041600180f5031a04540054075845a0bc411740458006002c0228089031a023407c86290c46140c19e81191172041405f82bb069a06c433080748233002c00180450112063404680f90c52188c281829f0232047e19e8661060213aa08cc00300160114044818d011a03e408ac34d012302fc083404588fe002c0018629022a02ac0c686230a060cf4330825f008a102c315809105fe08a208ac00b000603d4314818d0c46140c19e80ab0cc2102c12f82f50b4e041a089cef103ba4a3a048d2a90e4604aca5640458f1e077c00e92f2805b0a84001c0031586)))) (q (q (ReplayFast.packedGroup 6 0x7060ec81df072a077208cc0670232074c8574119823209ec74b839722e5066601f80dd01c606142b6836682a7040c0c69497022a078c0c28357049a0ab2005c03f01c62e1c240848701ba040c0c9819925c64e942c1856d00163644101820b05764d64001842f022604c40a9820516220b5c0dbc24901ed054e54b8153036104c60db813107560712005c07d00060a8416f82d903ce521ca5e80f703ca229419394510382016c25e8c63188229a462f8c5b0c2e002a0f2c249038304c40e083970389066677381850316062409f850d0716047416c88ee812b02540cc4115867606341798357055901dea4b81e3055a01dc08a41138226027a0f1d4510b4e15a496641df9d023c020eed09524ca09ec8bb41d987260eac08c81d59d2209ec76a41d384f646620e2d0b5253a09ec8ce41c1a2ea424c13d9260836f465c949827b215906c687c8ef1116642b20afc3391dce152205ccb3b16a613a45b04039861e01744ba8038805300a497480b88053016c0148c68807f4e549d2939502be041c0799391007e4b342b28381014f066c05341ab83a605ea0d1c4771579046608c83ab072639420afc15f05b2041c07980f106ea4cf4130946f0146124401f85690ada04dc15d826300de0472014c5cf0051057e0c9815e80c32b6c573806115c5057ea378375267a041c13080f101e64e440518491274a15942b4856d02be0e0409b82bb152e3c840b6419f80261bb20cdc37f07560e548f3416f82de1bb4059419994da13f463241938916168c9719394830f070472a40ad82e61aec056405980b212520bccb5916762d7c9638b5482df2d5c1f292e916c105b60098aa8829b053419341319cb63bf413d8e98818b031454d8aa109f62a62062c509018900b62a2802c824f000c48c403d807a113208dc4c1080d042e5548b5b02de2d8a069c01316b502ee05d826a818b144c0ec40b98a122992056cfdd050a41ca04ac4f10a1229aa041c77f1989019e58c8ef680c3264456f4059867609aa025c8650a590116022804b030e0b7c022804b0b3217942dc82768097047c022c0450096089c6c1840d0b32089c6c1873b0866105c16f85e88097011402580cd0819012e00f80450b32077c410805900c2012c044808d01420b7c12d81070cae0b94041844c8097011402c86f51b060b7c2da804a80c30b7c0854059808a01640308429019a16640334085848e2f52033c92d0bca16dc0f140618142166404680890bca16e4496801f085e0724a408127019a16642f285b70ae224b40e2843902f20ab496e80c504ae02e42884059925a16642f285b71b06012e21c80ac808b082c025805906720cfc4108beb05b60b44113822327263b9c05188650a922a5c222805109aa03540b6804480b3012c1058547044e088c6c18ee700ce034c21480a30236111402c809b012a01440cf81b70642135406a816d152e382403081970f8e1e84042813105ae05ec0c9832681a7034c2a3416d89aa165c2c592331d8a0e5490640d3844e06c2033c1a30a8d012e03380d3044e0ce49c98ee710ca088c410833f041606640cd811b088a012c54b81e502da135406a8595008b38240cb87c30fc2011411881ab042d066677384450331034e1a3806780ce151c1138d8327263b9c051809b0132075406980e7012e2194222804b0f1e12cc0b6853704261fc20eac2271dce360c9c98865088a07920d4c1dd07560e8490d406780ce068e1138745015b360c9c98ee710ca0a6a033c1830c4a18b4056873b00ce06240f380e6815b007c312862d157607a40568b11045202840ea40ad83d2189455d80bd03464e4c77382d3015a107a0d1c1e70352068a0f4c625157602f400f862d044a4e4c773800f05c2140c43281e388720a6a0efc1e107a907767658edd07123aea080c10102f2001412f40fb81f6100a033cabb03ba019c0f382e082cf12340b3845283ab075417040ad817a02b49ac41dd9576521c430806683b73b2413d8e8e83b313f467641d384d61a1c18541c9814250ba0e2c5990e6610ca0b3c7dd092d049e0b381270271070e0d880aa8377134c51d419986720b3421181e682df17440b74039945e28ec5188a2d007228f2069c0a301363b9c6c182d303ce034c0cc81bb0b86133a04ac04b012a0cec7af8326838307740e98e4e8337028c04d819a833306742338ee7033106fe3c8819483633dbc21741ad85ce098a025c059088a012c04a41a9844e007c02b82bb0b8a036422583e8834703649769486801f003c0f341a183ce0b4c266419f83ce0b54211419b888a06da0ccc4450845064e590830c830b0d5c051411f823e06140c9839f07563af20c9c18524460e84772404b8096504a0c3c10b04ed013e58881b315d2013c207402d805a1dd43bf8cf682c3026c1724125896a339a05ec02b006a0e841cf8d36815b007c31686250e72149428b80ad080a0cc4092933d017a0582085c599021506161d38399074a3b120a1c14302f105fe836915704f647820becbc125da0b820bdc6bb04de03c408340c9819213720b9d1fd22b209ec83940c7818e09ba074c01901d105be57c922b2016117c7f4416da5d62a749088397247d0596a1c823c82c30e040328015025d03fe1a080ff1c420e7c70b40ff87420eac7be409f81fe027c1bc415d8e8a4eda0adc6a70d5e08e20a9cae10972) (ReplayFast.packedGroup 6 0x21940da4011805600d4a5883a10225001605e84eb023d0006014801d02c6045c006899302d605a400b82e10dc203740818221011a0224105800b08aa000c00280810dea1bdc09c85e90ada0b9400888a508524d64080832724d611f4171885f212242640e88b89050600cc000803b07a22e547704001875e21bc73e8001046900ce5c4909103b6071413d83870fd100a600e8163022e00344c9816b02d2005c17080dd0206088404680890416002c001800501021bd437b81390bd2160c2b682e500860044452842926b21454080926b08fa217c8489099005201845164029828e07341e887c70f3a1a745c4827b1dc1004617086f7000602040b1899302d600a4246934f0022195c013cabb0791001608b8993082203740678221011201f4005800301ce009c452842926b2001424480711faa16943058236804f018c04b8111005224240e98131034a1aac0c84017803a040c00682b505be005c0f0802701ba040c08b808d0112082c00580030b5a0b941ab834d0cae0ab409c8467005630442f28597297222cc69d83d11a4d00a605b814c804f005c08b8089011a03740b481391326000c2d685e505ca160c2b4859b0cae52e4013805f064d009e08b80890006005c2d682e50086264c0b182210b8e06f4067820b00fa002c22a82e3062e04b4019842901b212649ac84ed08fa014c001802901f204f43d687af1096203c01c93f5004d014e02b806d1cae392472380531ca501b61d083f880af420c83f90392096014e99d879528d500a60a381cd0f7e1f1c418879d0d3a00a41e88ed728d63a4a019c42f013e050200bc1bd01ba045c11080890416002c22a835303ce06240ce82e5069a119c02981af00ae058c00b832705c604b40198429078201b42448483005f217484880d503524cec3ec87d310721efc0e68197005e2e2476184cb1d7d01b6005835310ba424406a8119037e06a2019c327025a045c0058003029a031401983dd239a024c0e4403381ee12342188119038e041200bc11701ba0d34044800b0006229418b842f025e146c0198483002e056a019c003091a1f6c06481c8803b003400e83c3061e208416e82d92722002c08b946f011a022400180a10176098c2b6857f0066069c11d867d0d66243c47c8127123a248448284ed0a721b0c66786590c7e20ca00ec117001a0234044801d04c6000c073401d822e003400ac08d0112000c16f8263031216b40f3400d800600340b4809901360054071812105ca062c04a811c802b0dd4006c11700f601b400682ad06720872006c11700f601b4005800d00de0054023811d05ba05b4054400d822e01bc036801d001a002c16c811d064619fc3cd8115092501ee08b82ed00f5051e0ed802f111d01ee08380f3267a002c08b939100f651bc02380fd05ba05f40c081b904020c4c00580030bda101454b9099028e21720bec0a9020e03cc0b6c1b3020e4e4400580030bda2a5c0b6817d07e2229421483912132051e009814703f505f62f6903f027616ca03dc2d906460cb40058003020e4cf402380f3170a02a4452842f02ce14c403d840e82cf51b400740d981b22fc40f34117822e2b0a09dc1a308ee04ea0aeca3f1452292c52784e91485054e0ae8634822f054c16e82d9272a03740718003022e22942f682d9059e000c0af8185152e062c19781d709ad045e0a9939501ba038c06782dd05b2000c05581850822069c11d8915024e23043bf83f7122609d448281170a12063a0a9d39501ba038c00580031dce06140c5818d003e0474022822c828314bc0b341139a2234fc11a8d0681f742641ec81a881cb036407d837b0ae24b22053c1e703120612023c10701ea011c0bd40a5a6b6029204ac2d9018501de00181c28017025403b800b021a03cc07882bb0ada4b8a04ac00b026a01dc00593a503d901de561800b801601dc043808b01c2098c0198189011e4e940f38a97024e09044774077801600fe0709394801700fc07180dd001602a41ab856d2599019e5708ae3082628b201ccbdf18e2091c62540299d3a397c13d8f02801700fc240848701ba038c0818b870016007c0c283570052525c03b822b040500a601f80e301ba002c00f818525c6159c2c18565274a0d5c0c98487170e1d3c240810300523644156806b040651fc172820b00ce029c001805700720e2c0d88ae715c6185c94d83ab1df5019e97185670aca4e943a7817306b6070401cc039068e039201cc0c528a20502014c0e301ba007c0c283570e9e104408182a105be0b640f3819d08ce0ab4035947f05ca050402b9451297a046401484290072066c0334039833603da014c095036d002e01f80e3170e120424380dd0326000c0a9800b03324b8c9d2856d005200e40898a97040a0b3c04b4113945a144c2848ae7114a2b8201cc03f01c62e1c06e84870902054c0cc810303264e9400592e30ada00a46c8820300d60b9405082ad022201f408c800300ae2a5c9ac803881cb10a40be837a80731044217811300720fc416e8b210e8e0394062403983a60b3c16e831d0071074e484850900c500a62088103056a0a8416f82d903ce0674233806b05ca015ca5e8029114a10a419394510232016c03384bd18c629a427f8c5a80cf000c1fa82070596019c393824717bd00a62088003023209240144119838204620e2c1d51ca1)) (q (ReplayFast.packedGroup 6 0x14054809b013a3d5c13b4007800e00240008dcb000a0f0a004c0050155001e002800127be0d9408f4005800a51bc00380011b96360a003c0090416001401a81710002000ca379497029200ac00580070bda1b84008846b074234fa003c10d0dee001c980400b805605c4086946f292e082c01a846702ea1d9c00081bd0146402495080c118224d040e685970f7e22cc4188d111a56115c3d381671a4500260028d8300024fbc05e4005800a1f9c0878001055e2b0a002c001000a4fbc0104005801600240018005258a03f2002c00b00120ad40008003000a028400682cf05ba0abc9c8810701e2003c9ac834701de004c0e780af027604cc667810b00b5003e00981cb0276042400e4005801600240008003001a0b3c16e815f152e00149ac8347261a004c559813b157a130c978400585ba004c002400d8016002407e400b80120004001800b0142022404682af04c64e4499e85750ada01942f480231042009a005c003008a00249ca8103001a17b496286f500ee10a49ac800b079208bc0078099006100360018045001a08ba007c529020100360068001272a4a840018045014610a404c822d043e4b5c28780ff01f62172006c0a300024e549508003008a00240b48099013a08b4117821f001a0b3c16e815f0a1e2a5c308885c801b087c00092a1020600343da81b3152e003c2878b68801f0004001804b001e006a006c0012542040c170800d00960062007c28912110036976845907bd0026000800f27de000400780a1055e0a8400a82df05b210440018009005a10a41579391020e03cc0b380f1267a0b7c16c8017002606ac019800d27ce4d64276817903de1cd401481a0805b02840008003005d0026000800f01420abc9c8810701e60a8400a816701e20b7c16c832d00124f9c21b935901de055c069832b039e0162004c00f0002028415780150542000c99e810727220b7c16c802d0012032c0bd875f023900b6079816705be00b2017c10701e24cf49c88017002606ac01d401990ba006407488070249003e000800f00434e4c161400f80ee10a40108037054200040018ee70146026c017800f05be0b64009803326b24d4c01c40338d6a00cc253403989da004c00782df08224f9c0bc81cf00661cd420a81a0806700cc0b940378042000c022822e8043008416c832d06461c5c16f82a100063b9c9c9854103ce0024065817b02ca0472010c2a10006028c0228375004201d48fa402180ee00849ac400f9eae003a010c0a30132000c022822d043e10a496b809b05be0b6400080ef0342143c0658209062e00dc019805b00d2008434880388067424407580328077129c20d80b2805f0dd40bd80bf0aee50e40d54029816a51ea00dcb1f16262c1c5658b1d15461e0c00d402780fe018c04b80d10745008661f808518ad007655e8aa9156628a408d8ab8800b000c09d82b50156104400082cf02be00140ae8a9715722acc08d8abc802f1d7c1848577018d003608e830480170a5c07640078aca0f5a002c05b01722aa2000c00101c2000c002808b010e023c13180c300020384002808b010e098c99480f100164e4402481510f4609d4087857f000e15d407a946f267a0dd404782d900420c9436f80a50e6e097c30080a8800b00fc000c001000600343da85ed000246e400080f5021a009c45280170016007406e8117001a000407a811f0852151c001804506a60014046820b08aa088419382e3022a04b410d8079012e039408c8ea910ba122424181a9005e0f440c34027802e000c00582b5019e045c00087b5001a03d408f80050822044403e890900c6074c05887b7031e1314041401d800203d419e8117002e038c101401780aa0002006c2a10003045c00680890002007c046825b0416002c001823f04c6011406e82e5069a005c00e92c50bda0204014822b1b724d3c32b82090606009a00ec0010016151a00bc00d0002007c08b808d0112098c06e834d007610a4452823f05be06f4172804306ae000c005804504b6082c11592d70a8e032c00481390d7608e49d08583002e0a34755906d028e007201dc1170002007c0068089047e0b7c046826301ba0d34172825b0416002c001842f037a010c00f83570006151c0f080090272027c35d85e50b06166c00b824902fe0e844a44017a0e63ac4056801c801b0034a3992bd267204d400b8001001604d40398182801b000400f8117001a1ca405484c9020e01ac0b0400d80020d1c07e80010016033400680e30206080c08b402d833e2172006c2d905be000400580032722041c02380f101e6059c00688a5030600249d0804c801b0ad4208801302dd0006000811700060034044823f06920564073401d832a1e3434e400d800200343828134801b0034191833b065a000408b800b0eaa1f9c99c82c7023a1e6c09b92b3091a1a0c0e78528802f04a4a4381ea801b043c000c1170016000c0008045001a040c0718c0904050036001800b000201140a94001822e002c001800d011a007408180dd00020ce416c82dd002e0ab41ab81a70009005e00e800d00020c3c41082dd05b203740678117011201f40018111132604bc20893ab002e17b42178a97086a1384027401780ce01740dd802d0349000600e800d0416005c000802982060b8408b86e100161154001800502ee1bdc0bd801109d6) (q (ReplayFast.packedGroup 4 0x406d947905be00d49ac801303950026a378002800f360c001c00500020024045800b021e002400280010006036c0958759007a007c0064003800a0024043808b0006007c1314003800a0024043808b000e000c131800f05be16b2007c0050012023c043808b0006052c0618262801b001404c809b05ce0dd2004c00d0012001400180a30132026c1ba80c305cd0026004800501463b9c04c809b004900260028009000a053c9ca400980120552006c007000a000400180a32726026404d93950292037c06d800d05ce15ec0ac800f15f6048a007c045027d002e06d800a800f0014007808f010e022c000800701b604ac1528759083a007c0d640078786003c050800500020054002800f011e021c04580030022098c083801f012a001c0734011801e001404780870116000c0f68010802b04ac01e401181860db2007c00f000a4e5406d80df01460014000800302d2026404d809d0fce0d5c012856d0afe193c1aa86b7012213d2007c005272a036c06f800f0146061404e857500a1003e0078005272a036c06f81850312063454b811911f1003e002939501b6037c053400d829e035c0a1400b825600f43ac80d68013036c06f80050006023c13e8184800f00149c981e703120512002c007001216740028001015201041ba4009800e) (ReplayFast.packedGroup 0 0x800500060ce4003808f01f900060019473000a001c04780030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34363 : (runProg 6 (evenMask 217) (s34363,get4 s34363 0) p34363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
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
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [30] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h30 h36 h38 h68 h72 h76 h82 h87 h88 h90 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34363 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R Z7153 u108 108),(R u1 Z4 1)⟩,⟨(R Z1070 u87 87),Z4680,(R Z7729 u30 30),(R Z1070 u87 87)⟩,⟨Z2006,(R Z5461 u87 87),Z2006,Z2006⟩,⟨(R u113 Z2738 113),(R Z6680 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u38 Z265 38),Z3829,(R Z7250 u82 82),(R u38 Z265 38)⟩,⟨Z1303,Z5145,(R Z7824 u108 108),Z1303⟩,⟨Z2171,Z5607,Z2171,Z2171⟩,⟨(R u113 Z2952 113),(R Z6785 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4203,Z7397,(R u79 Z557 79)⟩,⟨Z1492,Z5256,Z1492,Z1492⟩,⟨(R u38 Z2359 38),(R Z5958 u68 68),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3124,(R Z6882 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4380 u90 90),Z7608,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1815 u100 100),Z5357,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2540 113),(R Z6230 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),Z7000,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,(R Z7175 u82 82),(R u65 Z30 65)⟩,⟨Z1110,Z4720,(R Z7749 u108 108),Z1110⟩,⟨(R u38 (R u36 Z2042 36) 38),(R Z5499 u87 87),(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,⟨Z2781,(R Z6728 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z383 72),Z3873,(R Z7269 u82 82),(R u72 Z383 72)⟩,⟨Z1370,Z5189,Z1370,Z1370⟩,⟨Z2212,Z5731,Z2212,Z2212⟩,⟨Z2990,(R Z6819 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z647 79),Z4250,(R Z7442 u30 30),(R u79 Z647 79)⟩,⟨Z1546,Z5295,Z1546,Z1546⟩,⟨Z2386,(R Z5992 u68 68),Z2386,Z2386⟩,⟨(R u127 Z3166 127),(R Z6904 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z927,Z4448,Z7631,Z927⟩,⟨(R u36 Z1833 36),Z5394,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2573 113),Z6410,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3378,(R Z7027 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R Z7199 u82 82),(R u65 Z70 65)⟩,⟨(R u24 Z1186 24),(R Z5074 u90 90),Z7768,(R u24 Z1186 24)⟩,⟨Z2112,(R Z5536 u90 90),Z2112,Z2112⟩,⟨(R u63 Z2824 63),(R Z6746 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4122,Z7322,(R u65 Z441 65)⟩,⟨Z1403,(R (R Z5208 u87 87) u90 90),Z1403,Z1403⟩,⟨Z2254,Z5748,Z2254,Z2254⟩,⟨(R u63 Z3023 63),(R (R Z6843 u68 68) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z702,Z4286,(R Z7480 u108 108),Z702⟩,⟨(R u24 Z1623 24),(R Z5316 u87 87),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6028 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3221,(R Z6935 u30 30),Z3221,Z3221⟩⟩,⟨⟨Z972,Z4524,(R Z7668 u108 108),Z972⟩,⟨(R Z1919 u102 102),Z5412,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2634 113),Z6540,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,(R Z7052 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3765,(R Z7228 u82 82),(R u1 Z200 1)⟩,⟨Z1260,(R Z5101 u87 87),Z7793,Z1260⟩,⟨Z2145,(R Z5575 u90 90),Z2145,Z2145⟩,⟨Z2888,(R (R Z6763 u68 68) u82 82),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z498 76),Z4176,(R Z7357 u108 108),(R u76 Z498 76)⟩,⟨(R Z1442 u90 90),(R Z5231 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2341,Z5853,Z2341,Z2341⟩,⟨Z3071,(R Z6862 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z732 15),(R Z4326 u87 87),Z7589,(R u15 Z732 15)⟩,⟨Z1758,(R Z5336 u90 90),Z1758,Z1758⟩,⟨(R u49 Z2518 49),(R Z6152 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),Z6980,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z1005,Z4628,(R Z7696 u30 30),Z1005⟩,⟨(R u38 Z1939 38),(R Z5431 u87 87),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2688,Z6588,Z2688,Z2688⟩,⟨Z3547,Z7128,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z7159,(R u1 Z18 1)⟩,⟨(R Z1075 u87 87),Z4692,Z7734,(R Z1075 u87 87)⟩,⟨Z2025,(R Z5484 u87 87),Z2025,Z2025⟩,⟨(R u113 Z2745 113),Z6692,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3847,(R Z7254 u82 82),(R u72 Z276 72)⟩,⟨(R Z1310 u30 30),Z5168,(R Z7836 u108 108),(R Z1310 u30 30)⟩,⟨Z2181,Z5649,Z2181,Z2181⟩,⟨(R u113 Z2958 113),(R Z6791 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4212,Z7416,(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1496,Z5262,Z1496,Z1496⟩,⟨(R u38 Z2363 38),(R (R Z5964 u68 68) u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3128 63),Z6888,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4406 u90 90),(R Z7613 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1821 36),Z5362,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2544 49),Z6254,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,Z7006,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3683,(R Z7180 u82 82),Z35⟩,⟨(R (R Z1123 u82 82) u88 88),Z5057,Z7755,(R (R Z1123 u82 82) u88 88)⟩,⟨(R u72 Z2065 72),(R Z5505 u87 87),(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2792,(R Z6732 u68 68),Z2792,Z2792⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),Z3877,(R Z7276 u82 82),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨Z1381,(R Z5194 u90 90),Z1381,Z1381⟩,⟨(R Z2236 u108 108),Z5735,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3002,(R Z6828 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z658 79),(R Z4258 u90 90),Z7446,(R u79 Z658 79)⟩,⟨Z1550,Z5301,Z1550,Z1550⟩,⟨(R Z2395 u102 102),(R Z6000 u68 68),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3198,(R Z6908 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z940,Z4458,Z7644,Z940⟩,⟨(R u36 Z1837 36),Z5398,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2597 49),(R Z6494 u30 30),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,Z7032,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3726,(R (R Z7216 u30 30) u82 82),(R u1 Z102 1)⟩,⟨(R u24 Z1193 24),Z5081,Z7774,(R u24 Z1193 24)⟩,⟨Z2122,(R Z5540 u90 90),Z2122,Z2122⟩,⟨(R u127 Z2840 127),(R (R Z6751 u68 68) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4130 u87 87),Z7331,(R u65 Z450 65)⟩,⟨Z1412,(R Z5214 u87 87),Z1412,Z1412⟩,⟨Z2295,Z5752,Z2295,Z2295⟩,⟨(R u63 Z3035 63),(R Z6847 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z707,Z4296,Z7488,Z707⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5322 u87 87),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2475,Z6064,Z2475,Z2475⟩,⟨(R Z3225 u128 128),Z6942,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u24 Z977 24),Z4532,(R Z7679 u108 108),(R u24 Z977 24)⟩,⟨(R u38 Z1926 38),Z5416,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u36 Z2655 36),Z6556,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3496,Z7098,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3773,(R Z7235 u82 82),(R u1 Z213 1)⟩,⟨Z1280,(R Z5109 u90 90),Z7799,Z1280⟩,⟨Z2149,(R Z5581 u90 90),Z2149,Z2149⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z6769 u68 68),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z529 15),Z4184,Z7362,(R u15 Z529 15)⟩,⟨(R Z1468 u30 30),Z5235,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2345,Z5860,Z2345,Z2345⟩,⟨Z3093,(R (R Z6869 u68 68) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z748 79),(R Z4346 u87 87),Z7593,(R u79 Z748 79)⟩,⟨(R Z1763 u102 102),Z5340,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2527 113),(R Z6186 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),(R Z6986 u30 30),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z1020 u68 68) u82 82),Z4650,(R Z7706 u30 30),(R (R Z1020 u68 68) u82 82)⟩,⟨(R u38 Z1943 38),(R Z5440 u87 87),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2696 u100 100),Z6600,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3561,Z7134,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R Z7164 u108 108),(R u65 Z22 65)⟩,⟨(R u24 Z1080 24),Z4700,Z7740,(R u24 Z1080 24)⟩,⟨Z2030,(R Z5489 u87 87),Z2030,Z2030⟩,⟨(R u38 Z2761 38),(R (R Z6714 u68 68) u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R Z298 u102 102),Z3858,(R (R Z7260 u82 82) u108 108),(R Z298 u102 102)⟩,⟨Z1343,Z5177,(R Z7844 u108 108),Z1343⟩,⟨(R Z2185 u108 108),Z5688,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2977,(R Z6809 u68 68),Z2977,Z2977⟩⟩,⟨⟨Z618,Z4232,(R Z7429 u108 108),Z618⟩,⟨Z1529,Z5267,Z1529,Z1529⟩,⟨Z2367,(R Z5978 u68 68),Z2367,Z2367⟩,⟨(R u127 Z3151 127),Z6893,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z876,(R Z4413 u90 90),(R Z7618 u108 108),Z876⟩,⟨(R u36 Z1825 36),Z5368,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2548 49),Z6278,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3325,Z7010,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,(R Z7186 u82 82),(R u1 Z39 1)⟩,⟨(R u24 Z1130 24),Z5061,(R Z7759 u108 108),(R u24 Z1130 24)⟩,⟨Z2083,(R Z5517 u90 90),Z2083,Z2083⟩,⟨Z2801,(R (R Z6737 u30 30) u68 68),Z2801,Z2801⟩⟩,⟨⟨(R u1 Z411 1),Z3881,(R (R Z7285 u82 82) u108 108),(R u1 Z411 1)⟩,⟨Z1392,Z5200,Z1392,Z1392⟩,⟨Z2241,Z5739,Z2241,Z2241⟩,⟨Z3012,(R (R (R Z6834 u30 30) u68 68) u108 108),Z3012,Z3012⟩⟩,⟨⟨Z671,Z4264,Z7453,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5308,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2399 u102 102),(R (R Z6012 u68 68) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3203 u30 30),(R (R Z6912 u82 82) u108 108),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z963,Z4472,Z7652,Z963⟩,⟨(R u36 Z1844 36),Z5402,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u49 Z2610 49),(R Z6518 u30 30),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3454,(R Z7040 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R Z7220 u82 82),(R u65 Z127 65)⟩,⟨(R u24 (R Z1203 u8 8) 24),Z5087,(R Z7782 u108 108),(R u24 (R Z1203 u8 8) 24)⟩,⟨Z2134,(R Z5564 u90 90),Z2134,Z2134⟩,⟨Z2859,(R (R Z6755 u68 68) u82 82),Z2859,Z2859⟩⟩,⟨⟨Z478,Z4146,(R Z7345 u30 30),Z478⟩,⟨Z1427,(R Z5220 u87 87),Z1427,Z1427⟩,⟨Z2319,Z5825,Z2319,Z2319⟩,⟨(R u127 Z3050 127),(R Z6853 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z717,Z4302,Z7572,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5326 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2479,Z6088,Z2479,Z2479⟩,⟨(R u63 Z3232 63),(R Z6960 u30 30),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u24 Z982 24),Z4540,(R Z7688 u30 30),(R u24 Z982 24)⟩,⟨(R u38 Z1930 38),(R (R Z5420 u87 87) u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2665,Z6562,Z2665,Z2665⟩,⟨Z3506,(R Z7102 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3810,(R (R Z7241 u30 30) u82 82),(R u65 Z227 65)⟩,⟨(R Z1286 u90 90),(R Z5113 u90 90),(R Z7808 u108 108),(R Z1286 u90 90)⟩,⟨Z2155,(R Z5585 u90 90),Z2155,Z2155⟩,⟨(R u49 Z2917 49),(R Z6775 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4191,Z7370,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1478,Z5243,Z1478,Z1478⟩,⟨(R u38 Z2350 38),Z5869,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3097,(R (R Z6874 u68 68) u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z752 79),(R Z4356 u87 87),Z7599,(R u79 Z752 79)⟩,⟨(R u36 Z1772 36),Z5346,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2531 113),(R Z6196 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),Z6992,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z1025,Z4658,(R Z7712 u30 30),Z1025⟩,⟨(R u38 Z1948 38),(R Z5451 u87 87),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2700,Z6624,Z2700,Z2700⟩,⟨Z3569,(R Z7140 u108 108),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3652,Z7170,(R u65 Z26 65)⟩,⟨(R u24 Z1088 24),Z4712,Z7744,(R u24 Z1088 24)⟩,⟨(R u36 Z2035 36),(R Z5495 u87 87),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u38 Z2769 38),(R Z6722 u68 68),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3863,(R Z7264 u82 82),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1363,Z5183,(R Z7848 u108 108),Z1363⟩,⟨Z2189,Z5727,Z2189,Z2189⟩,⟨Z2984,(R Z6814 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z622 15),Z4242,(R Z7437 u30 30),(R u15 Z622 15)⟩,⟨Z1536,Z5290,Z1536,Z1536⟩,⟨Z2378,(R (R Z5988 u30 30) u68 68),Z2378,Z2378⟩,⟨(R u127 Z3162 127),Z6899,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z888,(R Z4418 u90 90),(R Z7624 u108 108),Z888⟩,⟨(R u36 Z1829 36),Z5372,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2568 113),Z6310,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3345,Z7015,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3704,(R Z7192 u82 82),(R u1 Z43 1)⟩,⟨Z1142,Z5070,Z7764,Z1142⟩,⟨Z2104,(R Z5528 u90 90),Z2104,Z2104⟩,⟨(R Z2805 u102 102),(R Z6741 u68 68),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3885,(R Z7291 u82 82),(R u1 Z426 1)⟩,⟨Z1396,Z5204,Z1396,Z1396⟩,⟨(R u36 Z2247 36),Z5743,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z3016 u90 90),(R Z6839 u68 68),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z694 u30 30),Z4270,(R Z7469 u108 108),(R Z694 u30 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5312,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6020 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3211,(R Z6916 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z967,Z4500,(R Z7662 u108 108),Z967⟩,⟨(R u38 Z1875 38),Z5406,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2623 113),Z6534,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3463,(R Z7045 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3761,(R Z7224 u82 82),(R Z139 u68 68)⟩,⟨Z1235,(R Z5091 u87 87),(R Z7789 u108 108),Z1235⟩,⟨Z2139,(R Z5570 u90 90),Z2139,Z2139⟩,⟨(R u24 Z2877 24),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z484,Z4168,(R Z7352 u30 30),Z484⟩,⟨(R u76 Z1437 76),(R Z5224 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2330,Z5841,Z2330,Z2330⟩,⟨(R u127 Z3061 127),(R (R Z6858 u68 68) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4314 u87 87) u90 90),(R (R Z7583 u30 30) u108 108),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5332 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2509 49),Z6106,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),Z6972,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u24 Z987 24),Z4548,(R (R Z7692 u30 30) u108 108),(R u24 Z987 24)⟩,⟨(R u38 Z1934 38),(R (R Z5427 u87 87) u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2678,Z6568,Z2678,Z2678⟩,⟨Z3524,(R Z7118 u30 30),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3823,(R (R Z7246 u30 30) u82 82),(R u65 Z238 65)⟩,⟨Z1296,Z5136,Z7813,Z1296⟩,⟨Z2162,Z5602,Z2162,Z2162⟩,⟨(R u113 Z2940 113),(R Z6780 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4198 u90 90),(R Z7388 u108 108),(R u79 Z550 79)⟩,⟨Z1482,Z5250,Z1482,Z1482⟩,⟨Z2355,Z5915,Z2355,Z2355⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z6878 u68 68),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z4364 u87 87),Z7604,(R (R u79 Z757 79) u80 80)⟩,⟨Z1809,Z5350,Z1809,Z1809⟩,⟨(R u113 Z2535 113),(R (R Z6216 u82 82) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),(R Z6996 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z1046,Z4668,(R (R Z7724 u30 30) u108 108),Z1046⟩,⟨Z1998,(R Z5457 u87 87),Z1998,Z1998⟩,⟨(R u113 Z2727 113),(R Z6654 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3575,Z7146,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,Z7156,(R u1 Z5 1)⟩,⟨(R Z1071 u87 87),Z4684,(R Z7730 u30 30),(R Z1071 u87 87)⟩,⟨Z2009,(R Z5462 u87 87),Z2009,Z2009⟩,⟨(R u113 Z2739 113),(R Z6682 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3830,(R Z7251 u82 82),(R u38 Z267 38)⟩,⟨Z1304,Z5146,(R Z7826 u108 108),Z1304⟩,⟨Z2172,Z5636,Z2172,Z2172⟩,⟨(R u113 Z2953 113),(R Z6786 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z594 76),Z4204,Z7411,(R u76 Z594 76)⟩,⟨Z1493,Z5257,Z1493,Z1493⟩,⟨Z2360,(R Z5959 u68 68),Z2360,Z2360⟩,⟨(R u63 Z3125 63),(R Z6883 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4394 u90 90),Z7609,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,Z5359,Z1817,Z1817⟩,⟨Z2541,Z6242,Z2541,Z2541⟩,⟨(R u63 Z3274 63),Z7001,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,(R Z7176 u82 82),(R u65 Z31 65)⟩,⟨Z1111,Z4724,Z7751,Z1111⟩,⟨(R u38 Z2044 38),(R Z5501 u87 87),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2783,(R Z6729 u68 68),Z2783,Z2783⟩⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),Z3874,(R Z7270 u82 82),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨Z1371,Z5190,Z1371,Z1371⟩,⟨Z2214,Z5732,Z2214,Z2214⟩,⟨Z2992,(R (R Z6824 u68 68) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z648 79),Z4252,(R Z7443 u30 30),(R u79 Z648 79)⟩,⟨(R Z1547 u90 90),Z5296,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2387,(R Z5994 u68 68),Z2387,Z2387⟩,⟨Z3175,(R Z6905 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z935,Z4452,Z7632,Z935⟩,⟨(R u36 Z1834 36),Z5395,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2575 113),Z6412,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3412,(R Z7028 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R Z7200 u82 82),Z88⟩,⟨(R u24 Z1187 24),Z5075,(R Z7771 u108 108),(R u24 Z1187 24)⟩,⟨Z2115,(R Z5537 u90 90),Z2115,Z2115⟩,⟨(R u63 Z2826 63),(R Z6747 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4124,Z7324,(R u65 Z446 65)⟩,⟨Z1405,(R Z5209 u87 87),Z1405,Z1405⟩,⟨(R u36 Z2256 36),Z5749,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3024 63),(R Z6844 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z704,Z4288,(R Z7481 u108 108),Z704⟩,⟨(R Z1629 u30 30),(R Z5319 u87 87),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6034 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3222,Z6936,Z3222,Z3222⟩⟩,⟨⟨Z973,Z4526,Z7672,Z973⟩,⟨(R Z1920 u102 102),Z5413,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2635 113),Z6544,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,(R Z7071 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3767,(R Z7229 u82 82),(R u1 Z201 1)⟩,⟨Z1273,(R Z5102 u90 90),Z7794,Z1273⟩,⟨Z2146,(R Z5576 u90 90),Z2146,Z2146⟩,⟨Z2891,(R Z6766 u68 68),Z2891,Z2891⟩⟩,⟨⟨(R u76 Z500 76),Z4178,Z7359,(R u76 Z500 76)⟩,⟨Z1447,(R Z5232 u90 90),Z1447,Z1447⟩,⟨Z2342,Z5854,Z2342,Z2342⟩,⟨Z3075,(R (R Z6864 u68 68) u108 108),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z735 15),(R Z4328 u87 87),Z7590,(R u15 Z735 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5337 u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2524 49),Z6160,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),Z6981,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4636,(R Z7697 u30 30),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u38 Z1940 38),(R Z5432 u87 87),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2691,Z6590,Z2691,Z2691⟩,⟨Z3553,Z7131,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,Z7160,(R u65 Z19 65)⟩,⟨Z1076,Z4694,(R Z7736 u108 108),Z1076⟩,⟨Z2027,(R Z5485 u87 87),Z2027,Z2027⟩,⟨Z2750,Z6704,Z2750,Z2750⟩⟩,⟨⟨(R u72 Z284 72),Z3848,(R Z7255 u82 82),(R u72 Z284 72)⟩,⟨(R Z1311 u30 30),Z5170,Z7841,(R Z1311 u30 30)⟩,⟨Z2182,Z5658,Z2182,Z2182⟩,⟨Z2961,(R Z6792 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4222,(R Z7418 u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1497,Z5264,Z1497,Z1497⟩,⟨Z2364,(R Z5966 u68 68),Z2364,Z2364⟩,⟨(R u63 Z3137 63),(R Z6890 u30 30),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4408 u90 90),Z7614,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1822 36),Z5365,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2545 49),Z6270,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,Z7007,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R (R Z7183 u82 82) u108 108),(R u1 Z36 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5058 u87 87),Z7756,(R (R Z1124 u82 82) u88 88)⟩,⟨(R u72 Z2066 72),(R Z5506 u87 87),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨Z2794,(R Z6733 u68 68),Z2794,Z2794⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),Z3878,(R Z7277 u82 82),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88)⟩,⟨Z1388,Z5195,Z1388,Z1388⟩,⟨(R Z2237 u108 108),Z5736,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3003,(R (R Z6829 u30 30) u68 68),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z659 79),(R Z4259 u90 90),(R Z7448 u108 108),(R u79 Z659 79)⟩,⟨(R Z1551 u90 90),Z5302,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R Z2396 u102 102),(R Z6006 u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R Z3199 u30 30),(R Z6909 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z941,Z4464,Z7646,Z941⟩,⟨(R u36 Z1838 36),Z5399,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2598 49),(R Z6496 u30 30),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3424,Z7034,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R Z7217 u82 82),(R u1 Z104 1)⟩,⟨(R u24 Z1195 24),Z5084,Z7775,(R u24 Z1195 24)⟩,⟨Z2125,(R Z5541 u90 90),Z2125,Z2125⟩,⟨(R u127 Z2846 127),(R (R Z6752 u68 68) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4134 u90 90),(R Z7332 u30 30),(R u65 Z452 65)⟩,⟨Z1416,(R Z5215 u87 87),Z1416,Z1416⟩,⟨Z2300,Z5821,Z2300,Z2300⟩,⟨(R u63 Z3037 63),(R Z6848 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z714,Z4297,(R Z7567 u30 30),Z714⟩,⟨Z1659,(R Z5323 u87 87),Z1659,Z1659⟩,⟨Z2476,Z6072,Z2476,Z2476⟩,⟨(R Z3226 u128 128),Z6943,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨Z978,Z4534,(R Z7680 u108 108),Z978⟩,⟨(R u38 Z1927 38),Z5417,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2656,Z6558,Z2656,Z2656⟩,⟨Z3498,Z7099,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3774,(R Z7236 u82 82),(R u65 Z221 65)⟩,⟨(R Z1282 u90 90),(R Z5110 u90 90),Z7801,(R Z1282 u90 90)⟩,⟨Z2150,(R Z5582 u90 90),Z2150,Z2150⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z6770 u68 68),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z530 15),Z4188,(R Z7365 u108 108),(R u15 Z530 15)⟩,⟨(R Z1469 u30 30),Z5236,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2347,Z5864,Z2347,Z2347⟩,⟨Z3094,(R Z6871 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z749 79),(R Z4348 u87 87),Z7594,(R u79 Z749 79)⟩,⟨Z1765,Z5341,Z1765,Z1765⟩,⟨(R u113 Z2528 113),(R (R Z6190 u30 30) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),(R Z6989 u30 30),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z1021 u68 68) u88 88),Z4652,(R Z7708 u30 30),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u38 Z1944 38),(R Z5441 u87 87),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2697 u100 100),Z6604,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3563,Z7135,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R Z7165 u108 108),(R u65 Z23 65)⟩,⟨Z1082,Z4704,Z7741,Z1082⟩,⟨(R u38 (R u36 Z2031 36) 38),(R Z5490 u87 87),(R u38 (R u36 Z2031 36) 38),(R u38 (R u36 Z2031 36) 38)⟩,⟨Z2762,(R Z6716 u68 68),Z2762,Z2762⟩⟩,⟨⟨Z300,Z3859,(R Z7261 u82 82),Z300⟩,⟨Z1355,Z5179,(R Z7845 u108 108),Z1355⟩,⟨(R Z2186 u108 108),Z5704,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2978,(R Z6810 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z619 15),Z4234,Z7433,(R u15 Z619 15)⟩,⟨Z1530,Z5285,Z1530,Z1530⟩,⟨(R u38 Z2368 38),(R Z5980 u68 68),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3152 127),Z6895,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z877,(R Z4414 u90 90),Z7620,Z877⟩,⟨(R u36 Z1826 36),Z5369,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2549 49),Z6282,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,(R Z7011 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3699,(R Z7189 u82 82),(R u1 Z40 1)⟩,⟨(R u24 Z1133 24),Z5062,(R Z7760 u108 108),(R u24 Z1133 24)⟩,⟨Z2084,(R Z5518 u90 90),Z2084,Z2084⟩,⟨(R Z2802 u102 102),(R Z6738 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R (R Z7286 u82 82) u108 108),(R u1 Z414 1)⟩,⟨Z1393,Z5201,Z1393,Z1393⟩,⟨Z2243,Z5740,Z2243,Z2243⟩,⟨(R Z3013 u90 90),(R (R Z6836 u30 30) u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z689,Z4266,(R Z7456 u108 108),Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5309,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2400 u102 102),(R Z6014 u68 68),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3208,(R Z6913 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R Z964 u87 87),Z4488,Z7653,(R Z964 u87 87)⟩,⟨Z1871,Z5403,Z1871,Z1871⟩,⟨Z2619,(R Z6524 u30 30),Z2619,Z2619⟩,⟨Z3456,(R (R Z7042 u30 30) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R Z7221 u82 82),(R u65 Z128 65)⟩,⟨(R u24 (R Z1205 u8 8) 24),(R (R Z5088 u87 87) u90 90),Z7784,(R u24 (R Z1205 u8 8) 24)⟩,⟨Z2135,(R Z5566 u90 90),Z2135,Z2135⟩,⟨(R u24 Z2872 24),(R (R Z6756 u68 68) u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z479,Z4148,(R Z7349 u30 30),Z479⟩,⟨(R u76 Z1428 76),(R Z5221 u87 87),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2326,Z5833,Z2326,Z2326⟩,⟨(R u127 Z3051 127),(R Z6854 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z718 u80 80),Z4304,Z7576,(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5327 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6092,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨(R u63 Z3233 63),Z6962,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u24 Z983 24),Z4542,(R Z7689 u30 30),(R u24 Z983 24)⟩,⟨(R u38 Z1931 38),(R (R Z5423 u87 87) u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u36 Z2666 36),Z6563,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3517,Z7104,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3813,(R (R (R Z7243 u30 30) u82 82) u108 108),(R u65 Z232 65)⟩,⟨Z1287,(R Z5114 u90 90),(R Z7809 u108 108),Z1287⟩,⟨Z2156,(R Z5586 u90 90),Z2156,Z2156⟩,⟨(R u49 Z2920 49),(R Z6776 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4192,Z7374,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1479,Z5244,Z1479,Z1479⟩,⟨Z2351,Z5870,Z2351,Z2351⟩,⟨Z3101,(R (R Z6875 u68 68) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z753 79),(R Z4358 u87 87),(R Z7600 u108 108),(R u79 Z753 79)⟩,⟨(R u36 Z1773 36),Z5347,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2532 113),(R Z6202 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),Z6993,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z1038,Z4660,(R Z7714 u30 30),Z1038⟩,⟨(R u38 Z1950 38),(R Z5452 u87 87),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u49 Z2706 49),(R Z6634 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3570,Z7142,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,Z7171,(R u65 Z27 65)⟩,⟨(R u24 Z1089 24),Z4714,Z7745,(R u24 Z1089 24)⟩,⟨(R u36 Z2036 36),(R Z5496 u87 87),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u38 Z2770 38),(R Z6723 u68 68),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3864,(R Z7266 u82 82),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1364,Z5186,Z7849,Z1364⟩,⟨Z2191,Z5728,Z2191,Z2191⟩,⟨Z2986,(R Z6815 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z630 15),Z4244,(R (R Z7439 u30 30) u108 108),(R u15 Z630 15)⟩,⟨Z1540,Z5291,Z1540,Z1540⟩,⟨Z2380,(R Z5989 u68 68),Z2380,Z2380⟩,⟨(R u127 Z3163 127),Z6900,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z889,Z4426,(R Z7626 u108 108),Z889⟩,⟨(R u36 Z1830 36),Z5390,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2569 113),Z6312,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3352,(R Z7017 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3706,(R Z7193 u82 82),(R u1 Z45 1)⟩,⟨Z1155,Z5071,Z7765,Z1155⟩,⟨Z2107,(R Z5530 u90 90),Z2107,Z2107⟩,⟨Z2806,(R (R Z6743 u68 68) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R Z7292 u82 82),(R u65 Z434 65)⟩,⟨Z1398,Z5205,Z1398,Z1398⟩,⟨Z2248,Z5745,Z2248,Z2248⟩,⟨(R Z3017 u90 90),(R Z6840 u68 68),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z695 u30 30),Z4271,Z7471,(R Z695 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5313 u87 87) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6022 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3212,Z6919,Z3212,Z3212⟩⟩,⟨⟨(R Z969 u87 87),Z4502,Z7665,(R Z969 u87 87)⟩,⟨Z1897,Z5408,Z1897,Z1897⟩,⟨(R u113 Z2624 113),Z6535,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,(R Z7046 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3762,(R Z7225 u82 82),(R u36 Z151 36)⟩,⟨Z1236,(R Z5098 u87 87),(R Z7790 u108 108),Z1236⟩,⟨Z2140,(R Z5572 u90 90),Z2140,Z2140⟩,⟨(R u24 Z2878 24),(R (R Z6760 u68 68) u82 82),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u76 Z486 76),Z4170,Z7353,(R u76 Z486 76)⟩,⟨Z1438,(R Z5227 u90 90),Z1438,Z1438⟩,⟨Z2331,Z5846,Z2331,Z2331⟩,⟨(R u127 Z3062 127),(R Z6859 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4316 u87 87) u90 90),(R Z7584 u30 30),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5333 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2510 49),(R Z6128 u30 30),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),Z6973,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u24 Z988 24),Z4550,(R Z7693 u30 30),(R u24 Z988 24)⟩,⟨(R u38 Z1935 38),(R (R Z5428 u87 87) u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2680,Z6572,Z2680,Z2680⟩,⟨Z3525,(R Z7122 u30 30),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3826,(R (R Z7247 u30 30) u82 82),(R u65 Z239 65)⟩,⟨Z1297,Z5140,Z7815,Z1297⟩,⟨Z2167,Z5604,Z2167,Z2167⟩,⟨(R u113 Z2943 113),(R (R Z6782 u30 30) u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4200 u90 90),(R Z7391 u108 108),(R u79 Z551 79)⟩,⟨Z1483,Z5251,Z1483,Z1483⟩,⟨(R u38 Z2356 38),(R Z5954 u68 68),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3119 u128 128),(R Z6879 u68 68),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4366 u87 87),Z7605,(R u15 Z761 15)⟩,⟨(R Z1812 u100 100),Z5351,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2536 113),(R Z6218 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),Z6997,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z1048,Z4672,(R (R Z7725 u30 30) u108 108),Z1048⟩,⟨Z2001,(R Z5458 u87 87),Z2001,Z2001⟩,⟨(R u113 Z2731 113),Z6664,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3578,(R Z7147 u108 108),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,Z7157,(R u1 Z6 1)⟩,⟨(R Z1072 u87 87),Z4686,(R Z7732 u30 30),(R Z1072 u87 87)⟩,⟨Z2019,(R Z5463 u87 87),Z2019,Z2019⟩,⟨(R u113 Z2743 113),(R Z6686 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3831,(R (R Z7252 u82 82) u108 108),(R Z268 u8 8)⟩,⟨Z1308,Z5147,(R Z7834 u108 108),Z1308⟩,⟨Z2179,Z5639,Z2179,Z2179⟩,⟨(R u113 Z2955 113),(R (R Z6788 u68 68) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z4206,(R Z7412 u30 30),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨Z1494,Z5260,Z1494,Z1494⟩,⟨Z2361,(R Z5960 u68 68),Z2361,Z2361⟩,⟨(R u63 Z3126 63),(R Z6884 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4400 u90 90),Z7611,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1819 36),Z5360,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2542 49),Z6246,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,Z7003,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R (R Z7177 u30 30) u82 82),(R u65 Z32 65)⟩,⟨Z1112,Z4730,Z7752,Z1112⟩,⟨(R u36 Z2047 36),(R Z5503 u87 87),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2788,(R Z6730 u68 68),Z2788,Z2788⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3875,(R (R Z7273 u82 82) u108 108),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1375,Z5192,Z1375,Z1375⟩,⟨Z2229,Z5733,Z2229,Z2229⟩,⟨Z2994,(R Z6826 u68 68),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z656 79),(R Z4254 u87 87),Z7444,(R u79 Z656 79)⟩,⟨(R Z1548 u90 90),Z5297,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2390,(R Z5996 u68 68),Z2390,Z2390⟩,⟨Z3177,(R (R Z6906 u30 30) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z936,Z4454,(R Z7642 u30 30),Z936⟩,⟨(R u36 Z1835 36),Z5396,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2593 u82 82),(R Z6430 u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3417,(R Z7029 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R Z7201 u82 82),(R u1 Z91 1)⟩,⟨(R u24 Z1189 24),Z5076,Z7772,(R u24 Z1189 24)⟩,⟨Z2116,(R Z5538 u90 90),Z2116,Z2116⟩,⟨(R u127 Z2834 127),(R (R Z6748 u68 68) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4126,Z7325,(R u65 Z447 65)⟩,⟨Z1407,(R Z5210 u87 87),Z1407,Z1407⟩,⟨(R u36 Z2259 36),Z5750,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3025 63),(R Z6845 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z705,Z4292,(R Z7482 u108 108),Z705⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5320 u87 87),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2454,(R Z6060 u30 30),Z2454,Z2454⟩,⟨Z3223,Z6937,Z3223,Z3223⟩⟩,⟨⟨Z974,Z4528,(R Z7673 u108 108),Z974⟩,⟨(R Z1922 u102 102),Z5414,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2636 113),Z6546,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,(R Z7096 u30 30),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3769,(R Z7231 u82 82),(R u1 Z206 1)⟩,⟨Z1274,(R Z5104 u90 90),Z7795,Z1274⟩,⟨Z2147,(R Z5577 u90 90),Z2147,Z2147⟩,⟨Z2897,(R Z6767 u68 68),Z2897,Z2897⟩⟩,⟨⟨(R Z510 u90 90),Z4180,Z7360,(R Z510 u90 90)⟩,⟨Z1464,(R Z5233 u90 90),Z1464,Z1464⟩,⟨Z2343,Z5857,Z2343,Z2343⟩,⟨Z3085,(R Z6866 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z741 15),(R Z4338 u87 87),Z7591,(R u15 Z741 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5338 u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2525 113),(R Z6170 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),(R Z6982 u30 30),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z4640,(R (R Z7700 u30 30) u108 108),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z1941 38),(R Z5435 u87 87),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2694 u100 100),Z6593,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3557,(R Z7132 u108 108),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z7161,(R u65 Z20 65)⟩,⟨(R u24 Z1077 24),Z4696,Z7738,(R u24 Z1077 24)⟩,⟨Z2028,(R Z5486 u87 87),Z2028,Z2028⟩,⟨Z2753,Z6708,Z2753,Z2753⟩⟩,⟨⟨(R u72 Z285 72),Z3849,(R Z7256 u82 82),(R u72 Z285 72)⟩,⟨(R Z1314 u30 30),Z5174,Z7842,(R Z1314 u30 30)⟩,⟨(R Z2183 u108 108),Z5659,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2965,(R (R Z6807 u30 30) u68 68),Z2965,Z2965⟩⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),Z4224,Z7421,(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108)⟩,⟨Z1499,Z5265,Z1499,Z1499⟩,⟨(R u38 Z2365 38),(R Z5968 u68 68),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3139 63),Z6891,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4410 u90 90),Z7615,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1823 36),Z5366,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2546 49),(R Z6274 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3322,Z7008,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3686,(R Z7184 u82 82),(R u1 Z37 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5059 u90 90),Z7757,(R (R Z1125 u82 82) u88 88)⟩,⟨(R u72 Z2076 72),(R Z5508 u87 87),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2797,(R Z6735 u68 68),Z2797,Z2797⟩⟩,⟨⟨Z406,Z3879,(R (R Z7283 u82 82) u108 108),Z406⟩,⟨Z1389,Z5196,Z1389,Z1389⟩,⟨(R Z2238 u108 108),Z5737,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3005,(R (R Z6830 u30 30) u68 68),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z660 79),(R Z4260 u90 90),Z7450,(R u79 Z660 79)⟩,⟨(R Z1552 u90 90),Z5306,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2397,(R Z6008 u68 68),Z2397,Z2397⟩,⟨(R Z3200 u30 30),(R Z6910 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z951,Z4468,(R Z7647 u108 108),Z951⟩,⟨(R u36 Z1839 36),Z5400,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u49 Z2607 49),(R (R Z6514 u30 30) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3451,Z7035,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z113,Z3735,(R Z7218 u82 82),Z113⟩,⟨(R u24 Z1197 24),Z5085,(R Z7777 u108 108),(R u24 Z1197 24)⟩,⟨Z2131,(R Z5562 u90 90),Z2131,Z2131⟩,⟨(R u127 Z2849 127),(R (R (R Z6753 u30 30) u68 68) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z455,Z4140,(R Z7338 u108 108),Z455⟩,⟨Z1425,(R Z5218 u87 87),Z1425,Z1425⟩,⟨Z2317,Z5823,Z2317,Z2317⟩,⟨(R u127 Z3045 127),(R Z6849 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z715,Z4298,Z7568,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5324 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2477,(R Z6082 u108 108),Z2477,Z2477⟩,⟨(R Z3227 u128 128),Z6944,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨Z980,Z4536,(R Z7681 u108 108),Z980⟩,⟨(R u38 Z1928 38),(R (R Z5418 u87 87) u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u36 Z2661 36),Z6560,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3500,Z7100,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3787,(R (R Z7238 u30 30) u82 82),(R u65 Z225 65)⟩,⟨(R Z1283 u90 90),(R Z5111 u90 90),Z7806,(R Z1283 u90 90)⟩,⟨Z2151,(R Z5583 u90 90),Z2151,Z2151⟩,⟨(R (R Z2911 u88 88) u128 128),(R Z6771 u68 68),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z531 15),Z4189,Z7367,(R u15 Z531 15)⟩,⟨(R Z1470 u30 30),Z5239,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2348,Z5865,Z2348,Z2348⟩,⟨Z3095,(R Z6872 u68 68),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z750 79),(R Z4350 u87 87),Z7596,(R u79 Z750 79)⟩,⟨(R u36 Z1770 36),Z5344,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2529 113),(R (R Z6192 u30 30) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3262 127),(R Z6990 u30 30),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z4654,(R Z7710 u30 30),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R u38 Z1945 38),(R Z5442 u87 87),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R Z2698 u100 100),(R Z6610 u108 108),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3564,Z7136,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R Z7166 u108 108),(R u65 Z24 65)⟩,⟨Z1083,Z4708,Z7742,Z1083⟩,⟨(R u38 Z2032 38),(R Z5491 u87 87),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u38 Z2765 38),(R (R Z6720 u30 30) u68 68),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u15 Z317 15),Z3860,(R Z7262 u82 82),(R u15 Z317 15)⟩,⟨Z1356,Z5180,(R Z7846 u108 108),Z1356⟩,⟨Z2187,Z5725,Z2187,Z2187⟩,⟨Z2980,(R Z6812 u68 68),Z2980,Z2980⟩⟩,⟨⟨(R u15 Z620 15),Z4238,(R Z7434 u30 30),(R u15 Z620 15)⟩,⟨Z1534,Z5288,Z1534,Z1534⟩,⟨Z2375,(R Z5982 u68 68),Z2375,Z2375⟩,⟨(R u127 Z3153 127),(R Z6896 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z886,(R Z4415 u90 90),Z7622,Z886⟩,⟨(R u36 Z1827 36),Z5370,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2550 49),Z6286,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3328,Z7012,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3701,(R Z7190 u82 82),(R u1 Z41 1)⟩,⟨(R u24 Z1135 24),Z5066,(R Z7761 u108 108),(R u24 Z1135 24)⟩,⟨Z2089,(R Z5519 u90 90),Z2089,Z2089⟩,⟨(R Z2803 u102 102),(R Z6739 u68 68),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3883,(R Z7287 u82 82),(R u1 Z415 1)⟩,⟨Z1394,Z5202,Z1394,Z1394⟩,⟨(R u36 Z2244 36),Z5741,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R Z3014 u90 90),(R (R Z6837 u30 30) u68 68),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z692 u30 30),Z4268,Z7458,(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5310,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6016 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3209,(R Z6914 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R Z965 u87 87),Z4492,(R Z7655 u108 108),(R Z965 u87 87)⟩,⟨(R u38 Z1873 38),Z5404,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2621 113),(R Z6532 u30 30),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3458,(R Z7043 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R (R Z7222 u82 82) u108 108),(R u65 Z129 65)⟩,⟨(R u24 (R Z1207 u8 8) 24),(R Z5089 u87 87),(R Z7787 u108 108),(R u24 (R Z1207 u8 8) 24)⟩,⟨Z2136,(R Z5568 u90 90),Z2136,Z2136⟩,⟨(R u24 Z2874 24),(R (R Z6757 u68 68) u82 82),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R Z481 u12 12),Z4162,(R Z7350 u30 30),(R Z481 u12 12)⟩,⟨Z1429,(R Z5222 u90 90),Z1429,Z1429⟩,⟨Z2328,Z5837,Z2328,Z2328⟩,⟨(R u127 Z3056 127),(R Z6855 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4306,Z7577,(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5328 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6096,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨(R u63 Z3237 63),Z6965,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z984,Z4544,(R Z7690 u30 30),Z984⟩,⟨(R u38 Z1932 38),(R (R Z5424 u87 87) u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u36 Z2667 36),Z6564,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3519,Z7106,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3816,(R (R Z7244 u30 30) u82 82),(R u65 Z233 65)⟩,⟨Z1290,Z5116,(R Z7810 u108 108),Z1290⟩,⟨Z2157,Z5600,Z2157,Z2157⟩,⟨(R u49 Z2921 49),(R Z6777 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4194 u87 87),(R Z7378 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1480,Z5245,Z1480,Z1480⟩,⟨Z2352,Z5871,Z2352,Z2352⟩,⟨Z3106,(R (R Z6876 u68 68) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z754 79),(R Z4360 u87 87),Z7601,(R u79 Z754 79)⟩,⟨Z1784,Z5348,Z1784,Z1784⟩,⟨(R u113 Z2533 113),(R Z6210 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),Z6994,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z1044,Z4662,(R Z7716 u30 30),Z1044⟩,⟨Z1977,(R Z5453 u87 87),Z1977,Z1977⟩,⟨(R u49 Z2707 49),Z6640,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,Z7143,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3658,Z7172,(R u65 Z28 65)⟩,⟨(R u24 Z1092 24),Z4716,Z7746,(R u24 Z1092 24)⟩,⟨Z2038,(R Z5497 u87 87),Z2038,Z2038⟩,⟨(R u38 Z2773 38),(R (R Z6726 u68 68) u108 108),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3866,(R (R Z7267 u82 82) u108 108),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1366,Z5187,Z7850,Z1366⟩,⟨Z2192,Z5729,Z2192,Z2192⟩,⟨Z2987,(R Z6816 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z634 15),Z4246,(R Z7440 u30 30),(R u15 Z634 15)⟩,⟨Z1541,Z5292,Z1541,Z1541⟩,⟨Z2381,(R Z5990 u68 68),Z2381,Z2381⟩,⟨(R u127 Z3164 127),(R Z6901 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z917,Z4428,Z7627,Z917⟩,⟨(R u36 Z1831 36),Z5391,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2570 113),(R Z6330 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3357,Z7020,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R Z7195 u82 82),(R u65 Z66 65)⟩,⟨(R u24 Z1183 24),Z5072,Z7766,(R u24 Z1183 24)⟩,⟨Z2108,(R Z5534 u90 90),Z2108,Z2108⟩,⟨(R u63 Z2814 63),(R Z6744 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3930,(R Z7296 u30 30),(R u65 Z437 65)⟩,⟨Z1399,Z5206,Z1399,Z1399⟩,⟨(R u36 Z2250 36),Z5746,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3018,(R Z6841 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z696 u30 30),Z4272,Z7472,(R Z696 u30 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5314 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6024 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3213,Z6929,Z3213,Z3213⟩⟩,⟨⟨Z970,Z4508,Z7666,Z970⟩,⟨Z1911,Z5409,Z1911,Z1911⟩,⟨(R u113 Z2632 113),Z6536,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,(R (R Z7048 u82 82) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3763,(R Z7226 u82 82),(R u36 Z157 36)⟩,⟨Z1241,(R Z5099 u87 87),Z7791,Z1241⟩,⟨Z2142,(R Z5573 u90 90),Z2142,Z2142⟩,⟨Z2880,(R (R Z6761 u68 68) u82 82),Z2880,Z2880⟩⟩,⟨⟨(R u76 Z489 76),Z4172,Z7355,(R u76 Z489 76)⟩,⟨(R u76 Z1439 76),(R Z5229 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2339,Z5848,Z2339,Z2339⟩,⟨(R u127 Z3063 127),(R Z6860 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4318 u87 87),(R Z7587 u30 30),(R u15 Z728 15)⟩,⟨Z1712,(R Z5334 u90 90),Z1712,Z1712⟩,⟨(R u49 Z2511 49),Z6130,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),Z6974,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u24 Z989 24),Z4552,(R Z7694 u30 30),(R u24 Z989 24)⟩,⟨(R u38 Z1936 38),(R (R Z5429 u87 87) u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2684,(R Z6582 u108 108),Z2684,Z2684⟩,⟨Z3536,(R (R Z7123 u30 30) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z247,Z3827,(R Z7248 u82 82),Z247⟩,⟨Z1298,Z5142,Z7817,Z1298⟩,⟨Z2169,Z5605,Z2169,Z2169⟩,⟨(R u113 Z2946 113),(R Z6783 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4201,Z7394,(R u79 Z555 79)⟩,⟨Z1490,Z5254,Z1490,Z1490⟩,⟨(R u38 Z2357 38),(R Z5956 u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6880 u68 68),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4374 u90 90),Z7606,(R u15 Z762 15)⟩,⟨(R Z1813 u100 100),Z5352,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2537 113),(R Z6222 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),Z6998,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z1049,Z4676,(R (R Z7726 u30 30) u108 108),Z1049⟩,⟨Z2002,(R Z5459 u87 87),Z2002,Z2002⟩,⟨(R u113 Z2732 113),(R Z6674 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3579,Z7150,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R Z7158 u108 108),(R u1 Z12 1)⟩,⟨Z1074,Z4688,Z7733,Z1074⟩,⟨Z2024,(R Z5481 u87 87),Z2024,Z2024⟩,⟨(R u113 Z2744 113),(R Z6688 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3842,(R Z7253 u82 82),(R u72 Z275 72)⟩,⟨(R Z1309 u30 30),Z5166,(R Z7835 u108 108),(R Z1309 u30 30)⟩,⟨Z2180,Z5648,Z2180,Z2180⟩,⟨(R u113 Z2956 113),(R Z6790 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),Z4210,Z7413,(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108)⟩,⟨Z1495,Z5261,Z1495,Z1495⟩,⟨(R u38 Z2362 38),(R (R Z5962 u68 68) u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3127 63),Z6886,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4402 u90 90),Z7612,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1820 36),Z5361,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2543 49),(R Z6250 u30 30),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,(R Z7004 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R Z7178 u82 82),(R u65 Z34 65)⟩,⟨Z1122,Z4732,(R Z7754 u108 108),Z1122⟩,⟨Z2064,(R Z5504 u87 87),Z2064,Z2064⟩,⟨Z2790,(R (R Z6731 u68 68) u82 82),Z2790,Z2790⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3876,(R Z7275 u82 82),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1376,(R Z5193 u87 87),Z1376,Z1376⟩,⟨Z2235,Z5734,Z2235,Z2235⟩,⟨Z2997,(R Z6827 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z657 79),(R Z4256 u87 87),Z7445,(R u79 Z657 79)⟩,⟨(R Z1549 u90 90),Z5299,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2393,(R Z5998 u68 68),Z2393,Z2393⟩,⟨Z3194,(R Z6907 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z938,Z4456,Z7643,Z938⟩,⟨(R u36 Z1836 36),Z5397,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2594,(R Z6432 u108 108),Z2594,Z2594⟩,⟨Z3418,(R Z7030 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,(R Z7215 u82 82),(R u1 Z92 1)⟩,⟨(R u24 Z1191 24),Z5077,Z7773,(R u24 Z1191 24)⟩,⟨Z2121,(R Z5539 u90 90),Z2121,Z2121⟩,⟨(R u127 Z2837 127),(R (R Z6749 u68 68) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4128,Z7329,(R u65 Z449 65)⟩,⟨Z1409,(R Z5211 u87 87),Z1409,Z1409⟩,⟨(R Z2265 u12 12),Z5751,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u63 Z3031 63),(R Z6846 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z706,Z4294,Z7486,Z706⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5321 u87 87),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2465,Z6062,Z2465,Z2465⟩,⟨(R Z3224 u128 128),Z6939,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u24 Z976 24),Z4530,(R Z7678 u108 108),(R u24 Z976 24)⟩,⟨(R u38 Z1925 38),Z5415,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2647,(R Z6552 u108 108),Z2647,Z2647⟩,⟨Z3495,Z7097,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3771,(R (R Z7233 u82 82) u108 108),(R u1 Z211 1)⟩,⟨Z1277,(R Z5107 u90 90),Z7796,Z1277⟩,⟨Z2148,(R Z5579 u90 90),Z2148,Z2148⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R Z6768 u30 30) u68 68),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z512,Z4182,Z7361,Z512⟩,⟨Z1465,(R Z5234 u90 90),Z1465,Z1465⟩,⟨Z2344,Z5858,Z2344,Z2344⟩,⟨Z3087,(R Z6868 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z747 79),(R Z4342 u87 87),(R Z7592 u108 108),(R u79 Z747 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5339 u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2526 113),(R Z6174 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),(R Z6983 u30 30),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z4648,(R Z7702 u30 30),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R u38 Z1942 38),(R Z5439 u87 87),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2695,Z6595,Z2695,Z2695⟩,⟨Z3560,Z7133,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z7162,(R u65 Z21 65)⟩,⟨(R u24 Z1079 24),Z4698,Z7739,(R u24 Z1079 24)⟩,⟨Z2029,(R Z5487 u87 87),Z2029,Z2029⟩,⟨(R u38 Z2756 38),(R Z6713 u68 68),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u72 Z287 72),Z3854,(R Z7257 u82 82),(R u72 Z287 72)⟩,⟨Z1341,Z5176,(R Z7843 u108 108),Z1341⟩,⟨(R Z2184 u108 108),Z5661,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2969,(R Z6808 u68 68),Z2969,Z2969⟩⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),Z4230,Z7422,(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108)⟩,⟨Z1528,Z5266,Z1528,Z1528⟩,⟨(R u38 Z2366 38),(R Z5970 u68 68),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3140 63),Z6892,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z875,(R Z4412 u90 90),Z7617,Z875⟩,⟨(R u36 Z1824 36),Z5367,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2547 49),(R Z6276 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,Z7009,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,(R Z7185 u82 82),(R u1 Z38 1)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5060,Z7758,(R (R Z1128 u82 82) u88 88)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5510 u90 90),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2800 u102 102),(R Z6736 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z408 1),Z3880,(R (R Z7284 u82 82) u108 108),(R u1 Z408 1)⟩,⟨Z1390,Z5197,Z1390,Z1390⟩,⟨(R Z2240 u108 108),Z5738,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3008,(R (R Z6831 u30 30) u68 68),Z3008,Z3008⟩⟩,⟨⟨Z669,Z4262,Z7451,Z669⟩,⟨Z1553,Z5307,Z1553,Z1553⟩,⟨(R Z2398 u102 102),(R (R Z6010 u68 68) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3201 u30 30),(R Z6911 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z953,Z4470,Z7650,Z953⟩,⟨(R u36 Z1843 36),Z5401,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u49 Z2609 49),(R (R Z6516 u30 30) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3452,Z7036,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R Z7219 u82 82),(R u65 Z126 65)⟩,⟨(R u24 Z1200 24),Z5086,Z7779,(R u24 Z1200 24)⟩,⟨Z2133,(R Z5563 u90 90),Z2133,Z2133⟩,⟨(R Z2855 u87 87),(R (R Z6754 u68 68) u82 82),(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨Z459,Z4142,(R Z7343 u30 30),Z459⟩,⟨(R u76 Z1426 76),(R Z5219 u87 87),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2318,Z5824,Z2318,Z2318⟩,⟨(R u127 Z3049 127),(R (R Z6851 u68 68) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z716,Z4300,Z7569,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5325 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2478,(R Z6084 u108 108),Z2478,Z2478⟩,⟨(R Z3229 u128 128),Z6945,(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨(R u24 Z981 24),Z4538,Z7687,(R u24 Z981 24)⟩,⟨(R u38 Z1929 38),(R (R Z5419 u87 87) u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u36 Z2664 36),Z6561,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3501,Z7101,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3794,(R (R Z7240 u30 30) u82 82),(R u65 Z226 65)⟩,⟨(R Z1285 u90 90),(R Z5112 u90 90),Z7807,(R Z1285 u90 90)⟩,⟨Z2152,(R Z5584 u90 90),Z2152,Z2152⟩,⟨Z2912,(R (R Z6774 u68 68) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R Z536 u12 12),Z4190,Z7368,(R Z536 u12 12)⟩,⟨(R Z1471 u30 30),Z5240,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2349,Z5868,Z2349,Z2349⟩,⟨Z3096,(R Z6873 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z751 79),(R Z4354 u87 87),Z7597,(R u79 Z751 79)⟩,⟨(R u36 Z1771 36),Z5345,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2530 113),(R Z6194 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z6991 u30 30),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z1023,Z4656,(R Z7711 u30 30),Z1023⟩,⟨(R u38 Z1946 38),(R Z5450 u87 87),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R Z2699 u100 100),Z6620,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3566,Z7137,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7168,(R u65 Z25 65)⟩,⟨Z1086,Z4710,(R Z7743 u108 108),Z1086⟩,⟨(R u38 Z2033 38),(R Z5492 u87 87),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u38 Z2767 38),(R Z6721 u68 68),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3861,(R Z7263 u82 82),(R u15 Z320 15)⟩,⟨Z1362,Z5181,(R Z7847 u108 108),Z1362⟩,⟨(R Z2188 u108 108),Z5726,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2981,(R (R Z6813 u68 68) u108 108),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z621 15),Z4240,(R Z7436 u30 30),(R u15 Z621 15)⟩,⟨Z1535,Z5289,Z1535,Z1535⟩,⟨Z2377,(R (R Z5986 u30 30) u68 68),Z2377,Z2377⟩,⟨(R u127 Z3154 127),Z6898,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z887,(R Z4416 u90 90),(R Z7623 u108 108),Z887⟩,⟨(R u36 Z1828 36),Z5371,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2551 49),Z6290,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3342,Z7014,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,(R (R Z7191 u30 30) u82 82),(R u1 Z42 1)⟩,⟨Z1141,Z5069,(R Z7762 u108 108),Z1141⟩,⟨Z2090,(R Z5520 u90 90),Z2090,Z2090⟩,⟨(R Z2804 u102 102),(R Z6740 u68 68),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u1 Z424 1),Z3884,(R Z7290 u82 82),(R u1 Z424 1)⟩,⟨Z1395,Z5203,Z1395,Z1395⟩,⟨Z2245,Z5742,Z2245,Z2245⟩,⟨(R Z3015 u90 90),(R (R Z6838 u30 30) u68 68),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z693,Z4269,Z7459,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5311,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6018 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3210,(R Z6915 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R Z966 u87 87),Z4498,Z7658,(R Z966 u87 87)⟩,⟨(R u38 Z1874 38),Z5405,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2622 113),Z6533,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3460,(R Z7044 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R Z7223 u82 82),(R u65 Z130 65)⟩,⟨(R u24 (R Z1208 u8 8) 24),(R Z5090 u87 87),(R Z7788 u108 108),(R u24 (R Z1208 u8 8) 24)⟩,⟨Z2138,(R Z5569 u90 90),Z2138,Z2138⟩,⟨(R u24 Z2875 24),(R (R Z6758 u68 68) u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z483 u12 12),Z4164,(R Z7351 u30 30),(R Z483 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5223 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2329,Z5839,Z2329,Z2329⟩,⟨(R u127 Z3057 127),(R Z6857 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z721 u80 80),Z4308,(R Z7578 u30 30),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5329 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),(R Z6102 u82 82),(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,⟨(R u63 Z3238 63),Z6970,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z986,Z4546,(R Z7691 u30 30),Z986⟩,⟨(R u38 Z1933 38),(R (R Z5426 u87 87) u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2669,Z6566,Z2669,Z2669⟩,⟨Z3521,(R Z7113 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3817,(R (R Z7245 u30 30) u82 82),(R u65 Z237 65)⟩,⟨Z1292,Z5123,(R Z7811 u108 108),Z1292⟩,⟨Z2158,Z5601,Z2158,Z2158⟩,⟨(R u49 Z2932 49),(R Z6778 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4196 u87 87),Z7382,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1481,Z5246,Z1481,Z1481⟩,⟨(R u38 Z2353 38),Z5872,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3112,(R (R Z6877 u68 68) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z755 79),(R Z4362 u87 87),Z7602,(R u79 Z755 79)⟩,⟨Z1785,Z5349,Z1785,Z1785⟩,⟨(R u113 Z2534 113),(R (R Z6214 u82 82) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),Z6995,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z1045,Z4664,(R Z7722 u30 30),Z1045⟩,⟨Z1978,(R Z5456 u87 87),Z1978,Z1978⟩,⟨(R u49 Z2719 49),Z6644,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3574,Z7144,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3661,(R Z7173 u82 82),(R u65 Z29 65)⟩,⟨Z1095,Z4718,Z7747,Z1095⟩,⟨(R u38 (R u36 Z2041 36) 38),(R Z5498 u87 87),(R u38 (R u36 Z2041 36) 38),(R u38 (R u36 Z2041 36) 38)⟩,⟨Z2775,(R Z6727 u68 68),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z344 79),Z3868,(R Z7268 u82 82),(R u79 Z344 79)⟩,⟨Z1369,Z5188,Z7852,Z1369⟩,⟨Z2193,Z5730,Z2193,Z2193⟩,⟨Z2989,(R Z6817 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z646 79),Z4248,(R Z7441 u30 30),(R u79 Z646 79)⟩,⟨Z1542,Z5294,Z1542,Z1542⟩,⟨Z2384,(R Z5991 u68 68),Z2384,Z2384⟩,⟨(R u127 Z3165 127),(R Z6902 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z922,Z4446,Z7629,Z922⟩,⟨(R u36 Z1832 36),Z5393,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2572 113),(R Z6408 u30 30),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3375,Z7026,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R (R Z7197 u82 82) u108 108),(R u65 Z68 65)⟩,⟨(R u24 Z1184 24),(R Z5073 u87 87),Z7767,(R u24 Z1184 24)⟩,⟨Z2110,(R Z5535 u90 90),Z2110,Z2110⟩,⟨(R u63 Z2815 63),(R Z6745 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3962,(R Z7321 u30 30),(R u65 Z440 65)⟩,⟨Z1401,Z5207,Z1401,Z1401⟩,⟨(R u36 Z2253 36),Z5747,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3019 63),(R Z6842 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4282,Z7473,(R Z697 u30 30)⟩,⟨Z1606,(R Z5315 u87 87),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6026 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3220,Z6931,Z3220,Z3220⟩⟩,⟨⟨(R u24 Z971 24),Z4522,Z7667,(R u24 Z971 24)⟩,⟨(R Z1918 u102 102),Z5410,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2633 113),Z6538,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,(R Z7050 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3764,(R (R Z7227 u30 30) u82 82),(R (R Z162 u8 8) u12 12)⟩,⟨Z1259,(R Z5100 u87 87),Z7792,Z1259⟩,⟨Z2144,(R Z5574 u90 90),Z2144,Z2144⟩,⟨Z2886,(R (R Z6762 u68 68) u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u76 Z496 76),Z4174,Z7356,(R u76 Z496 76)⟩,⟨(R u76 Z1440 76),(R Z5230 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2340,Z5852,Z2340,Z2340⟩,⟨Z3068,(R Z6861 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z731 15),(R Z4322 u87 87),Z7588,(R u15 Z731 15)⟩,⟨(R u38 (R u36 Z1723 36) 38),(R Z5335 u90 90),(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R u49 Z2514 49),(R Z6150 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R Z6977 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z990,Z4624,(R Z7695 u30 30),Z990⟩,⟨(R u38 Z1937 38),(R (R Z5430 u87 87) u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2686,(R Z6584 u108 108),Z2686,Z2686⟩,⟨Z3545,(R Z7127 u30 30),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u38 Z256 38),Z3828,(R Z7249 u82 82),(R u38 Z256 38)⟩,⟨Z1302,Z5144,(R Z7823 u108 108),Z1302⟩,⟨Z2170,Z5606,Z2170,Z2170⟩,⟨(R u113 Z2947 113),(R Z6784 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4202,Z7396,(R u79 Z556 79)⟩,⟨Z1491,Z5255,Z1491,Z1491⟩,⟨Z2358,(R Z5957 u68 68),Z2358,Z2358⟩,⟨(R (R Z3122 u108 108) u128 128),(R Z6881 u68 68),(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4378 u90 90),(R Z7607 u108 108),(R u15 Z768 15)⟩,⟨(R Z1814 u100 100),Z5356,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2538 113),(R Z6226 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),Z6999,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z1058,Z4678,(R Z7728 u30 30),Z1058⟩,⟨Z2004,(R Z5460 u87 87),Z2004,Z2004⟩,⟨(R u113 Z2733 113),(R Z6678 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3585,Z7151,Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34363 ok34363)
