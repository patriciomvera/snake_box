import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s21624 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 878304193193394216) (lf 90117) (lf 90117)) (node (lf 56628003282983) (lf 1080966172666970156) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388872717) (lf 8707628891700623392780) (lf 44535388872717) (lf 44535388872717)) (lf 68727329235005)) (node (node (lf 5033517067) (lf 1135009371618508858) (lf 5033517067) (lf 5033517067)) (node (lf 59926403915789) (lf 1080977167783411788) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510733373595) (lf 90165322743844) (lf 121510733373595) (lf 121510733373595)) (lf 3490073)) (node (node (lf 10134659219) (lf 927820693847523344) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 846770194809847850) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15638257863) (lf 13288128580) (lf 15638257863) (lf 15638257863)) (lf 3342667)) (node (node (lf 121506840682637) (lf 783712102706954268) (lf 121506840682637) (lf 121506840682637)) (node (lf 516151) (lf 1099008064269221996) (lf 516151) (lf 516151)) (node (lf 13577380161132323242064) (lf 1062958370958999622) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 138549404860483))) (node (node (node (lf 1597579) (lf 107215269134380) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 819750795330633774) (lf 1384489) (lf 1384489)) (node (lf 113813011087502) (lf 909804095509397516) (lf 113813011087502) (lf 113813011087502)) (lf 1139548161054703804)) (node (node (lf 24740957888517) (lf 119857706909772) (lf 24740957888517) (lf 24740957888517)) (node (lf 1071961176664227982) (lf 1135039055815114836) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839492372788973043788) (lf 127554489745446) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 3260709)) (node (node (lf 10182981046451145187332) (lf 102258474057752) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1515703) (lf 1564752) (lf 1515703) (lf 1515703)) (node (lf 1925227) (lf 14764703824) (lf 1925227) (lf 1925227)) (lf 3473751)) (node (node (lf 778267) (lf 1134992876326453276) (lf 778267) (lf 778267)) (node (lf 106115624272032) (lf 6567788562548890320904) (lf 106115624272032) (lf 106115624272032)) (lf 16846315731) (lf 927848735286345744))) (node (node (node (lf 11074084997) (lf 878304193596047406) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 837769591886659638) (lf 101716168319113) (lf 101716168319113)) (node (lf 102158438020456222141603906) (lf 101165002326036) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2023663)) (node (node (lf 5301739535) (lf 138551552344150) (lf 5301739535) (lf 5301739535)) (node (lf 12416606373) (lf 1062924286098661384) (lf 12416606373) (lf 12416606373)) (node (lf 1990885) (lf 134151828045866) (lf 1990885) (lf 1990885)) (lf 3457327)) (node (node (lf 10330428900450345598996) (lf 1135009369000722456) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399648939) (lf 1062954527768805432) (lf 103916399648939) (lf 103916399648939)) (node (lf 62129722466349) (lf 1098979471933341752) (lf 62129722466349) (lf 62129722466349)) (lf 3178861)) (node (node (lf 2214830105) (lf 819747496258879528) (lf 2214830105) (lf 2214830105)) (node (lf 7047012421) (lf 134149546344456) (lf 7047012421) (lf 7047012421)) (lf 2023543) (lf 102265520603160))) (node (node (node (lf 1677795333) (lf 927848737836482614) (lf 1677795333) (lf 1677795333)) (node (lf 90068884478223274941366282) (lf 1080966172667117626) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308438262509879364) (lf 6789167521225479897124) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3293453)) (node (node (lf 10035389073414974177288) (lf 79169937834000) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16443220117) (lf 891794096455729172) (lf 16443220117) (lf 16443220117)) (node (lf 7047258181) (lf 111063023042616) (lf 7047258181) (lf 7047258181)) (lf 3408193)) (node (node (lf 33537050976269) (lf 756690504942682140) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221912093) (lf 111063492853834) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449731119) (lf 909835981346619460) (lf 7449731119) (lf 7449731119)) (lf 3449251)) (node (node (lf 417827) (lf 1134999473396285480) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 8560181037701221892104) (lf 129207314800843) (lf 129207314800843)) (lf 8389615675) (lf 819744752848519196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107213658685480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1080969471201902636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59929625468997) (lf 9395798028) (lf 59929625468997) (lf 59929625468997)) (lf 114852675792889672658288700)) (node (node (lf 13624254603) (lf 107215269298240) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 138546787287116) (lf 25841409253391) (lf 25841409253391)) (node (lf 1126020317460381850) (lf 1062939679261327396) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3440925)) (node (node (lf 12013723795) (lf 981863889644470288) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 945860936517435434) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577781959) (lf 14764703812) (lf 16577781959) (lf 16577781959)) (lf 3440975)) (node (node (lf 121508719730829) (lf 837755297698627612) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564855) (lf 630578719186059272) (lf 1564855) (lf 1564855)) (node (lf 132507124990184) (lf 1099008059235991632) (lf 132507124990184) (lf 132507124990184)) (lf 756694357259911184))) (node (node (node (lf 1089541) (lf 113262784528428) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 7600923345159537033262) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465229) (lf 909804095912099852) (lf 5436465229) (lf 5436465229)) (lf 1056891)) (node (node (lf 81000834017453136196747268) (lf 138551552344140) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 63225878470707) (lf 12818571332) (lf 63225878470707) (lf 63225878470707)) (node (lf 16980353181) (lf 7305739406784581795878) (lf 16980353181) (lf 16980353181)) (lf 3260711)) (node (node (lf 1237015) (lf 131948911886360) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 15570821224) (lf 12953526441) (lf 12953526441)) (node (lf 16040960235) (lf 120960372670546) (lf 16040960235) (lf 16040960235)) (lf 3391835)) (node (node (lf 86441664369572614215221262) (lf 1134992876326518812) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 8707628889501600137224) (lf 1630403) (lf 1630403)) (lf 2007157) (lf 1080971122617221136))) (node (node (node (lf 2617319431) (lf 107214061273134) (lf 2617319431) (lf 2617319431)) (node (lf 828755251310133384) (lf 927841584568451126) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 133055068520594) (lf 120956211920916) (lf 133055068520594) (lf 133055068520594)) (lf 8658067569)) (node (node (lf 9731956875) (lf 1135039060579942512) (lf 9731956875) (lf 9731956875)) (node (lf 12685041813) (lf 846753702135431180) (lf 12685041813) (lf 12685041813)) (node (lf 1990887) (lf 9002839863767970807850) (lf 1990887) (lf 1990887)) (lf 3277107)) (node (node (lf 6107144219) (lf 113254932774936) (lf 6107144219) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 111057050353732) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 110016824868412175078228012) (lf 8117513249515194957880) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3375473)) (node (node (lf 4362346521) (lf 837761895305265192) (lf 4362346521) (lf 4362346521)) (node (lf 7047012361) (lf 7748461248061741924360) (lf 7047012361) (lf 7047012361)) (lf 2023607) (lf 113262784528408))) (node (node (node (lf 2751668233) (lf 1080971125167358006) (lf 2751668233) (lf 2751668233)) (node (lf 1053944579064422562) (lf 1135009369000935482) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12617996332616565440534) (lf 101166076067876) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3440913)) (node (node (lf 79724190736521) (lf 819734302656217104) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675520901268) (lf 990896931314827284) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 7315693605) (lf 127555697705016) (lf 7315693605) (lf 7315693605)) (lf 3522881)) (node (node (lf 85837127537679366701088780) (lf 783712100156801052) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953559227) (lf 115461539381328) (lf 12953559227) (lf 12953559227)) (node (lf 16175194287) (lf 111056043720772) (lf 16175194287) (lf 16175194287)) (lf 3416479)) (node (node (lf 1466531) (lf 864786790262095916) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 81373255860236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16980599003) (lf 89620667269148)))) (node (node (node (node (lf 1335429) (lf 1134999476013858856) (lf 1335429) (lf 1335429)) (node (lf 100616656707719) (lf 138546787221548) (lf 100616656707719) (lf 100616656707719)) (node (lf 100344827939109294114947140) (lf 115458116829196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139105067180253)) (node (node (lf 13624369291) (lf 1080971125838446656) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 1080983764853276748) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133398294557) (lf 6789167522324991524902) (lf 51133398294557) (lf 51133398294557)) (lf 3359007)) (node (node (lf 14161436819) (lf 85767007469592) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 12819300408) (lf 1515577) (lf 1515577)) (node (lf 7584161833) (lf 13288210502) (lf 7584161833) (lf 7584161833)) (lf 3162451)) (node (node (lf 8117414155484147122316) (lf 864776895462899740) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806208975238779568160) (lf 7748299118475156291592) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1990771) (lf 878297594512916496))) (node (node (node (lf 1409392645) (lf 119857706909740) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999397) (lf 95663149383726) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465169) (lf 1062926485121794060) (lf 5436465169) (lf 5436465169)) (lf 1007735)) (node (node (lf 702640716170477700) (lf 1080977173353726030) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12550856883) (lf 738665112055087112) (lf 12550856883) (lf 12550856883)) (node (lf 778319) (lf 103365502009386) (lf 778319) (lf 778319)) (lf 3260715)) (node (node (lf 5838675991) (lf 864786790262095896) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 860288695843356722) (lf 1531963) (lf 1531963)) (node (lf 16040943819) (lf 134155183489116) (lf 16040943819) (lf 16040943819)) (lf 3539291)) (node (node (lf 1564833) (lf 864783491727196200) (lf 1564833) (lf 1564833)) (node (lf 97926681115943859833552900) (lf 9127362568) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1675407238955302996) (lf 107212852920344))) (node (node (node (lf 11208302727) (lf 107214061355054) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468488) (lf 7600923351756606799930) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672045651) (lf 828743700665794580) (lf 64327672045651) (lf 64327672045651)) (lf 3219847)) (node (node (lf 11745222795) (lf 6198808649475800924176) (lf 11745222795) (lf 11745222795)) (node (lf 16443138197) (lf 1062954524816015372) (lf 16443138197) (lf 16443138197)) (node (lf 1925315) (lf 101167015591986) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 12550643867) (lf 131948912148504) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 127550328922180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135039063399416036) (lf 909830483788464188) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3482023)) (node (node (lf 1319069) (lf 8855301938875533361192) (lf 1319069) (lf 1319069)) (node (lf 7047094281) (lf 891787497708224520) (lf 7047094281) (lf 7047094281)) (lf 2023657) (lf 119859854393368))) (node (node (node (lf 756683911430455428) (lf 102265520750650) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538124898341) (lf 1135012667535753280) (lf 33538124898341) (lf 33538124898341)) (node (lf 51133398278219) (lf 11006509092) (lf 51133398278219) (lf 51133398278219)) (lf 3178773)) (node (node (lf 79724123619464) (lf 864770298930003984) (lf 79724123619464) (lf 79724123619464)) (node (lf 1499191) (lf 891802892548751396) (lf 1499191) (lf 1499191)) (node (lf 15906709733) (lf 108864268189756) (lf 15906709733) (lf 15906709733)) (lf 3260741)) (node (node (lf 85837127663781805736230924) (lf 85767007600668) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 1062964973599031378) (lf 16980091067) (lf 16980091067)) (node (lf 16040911023) (lf 129749620490308) (lf 16040911023) (lf 16040911023)) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 837769590141796396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132458688581) (lf 6936714439023520940044) (lf 51132458688581) (lf 51132458688581)) (lf 16846250203) (lf 1080971123422527516)))) (node (node (node (node (lf 1335431) (lf 100066497314860) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447522) (lf 138546787287084) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405532717255) (lf 134149814779916) (lf 131405532717255) (lf 131405532717255)) (lf 139104664527037)) (node (node (lf 15944059559941) (lf 113262784528460) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403384938639) (lf 1080977167783477326) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718556749) (lf 101166210285606) (lf 68725718556749) (lf 68725718556749)) (lf 3522847)) (node (node (lf 10182728842672787832836) (lf 92364614205464) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953443865) (lf 1564740) (lf 35737953443865) (lf 35737953443865)) (node (lf 16175145189) (lf 13556645962) (lf 16175145189) (lf 16175145189)) (lf 3424597)) (node (node (lf 270351) (lf 927827290380402716) (lf 270351) (lf 270351)) (node (lf 11806492703664705568800) (lf 738665111048454152) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16443662547) (lf 864780748316999696))) (node (node (node (lf 4630683653) (lf 138551552344108) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 95663283666990) (lf 92919941079177) (lf 92919941079177)) (node (lf 62127843418129) (lf 91269397528596) (lf 62127843418129) (lf 62127843418129)) (lf 909407)) (node (node (lf 85771370446980) (lf 138551552344148) (lf 85771370446980) (lf 85771370446980)) (node (lf 16308986035) (lf 891787499385962504) (lf 16308986035) (lf 16308986035)) (node (lf 942183) (lf 115460130095146) (lf 942183) (lf 942183)) (lf 3457325)) (node (node (lf 100065692762246) (lf 100060658843672) (lf 100065692762246) (lf 100065692762246)) (node (lf 94902964506261946789871642) (lf 1062954527366152242) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15772246187) (lf 6936804531906789441586) (lf 15772246187) (lf 15772246187)) (lf 3162467)) (node (node (lf 1237135) (lf 92364748455976) (lf 1237135) (lf 1237135)) (node (lf 113263053914246) (lf 115457848393736) (lf 113263053914246) (lf 113263053914246)) (lf 16980549861) (lf 13086588952))) (node (node (node (lf 11208417415) (lf 1135014320159031342) (lf 11208417415) (lf 11208417415)) (node (lf 25841543503883) (lf 927843783054819386) (lf 25841543503883) (lf 25841543503883)) (node (lf 64327672045637) (lf 6272640672762163413028) (lf 64327672045637) (lf 64327672045637)) (lf 3293443)) (node (node (lf 1187857) (lf 756683905188560912) (lf 1187857) (lf 1187857)) (node (lf 12416491669) (lf 12819005460) (lf 12416491669) (lf 12416491669)) (node (lf 8929278100447367282850) (lf 127555295051826) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391803)) (node (node (lf 12550627467) (lf 131948912214040) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 945864779774967878) (lf 68723839311931) (lf 68723839311931)) (node (lf 138554573168868) (lf 7748524327043827548220) (lf 138554573168868) (lf 138554573168868)) (lf 3277173)) (node (node (lf 1335331) (lf 927833887852838952) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1098953083654275080) (lf 1663051) (lf 1663051)) (lf 1908921) (lf 756694358065217564))) (node (node (node (lf 92368641532038) (lf 102265520832570) (lf 92368641532038) (lf 92368641532038)) (node (lf 59927477723179) (lf 1080969471202066496) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510733439179) (lf 134151425392676) (lf 121510733439179) (lf 121510733439179)) (lf 3375385)) (node (node (lf 1204243) (lf 79170474967056) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 12819185706) (lf 30239992635415) (lf 30239992635415)) (node (lf 7047274535) (lf 120958896275516) (lf 7047274535) (lf 7047274535)) (lf 3424585)) (node (node (lf 121506572230797) (lf 981870486713892892) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091037) (lf 1062970471157170268) (lf 16980091037) (lf 16980091037)) (node (lf 70926084186217) (lf 909835981749305414) (lf 70926084186217) (lf 70926084186217)) (lf 95668450910254)) (node (node (lf 15369314469) (lf 1080963973643681836) (lf 15369314469) (lf 15369314469)) (node (lf 51132458688525) (lf 93467883945996) (lf 51132458688525) (lf 51132458688525)) (lf 2072701) (lf 783718705078321192))))) (node (node (node (node (node (lf 155653) (lf 878307491728326696) (lf 155653) (lf 155653)) (node (lf 30239321546759) (lf 105558217064492) (lf 30239321546759) (lf 30239321546759)) (node (lf 59929625501773) (lf 9002776796880513089548) (lf 59929625501773) (lf 59929625501773)) (lf 68726792364093)) (node (node (lf 9597722763) (lf 105564055633984) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723149) (lf 5772050508) (lf 59927477723149) (lf 59927477723149)) (node (lf 1126020867820241098) (lf 1044925280483311652) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3522841)) (node (node (lf 10403094675) (lf 8855364976076177129488) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 909832139498405930) (lf 101717107957927) (lf 101717107957927)) (node (lf 15638257831) (lf 13556596804) (lf 15638257831) (lf 15638257831)) (lf 3457357)) (node (node (lf 103914386137229) (lf 819740899189112860) (lf 103914386137229) (lf 103914386137229)) (node (lf 516143) (lf 6051162634893771505672) (lf 516143) (lf 516143)) (node (lf 13577380161132323209296) (lf 1062960569982255178) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 89619861536784))) (node (node (node (lf 1335443) (lf 10939367468) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 837765193303277614) (lf 31338833174565) (lf 31338833174565)) (node (lf 130855776895118) (lf 76971183210508) (lf 130855776895118) (lf 130855776895118)) (lf 1139548161054572732)) (node (node (lf 42334217805837) (lf 119859854393420) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 1080983764853276758) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 105181121517887267174711324) (lf 134151559610406) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3309861)) (node (node (lf 10537312403) (lf 105557411594264) (lf 10537312403) (lf 10537312403)) (node (lf 106115288719529) (lf 778320) (lf 106115288719529) (lf 106115288719529)) (node (lf 7315742795) (lf 15570108496) (lf 7315742795) (lf 7315742795)) (lf 3490135)) (node (node (lf 188431) (lf 927827290917290012) (lf 188431) (lf 188431)) (node (lf 565315) (lf 6789149491433807593480) (lf 565315) (lf 565315)) (lf 16846315699) (lf 89619862044688))) (node (node (node (lf 10000375941) (lf 864786796906020910) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160357) (lf 864791189114060854) (lf 128105521160357) (lf 128105521160357)) (node (lf 102158438020455122562727954) (lf 9932668948) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2023615)) (node (node (lf 3154239499) (lf 1080983770423492698) (lf 3154239499) (lf 3154239499)) (node (lf 12416606357) (lf 1098983321566609416) (lf 12416606357) (lf 12416606357)) (node (lf 1876163) (lf 6789203553321033809962) (lf 1876163) (lf 1876163)) (lf 3506479)) (node (node (lf 10330428900450345598984) (lf 105558217064472) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916399648923) (lf 1098983324787834936) (lf 103916399648923) (lf 103916399648923)) (node (lf 68726792233005) (lf 891813886658396216) (lf 68726792233005) (lf 68726792233005)) (lf 3244397)) (node (node (lf 2214830097) (lf 819747496795750440) (lf 2214830097) (lf 2214830097)) (node (lf 4765294601) (lf 828737102790721544) (lf 4765294601) (lf 4765294601)) (lf 7986667575) (lf 107214866432024))) (node (node (node (lf 22541666230281) (lf 107214598209590) (lf 22541666230281) (lf 22541666230281)) (node (lf 90068884532266470469812234) (lf 1135009369000869946) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12544200348022960848916) (lf 6936741473815424745508) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3326221)) (node (node (lf 10035389081661512728588) (lf 1080943082922672144) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16443023509) (lf 909832138022010900) (lf 16443023509) (lf 16443023509)) (node (lf 7047258149) (lf 12348686392) (lf 7047258149) (lf 7047258149)) (lf 3440961)) (node (node (lf 51129237020685) (lf 8043537106642709839900) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311917) (lf 1062960575552520266) (lf 68723839311917) (lf 68723839311917)) (node (lf 16175194347) (lf 108857020432452) (lf 16175194347) (lf 16175194347)) (lf 3187075)) (node (node (lf 1351843) (lf 1080956277062549544) (lf 1351843) (lf 1351843)) (node (lf 1053962173398212802) (lf 1044909887320621064) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 8255135803) (lf 837759151358033948)))) (node (node (node (node (lf 1106053) (lf 107213658701864) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 113254932774956) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132458639373) (lf 108861046964236) (lf 51132458639373) (lf 51132458639373)) (lf 114852675792889672121417788)) (node (node (lf 11476787339) (lf 105564055715904) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 119852807929932) (lf 61026049810471) (lf 61026049810471)) (node (lf 1810525) (lf 8707908128071660404772) (lf 1810525) (lf 1810525)) (lf 3473693)) (node (node (lf 14161207443) (lf 1134986279256768528) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 990896932791222314) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577781927) (lf 15570108484) (lf 16577781927) (lf 16577781927)) (lf 3457359)) (node (node (lf 6936696433977169445004) (lf 837755298235498524) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564847) (lf 8707493781512778776584) (lf 1564847) (lf 1564847)) (lf 16175186156) (lf 878294295977984016))) (node (node (node (lf 1409359877) (lf 10939433004) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 864786791604420654) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434573) (lf 8117477196528920117260) (lf 62127843434573) (lf 62127843434573)) (lf 1056887)) (node (node (lf 81000834017453136398098436) (lf 113262784577614) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11289668611578869858322) (lf 127556167467103) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138553297944732) (lf 8707709970787567370278) (lf 138553297944732) (lf 138553297944732)) (lf 3309863)) (node (node (lf 1677910035) (lf 138546786959384) (lf 1677910035) (lf 1677910035)) (node (lf 1581241) (lf 15839256684) (lf 1581241) (lf 1581241)) (node (lf 16846266603) (lf 129756465823826) (lf 16846266603) (lf 16846266603)) (lf 3440987)) (node (node (lf 1319067) (lf 1080949679992782876) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 97865662087176) (lf 1663171) (lf 1663171)) (lf 1675407238955417684) (lf 1134996725959720976))) (node (node (node (lf 4765048839) (lf 927848737299611694) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468516) (lf 1080963973643927606) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1089990970752647314) (lf 129752305074196) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8658067521)) (node (node (lf 9731956871) (lf 79169937670160) (lf 9731956871) (lf 9731956871)) (node (lf 16443220147) (lf 76972189843468) (lf 16443220147) (lf 16443220147)) (node (lf 1892547) (lf 93463857627178) (lf 1892547) (lf 1892547)) (lf 3309875)) (node (node (lf 6107389979) (lf 5637767192) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 115455096930372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139104396091627) (lf 9002956965054864048184) (lf 139104396091627) (lf 139104396091627)) (lf 3408241)) (node (node (lf 4362346513) (lf 8855274917277769089064) (lf 4362346513) (lf 4362346513)) (node (lf 7047094341) (lf 8560117987306438590472) (lf 7047094341) (lf 7047094341)) (lf 16577880247) (lf 13086916632))) (node (node (node (lf 79790579942186610048679940) (lf 1135007172595253302) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053937981793255562) (lf 9298239979323086733370) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104422856248672278) (lf 103365099356196) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3457297)) (node (node (lf 88520417976457) (lf 7084387473004291375120) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098979476094877844) (lf 12819136548) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 7852564549) (lf 129754720993336) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 85837127663781805736280084) (lf 819740897712635932) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557187741) (lf 134153237332048) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040943823) (lf 990902974870536260) (lf 16040943823) (lf 16040943823)) (lf 3506557)) (node (node (lf 1351717) (lf 95662612267052) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 6272631652368769122316) (lf 44535388921925) (lf 44535388921925)) (lf 16980598971) (lf 107212853313564)))) (node (node (node (node (lf 1597573) (lf 1135014319756378152) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 1080977167783411756) (lf 127005875314855) (lf 127005875314855)) (node (lf 1695823) (lf 120955675049996) (lf 1695823) (lf 1695823)) (lf 139105067180221)) (node (node (lf 13624500363) (lf 1135012670153392192) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 113255469711438) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718605901) (lf 6936741474914936373286) (lf 68725718605901) (lf 68725718605901)) (lf 3408159)) (node (node (lf 1220629) (lf 85767544340504) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 12348809272) (lf 35737953558569) (lf 35737953558569)) (node (lf 13282160193960349040680) (lf 115462009143366) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3277139)) (node (node (lf 8117414157133615890572) (lf 7600923335263932383260) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11806492703664705601592) (lf 9002677715489687502856) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7852679251) (lf 819744752043212816))) (node (node (node (lf 2483134469) (lf 131952334995500) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 1080959575597350958) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843434513) (lf 8707854071681992327180) (lf 62127843434513) (lf 62127843434513)) (lf 1007727)) (node (node (lf 702640716170477700) (lf 1135020368882270286) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12282388627) (lf 860280996443275272) (lf 12282388627) (lf 12282388627)) (node (lf 1810593) (lf 11409063978) (lf 1810593) (lf 1810593)) (lf 3309867)) (node (node (lf 5838921751) (lf 95662612267032) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 909832140035276850) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040943787) (lf 129757942218856) (lf 16040943787) (lf 16040943787)) (lf 3277149)) (node (node (lf 1269911) (lf 92364077367336) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 108860778528776) (lf 1630279) (lf 1630279)) (lf 16980549875) (lf 92369915805720))) (node (node (node (lf 13355786375) (lf 981891932828155950) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962452104) (lf 864793388674187322) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 64327135158341) (lf 7748461254658811691028) (lf 64327135158341) (lf 64327135158341)) (lf 3227907)) (node (node (lf 13892706443) (lf 702640709660016656) (lf 13892706443) (lf 13892706443)) (node (lf 12685090981) (lf 1062926485121916940) (lf 12685090981) (lf 12685090981)) (node (lf 1925283) (lf 103366038880306) (lf 1925283) (lf 1925283)) (lf 3506487)) (node (node (lf 14698127515) (lf 138546787221528) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 129749620613188) (lf 1548349) (lf 1548349)) (node (lf 131957302051044) (lf 103359462277180) (lf 131957302051044) (lf 131957302051044)) (lf 3506545)) (node (node (lf 12953329809) (lf 92364614500392) (lf 12953329809) (lf 12953329809)) (node (lf 1477224662940811272) (lf 74772159954952) (lf 1477224662940811272) (lf 1477224662940811272)) (lf 2023609) (lf 131954482479128))) (node (node (node (lf 79174032212100) (lf 107214866579514) (lf 79174032212100) (lf 79174032212100)) (node (lf 24741897609229) (lf 927847081992372288) (lf 24741897609229) (lf 24741897609229)) (node (lf 104576584825608357357961290) (lf 120957285662756) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3277077)) (node (node (lf 87970662170764) (lf 864770299064221712) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339772796967) (lf 1044940127917113380) (lf 31339772796967) (lf 31339772796967)) (node (lf 15638241445) (lf 111063291478076) (lf 15638241445) (lf 15638241445)) (lf 3293509)) (node (node (lf 86322065875085) (lf 927827290380140572) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559197) (lf 1062964968028889170) (lf 12953559197) (lf 12953559197)) (node (lf 16040714415) (lf 134148203872324) (lf 16040714415) (lf 16040714415)) (lf 89619861889040)) (node (node (lf 10773348921001831055364) (lf 864791188308672556) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928551710789) (lf 738667310071709708) (lf 59928551710789) (lf 59928551710789)) (lf 16846250171) (lf 1134996726765027356)))) (node (node (node (node (lf 1597575) (lf 102265520603180) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 131948912230444) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113813078204559) (lf 6936777489418304241676) (lf 113813078204559) (lf 113813078204559)) (lf 139104664395965)) (node (node (lf 24740957921293) (lf 10939433036) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780147877691534) (lf 1135020364117229646) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995575837) (lf 103365233573926) (lf 51132995575837) (lf 51132995575837)) (lf 3178789)) (node (node (lf 10182981046451145187346) (lf 1080956277062172696) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1405154423445192728) (lf 778308) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15638241449) (lf 120959835799626) (lf 15638241449) (lf 15638241449)) (lf 3359063)) (node (node (lf 778273) (lf 85767544733724) (lf 778273) (lf 778273)) (node (lf 869299194305118368) (lf 8707601867903835865096) (lf 869299194305118368) (lf 869299194305118368)) (lf 16443662515) (lf 878307490117713936))) (node (node (node (lf 4630814725) (lf 819750800632234030) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402149) (lf 1080959575597416494) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965201) (lf 6789149498030877360148) (lf 7583965201) (lf 7583965201)) (lf 115457138689183988937637950)) (node (node (lf 85771571798148) (lf 119859854393430) (lf 85771571798148) (lf 85771571798148)) (node (lf 102816619585683) (lf 945830694914506760) (lf 102816619585683) (lf 102816619585683)) (node (lf 106994141370981130044981282) (lf 120957688315946) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359023)) (node (node (lf 31337759285257) (lf 100061195714584) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665770) (lf 1098983324385181746) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1941613) (lf 891813885987291192) (lf 1941613) (lf 1941613)) (lf 3309923)) (node (node (lf 1564815) (lf 1080956277062205480) (lf 1564815) (lf 1564815)) (node (lf 1035941177349128326) (lf 120955406614536) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2072821) (lf 95668450738200))) (node (node (node (lf 13355901063) (lf 878307492667850806) (lf 13355901063) (lf 13355901063)) (node (lf 58827026571307) (lf 102260219150394) (lf 58827026571307) (lf 58827026571307)) (node (lf 51132995510293) (lf 91270471270436) (lf 51132995510293) (lf 51132995510293)) (lf 3318163)) (node (node (lf 44531361882121) (lf 756683907336044560) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443187349) (lf 860285395295158292) (lf 16443187349) (lf 16443187349)) (node (lf 1876069) (lf 103366441533496) (lf 1876069) (lf 1876069)) (lf 3506491)) (node (node (lf 14698373275) (lf 131948912230424) (lf 14698373275) (lf 14698373275)) (node (lf 33539064438813) (lf 990900776048754758) (lf 33539064438813) (lf 33539064438813)) (node (lf 1957999) (lf 8560181066288524214332) (lf 1957999) (lf 1957999)) (lf 3309941)) (node (node (lf 303139) (lf 92364748783656) (lf 303139) (lf 303139)) (node (lf 50033081294923) (lf 7453376393276635529224) (lf 50033081294923) (lf 50033081294923)) (lf 135256306679992) (lf 878294296783290396))) (node (node (node (lf 92368641532036) (lf 107214866661434) (lf 92368641532036) (lf 92368641532036)) (node (lf 59926403964941) (lf 1135012667535818816) (lf 59926403964941) (lf 59926403964941)) (node (lf 138003542139091) (lf 6936804524210208047140) (lf 138003542139091) (lf 138003542139091)) (lf 3408153)) (node (node (lf 3422724115) (lf 79170609184784) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 801734198536060970) (lf 65424633258023) (lf 65424633258023)) (node (lf 6912794663) (lf 127555966140476) (lf 6912794663) (lf 6912794663)) (lf 3162443)) (node (node (lf 88521223348365) (lf 1080949679992438812) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135012671898730652) (lf 1062970465587028060) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 111225898279995991999184976) (lf 8560199086184591867974) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 102265520676922)) (node (node (lf 1026913085091496068) (lf 864793387331960876) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928551710733) (lf 6567806579146423091212) (lf 59928551710733) (lf 59928551710733)) (lf 68727732019261) (lf 878297596123529256))))) (node (node (node (node (node (lf 286725) (lf 107213658619944) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 927847081589604396) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132727140365) (lf 101164465455116) (lf 51132727140365) (lf 51132727140365)) (lf 114852675792889672658419804)) (node (node (lf 10403029131) (lf 107215269232704) (lf 10403029131) (lf 10403029131)) (node (lf 11068532865973856059404) (lf 119852807913548) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 990912328639266970) (lf 1062939679261229092) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375389)) (node (node (lf 12013707411) (lf 79170609250320) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 105014769614890) (lf 135802102669479) (lf 135802102669479)) (node (lf 16040911047) (lf 655428) (lf 16040911047) (lf 16040911047)) (lf 3359055)) (node (node (lf 121506572181645) (lf 819740899725983772) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581247) (lf 6272523563778688778248) (lf 1581247) (lf 1581247)) (node (lf 13577380161132188991568) (lf 8707854105766852788298) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 107212047581200))) (node (node (node (lf 1597587) (lf 13086851116) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 837765193840148526) (lf 22542605918217) (lf 22542605918217)) (node (lf 130855776862350) (lf 990868890010025996) (lf 130855776862350) (lf 130855776862350)) (lf 1139548160517701820)) (node (node (lf 81000834017446539126980612) (lf 131954482479180) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 1135039055815114838) (lf 1466419) (lf 1466419)) (node (lf 16980353243) (lf 6936804525309719674918) (lf 16980353243) (lf 16980353243)) (lf 3326245)) (node (node (lf 10537312389) (lf 5100634136) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 14094426194) (lf 12953526455) (lf 12953526455)) (node (lf 7315742763) (lf 15838576720) (lf 7315742763) (lf 7315742763)) (lf 3539287)) (node (node (lf 778263) (lf 8855364982673246896156) (lf 778263) (lf 778263)) (node (lf 614467) (lf 93467615510536) (lf 614467) (lf 614467)) (lf 16309182643) (lf 107212048089104))) (node (node (node (lf 11074117765) (lf 878307492130979886) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 864791189650931766) (lf 128104447385737) (lf 128104447385737)) (node (lf 133055538421954) (lf 9932767252) (lf 133055538421954) (lf 133055538421954)) (lf 1958079)) (node (node (lf 3154239495) (lf 1135026963804553306) (lf 3154239495) (lf 3154239495)) (node (lf 16443187379) (lf 12818939916) (lf 16443187379) (lf 16443187379)) (node (lf 1876131) (lf 6936804527508742930474) (lf 1876131) (lf 1876131)) (lf 3522863)) (node (node (lf 1269787) (lf 105558753935384) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 103360468910140) (lf 138001394393267) (lf 138001394393267)) (node (lf 110016824881924623630630956) (lf 7748524324844804292664) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3342701)) (node (node (lf 4362346525) (lf 8855256902879259574312) (lf 4362346525) (lf 4362346525)) (node (lf 7047094343) (lf 7305739390291907379208) (lf 7047094343) (lf 7047094343)) (lf 2023667) (lf 10939367448))) (node (node (node (lf 1677860873) (lf 107214598225974) (lf 1677860873) (lf 1677860873)) (node (lf 102816082649227) (lf 8855364999165921312826) (lf 102816082649227) (lf 102816082649227)) (node (lf 12544308438262509879316) (lf 765702101975515172) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3375377)) (node (node (lf 10035389081661512728584) (lf 1134986279256424464) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 846777896962130068) (lf 105013293219860) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 7852630117) (lf 115461069619256) (lf 7852630117) (lf 7852630117)) (lf 3473729)) (node (node (lf 51131384569877) (lf 8855193845887406506012) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311901) (lf 1062960569982378058) (lf 68723839311901) (lf 68723839311901)) (node (lf 16175194343) (lf 1044943972181000260) (lf 16175194343) (lf 16175194343)) (lf 3375485)) (node (node (lf 1368227) (lf 8855419032465845207080) (lf 1368227) (lf 1368227)) (node (lf 1053955576127045770) (lf 1062924286098538504) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16980599027) (lf 864780749122306076)))) (node (node (node (node (lf 1138821) (lf 981891932425502760) (lf 1138821) (lf 1138821)) (node (lf 96218610196615) (lf 5637767212) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551661581) (lf 111060070252556) (lf 59928551661581) (lf 59928551661581)) (lf 114852565098911132447113276)) (node (node (lf 13624270987) (lf 107215269314624) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852390) (lf 131948912230476) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51133398294605) (lf 93469628776486) (lf 51133398294605) (lf 51133398294605)) (lf 3490077)) (node (node (lf 12013756563) (lf 756690501989793816) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1098983323848310826) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15503777959) (lf 15838576708) (lf 15503777959) (lf 15503777959)) (lf 3490127)) (node (node (lf 8117414157133615939732) (lf 8855274910680699322396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581121) (lf 81372987424776) (lf 1581121) (lf 1581121)) (lf 16175186152) (lf 89619861700624))) (node (node (node (lf 2483101701) (lf 10939449388) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 864786791738638382) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523155985) (lf 8707773006888699510796) (lf 44535523155985) (lf 44535523155985)) (lf 1056879)) (node (node (lf 86321394720907) (lf 113262784593998) (lf 86321394720907) (lf 86321394720907)) (node (lf 11289920813158002606098) (lf 129755190755423) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 778331) (lf 97867943788586) (lf 778331) (lf 778331)) (lf 3424553)) (node (node (lf 1677910023) (lf 819750793317302296) (lf 1677910023) (lf 1677910023)) (node (lf 1515689) (lf 16376127604) (lf 1515689) (lf 1515689)) (node (lf 15906726091) (lf 134154512400466) (lf 15906726091) (lf 15906726091)) (lf 3473755)) (node (node (lf 1319063) (lf 9298239962830412316700) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 101164197019656) (lf 1728707) (lf 1728707)) (lf 1675403390463279188) (lf 1135014318145765392))) (node (node (node (lf 9597689991) (lf 95668451049518) (lf 9597689991) (lf 9597689991)) (node (lf 1044928033423917192) (lf 1135007169977679926) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1089990970752647314) (lf 134150351650836) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8657969217)) (node (node (lf 11745239183) (lf 79170474541072) (lf 11745239183) (lf 11745239183)) (node (lf 12013838485) (lf 891789698409218060) (lf 12013838485) (lf 12013838485)) (node (lf 1892515) (lf 891806190077001770) (lf 1892515) (lf 1892515)) (lf 3326259)) (node (node (lf 10537361555) (lf 5771984920) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 120952655151172) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139104396091621) (lf 9003002001051137835064) (lf 139104396091621) (lf 139104396091621)) (lf 3441009)) (node (node (lf 10805813393) (lf 864783492532666408) (lf 10805813393) (lf 10805813393)) (node (lf 5436383241) (lf 9002839845076273135624) (lf 5436383241) (lf 5436383241)) (lf 16577781943) (lf 10939449368))) (node (node (node (lf 92918464454791) (lf 864793393975787578) (lf 92918464454791) (lf 92918464454791)) (node (lf 1053944578863022218) (lf 105558754033728) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104422856248573974) (lf 11006410788) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3490065)) (node (node (lf 720655664502898824) (lf 837748700628860944) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1098981675118133396) (lf 105014366863396) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 7852564517) (lf 134152767569976) (lf 7852564517) (lf 7852564517)) (lf 3178821)) (node (node (lf 85837127663781805736280076) (lf 837755296490553372) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139101174472891) (lf 990907379560972370) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040943791) (lf 1062960569982206020) (lf 16040943791) (lf 16040943791)) (lf 3539325)) (node (node (lf 24741763391493) (lf 95663149137964) (lf 24741763391493) (lf 24741763391493)) (node (lf 59928820162635) (lf 90169349013516) (lf 59928820162635) (lf 59928820162635)) (lf 16846315739) (lf 927848736091652124)))) (node (node (node (node (lf 1138823) (lf 95668450738220) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 5772050476) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929465358) (lf 127552744914956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139105067049149)) (node (node (lf 1155085) (lf 1135014321366990912) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 1080977167783460942) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398229021) (lf 8707628905994274553894) (lf 51133398229021) (lf 51133398229021)) (lf 3473695)) (node (node (lf 15944596496403) (lf 92361929850904) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558553) (lf 12819333180) (lf 35737953558553) (lf 35737953558553)) (node (lf 16175145191) (lf 127556637229126) (lf 16175145191) (lf 16175145191)) (lf 3375445)) (node (node (lf 270363) (lf 864776895999770652) (lf 270363) (lf 270363)) (node (lf 96718788228421268288241696) (lf 6272631650169745866760) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7852679219) (lf 878301992559493136))) (node (node (node (lf 4630618117) (lf 131954482479148) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 927837186387722286) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583965261) (lf 90169885884436) (lf 7583965261) (lf 7583965261)) (lf 1007711)) (node (node (lf 79174300680324) (lf 131948912214051) (lf 79174300680324) (lf 79174300680324)) (node (lf 16308953267) (lf 12818907144) (lf 16308953267) (lf 16308953267)) (node (lf 1802400) (lf 108863060230186) (lf 1802400) (lf 1802400)) (lf 3375405)) (node (node (lf 12282159251) (lf 95663149137944) (lf 12282159251) (lf 12282159251)) (node (lf 33539064422427) (lf 105015306485810) (lf 33539064422427) (lf 33539064422427)) (node (lf 16846250187) (lf 134155988795496) (lf 16846250187) (lf 16846250187)) (lf 3318163)) (node (node (lf 1269903) (lf 927833887449907240) (lf 1269903) (lf 1269903)) (node (lf 5839118407) (lf 111059801817096) (lf 5839118407) (lf 5839118407)) (lf 2007283) (lf 107213658325016))) (node (node (node (lf 11208351879) (lf 1080971124630487086) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 864793388808405050) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 9002839851673342902292) (lf 46734814781461) (lf 46734814781461)) (lf 3260675)) (node (node (lf 11745222791) (lf 702640711807500304) (lf 11745222791) (lf 11745222791)) (node (lf 12685090965) (lf 1098983321835044876) (lf 12685090965) (lf 12685090965)) (node (lf 1990851) (lf 11945934898) (lf 1990851) (lf 1990851)) (lf 3178809)) (node (node (lf 12550627475) (lf 113255469662232) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026797) (lf 134153237332036) (lf 35738222026797) (lf 35738222026797)) (node (lf 138554573168874) (lf 1044938474622844988) (lf 138554573168874) (lf 138554573168874)) (lf 3539313)) (node (node (lf 1319057) (lf 1080956277062467624) (lf 1319057) (lf 1319057)) (node (lf 1477237857751449608) (lf 945830694041976840) (lf 1477237857751449608) (lf 1477237857751449608)) (lf 2007273) (lf 138549404860440))) (node (node (node (lf 756683911430455428) (lf 927843788759089210) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403964965) (lf 927847082126590016) (lf 59926403964965) (lf 59926403964965)) (node (lf 104576584825608357357961242) (lf 127554355527716) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293461)) (node (node (lf 87970662170760) (lf 9298023783451228373008) (lf 87970662170760) (lf 87970662170760)) (node (lf 31339772796951) (lf 765703202493775910) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443613413) (lf 12617121852) (lf 16443613413) (lf 16443613413)) (lf 3342661)) (node (node (lf 121506572230805) (lf 85767544471580) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980123837) (lf 1098993770618060882) (lf 16980123837) (lf 16980123837)) (node (lf 8855513644349823500462) (lf 1062970465587003460) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 89620667195420)) (node (node (lf 10773348923200854310916) (lf 100060658843692) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336231399437) (lf 91268860657676) (lf 42336231399437) (lf 42336231399437)) (lf 16846119099) (lf 1135014318951071772)))) (node (node (node (node (lf 1204363) (lf 107214866432044) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 1080983764853276716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532717199) (lf 8707691942095406694412) (lf 131405532717199) (lf 131405532717199)) (lf 139104127525053)) (node (node (lf 42333143965709) (lf 13086916684) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664260774) (lf 131948912230484) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718556701) (lf 11140628518) (lf 68725718556701) (lf 68725718556701)) (lf 3195173)) (node (node (lf 10182981044251920580612) (lf 95660598984728) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526455) (lf 13289119814) (lf 12953526455) (lf 12953526455)) (node (lf 16175145129) (lf 129755928952906) (lf 16175145129) (lf 16175145129)) (lf 3408215)) (node (node (lf 221207) (lf 85767678951452) (lf 221207) (lf 221207)) (node (lf 869299194305118368) (lf 6272640657369000624136) (lf 869299194305118368) (lf 869299194305118368)) (lf 16577880275) (lf 89619861962768))) (node (node (node (lf 9463472261) (lf 878301994572759086) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 1135002771931168814) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728595) (lf 765693305077186580) (lf 1728595) (lf 1728595)) (lf 2056439)) (node (node (lf 1171471) (lf 131954482479190) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 1044940126038065160) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892581) (lf 127554758180906) (lf 1892581) (lf 1892581)) (lf 3408175)) (node (node (lf 84626873552489231146975240) (lf 864793387331960856) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 909832140437930040) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68727060930637) (lf 945857082321043512) (lf 68727060930637) (lf 68727060930637)) (lf 3342691)) (node (node (lf 855771900466610318) (lf 1134999473395957800) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 126457193447558) (lf 127552476479496) (lf 126457193447558) (lf 126457193447558)) (lf 2007269) (lf 107214061027352))) (node (node (node (lf 13356032135) (lf 100066497495094) (lf 13356032135) (lf 13356032135)) (node (lf 32438613270539) (lf 102260353368122) (lf 32438613270539) (lf 32438613270539)) (node (lf 64327672045589) (lf 6936723459416915230756) (lf 64327672045589) (lf 64327672045589)) (lf 3293449)) (node (node (lf 10035172900632860393480) (lf 756683907872915472) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12684927125) (lf 860288693830090772) (lf 12684927125) (lf 12684927125)) (node (lf 7315726437) (lf 12348588088) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 8043618171440365453450) (lf 756690502258327580) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860077) (lf 1044943972181205062) (lf 68723570860077) (lf 68723570860077)) (node (lf 7584211023) (lf 7748542341442337062972) (lf 7584211023) (lf 7584211023)) (lf 3342709)) (node (node (lf 319523) (lf 981877083783987240) (lf 319523) (lf 319523)) (node (lf 99740291233317385855918146) (lf 891787498379329544) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 2056315) (lf 89620667007004))) (node (node (node (lf 2885787659) (lf 981886984287633466) (lf 2885787659) (lf 2885787659)) (node (lf 33538124849165) (lf 113255335444556) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510733439131) (lf 8707691955289546227748) (lf 121510733439131) (lf 121510733439131)) (lf 3424537)) (node (node (lf 5570207763) (lf 1080943082922934288) (lf 5570207763) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 860288695306485802) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16040927463) (lf 129754989428796) (lf 16040927463) (lf 16040927463)) (lf 3244363)) (node (node (lf 121506840682645) (lf 1134992876326191132) (lf 121506840682645) (lf 121506840682645)) (node (lf 532543) (lf 1098999268176199772) (lf 532543) (lf 532543)) (node (lf 13577380161132323242088) (lf 945864778902536262) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 105564055560256)) (node (node (lf 1368103) (lf 102259682132012) (lf 1368103) (lf 1368103)) (node (lf 51132727140421) (lf 6936741460621285212172) (lf 51132727140421) (lf 51132727140421)) (lf 68727329366109) (lf 878301994170105896))))) (node (node (node (node (node (lf 155659) (lf 927848736896958504) (lf 155659) (lf 155659)) (node (lf 88859811120685952419553314) (lf 105558753935404) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 59928820162573) (lf 103363488743436) (lf 59928820162573) (lf 59928820162573)) (lf 114852675792889672658419772)) (node (node (lf 11476770955) (lf 927848738507571264) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 131948912214092) (lf 1433647) (lf 1433647)) (node (lf 1126020867820175514) (lf 891802891542118436) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3391773)) (node (node (lf 14161191059) (lf 1080943082922999824) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 93464864358442) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16040911015) (lf 14093533252) (lf 16040911015) (lf 16040911015)) (lf 3408207)) (node (node (lf 121508719730837) (lf 7084387479601361141788) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564859) (lf 76974940848136) (lf 1564859) (lf 1564859)) (node (lf 132507192107241) (lf 1062964968028782672) (lf 132507192107241) (lf 132507192107241)) (lf 734172510832263184))) (node (node (node (lf 7158066364012550996100) (lf 113260637044780) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 864786791067549742) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071970524325265550) (lf 1062926485121695756) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1139544861982818492)) (node (node (lf 81000834017453136398098442) (lf 138549404860492) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 32439284424723) (lf 105012488036360) (lf 32439284424723) (lf 32439284424723)) (node (lf 14832853149) (lf 828753595465138214) (lf 14832853149) (lf 14832853149)) (lf 3162407)) (node (node (lf 85771907383428) (lf 5637505048) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416639145) (lf 14765514844) (lf 12416639145) (lf 12416639145)) (node (lf 7181262891) (lf 16375513168) (lf 7181262891) (lf 7181262891)) (lf 3359067)) (node (node (lf 516111) (lf 1080949679992766492) (lf 516111) (lf 516111)) (node (lf 680003) (lf 765686708812726280) (lf 680003) (lf 680003)) (lf 9224480056519836713138) (lf 981874338628845584))) (node (node (node (lf 11074183301) (lf 95668450983982) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160329) (lf 100061195894838) (lf 128105521160329) (lf 128105521160329)) (node (lf 119860928987282) (lf 115458653700116) (lf 119860928987282) (lf 119860928987282)) (lf 137455464202430)) (node (node (lf 5301985295) (lf 1135026965952036954) (lf 5301985295) (lf 5301985295)) (node (lf 12685041829) (lf 860290892316508172) (lf 12685041829) (lf 12685041829)) (node (lf 1925351) (lf 8707691958588081111082) (lf 1925351) (lf 1925351)) (lf 3162419)) (node (node (lf 3959660571) (lf 1135012667535654936) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 108858027065412) (lf 138001394393259) (lf 138001394393259)) (node (lf 110016382146554406048989228) (lf 9002902921859335503928) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3285391)) (node (node (lf 2214797329) (lf 837761894768394280) (lf 2214797329) (lf 2214797329)) (node (lf 5436399625) (lf 828737103596027912) (lf 5436399625) (lf 5436399625)) (lf 2023655) (lf 13086851096))) (node (node (node (lf 2751602697) (lf 981891933365026870) (lf 2751602697) (lf 2751602697)) (node (lf 837765199679471754) (lf 1080966172667183162) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12544308438262509764628) (lf 97867541135396) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3408145)) (node (node (lf 10035389081661512712200) (lf 783705505637187600) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1098981675520901284) (lf 945860935041040404) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 7315693637) (lf 120958627840056) (lf 7315693637) (lf 7315693637)) (lf 3506497)) (node (node (lf 85835946946058649289785356) (lf 9297915703657241051164) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570745373) (lf 1098989372571549770) (lf 68723570745373) (lf 68723570745373)) (node (lf 16175194319) (lf 1062958370958917700) (lf 16175194319) (lf 16175194319)) (lf 3391869)) (node (node (lf 1400995) (lf 9298239969427482083368) (lf 1400995) (lf 1400995)) (node (lf 1053962173196812426) (lf 9002956938666584981512) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16980599019) (lf 878307490923020316)))) (node (node (node (node (lf 1204357) (lf 1080971124227833896) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 131948912148524) (lf 127005338443943) (lf 127005338443943)) (node (lf 59929625468941) (lf 9395896332) (lf 59929625468941) (lf 59929625468941)) (lf 114852675792886373586534460)) (node (node (lf 11476885643) (lf 981891934036115520) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 138546787303500) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 68725718605909) (lf 6567806593440074252326) (lf 68725718605909) (lf 68725718605909)) (lf 3522845)) (node (node (lf 14161240211) (lf 85764859985944) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 12819251250) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1908841) (lf 16375513156) (lf 1908841) (lf 1908841)) (lf 3539279)) (node (node (lf 8117414157133615939724) (lf 9297996768450533867548) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738222010401) (lf 666607516205088776) (lf 35738222010401) (lf 35738222010401)) (lf 16175169768) (lf 783715955024183312))) (node (node (node (lf 4630585349) (lf 13086933036) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 8043645202929371578414) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583965263) (lf 9002920912068589207564) (lf 7583965263) (lf 7583965263)) (lf 1056863)) (node (node (lf 86321394720901) (lf 981897981551394894) (lf 86321394720901) (lf 86321394720901)) (node (lf 11289920815357025861650) (lf 860264503768612872) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 778327) (lf 101166478721066) (lf 778327) (lf 778327)) (lf 3162411)) (node (node (lf 3691192343) (lf 837765192095219736) (lf 3691192343) (lf 3691192343)) (node (lf 12953526441) (lf 16375513183) (lf 12953526441) (lf 12953526441)) (node (lf 15906726059) (lf 129757136912476) (lf 15906726059) (lf 15906726059)) (lf 3490139)) (node (node (lf 1319055) (lf 819747494782402600) (lf 1319055) (lf 1319055)) (node (lf 5704884293) (lf 103363220307976) (lf 5704884293) (lf 5704884293)) (lf 13724936101522781798484) (lf 89620666875928))) (node (node (node (lf 10134560903) (lf 107214061338670) (lf 10134560903) (lf 10134560903)) (node (lf 8560118005452542083208) (lf 864793388137316410) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 51132995625029) (lf 828743699860488212) (lf 51132995625029) (lf 51132995625029)) (lf 3162371)) (node (node (lf 13892722831) (lf 79170608758800) (lf 13892722831) (lf 13892722831)) (node (lf 16443138213) (lf 945860934504169484) (lf 16443138213) (lf 16443138213)) (node (lf 1990891) (lf 1062942977796210730) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 10537361547) (lf 119852807847960) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 127556167467076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135039063399416036) (lf 891816085010546748) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3457393)) (node (node (lf 12953329821) (lf 864783493069537320) (lf 12953329821) (lf 12953329821)) (node (lf 7046995977) (lf 7748479262460251439112) (lf 7046995977) (lf 7046995977)) (lf 2023669) (lf 13086933016))) (node (node (node (lf 92918464454789) (lf 878307492936286266) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633913991695749628042) (lf 105558888251456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1794139) (lf 108862657576996) (lf 1794139) (lf 1794139)) (lf 3522833)) (node (node (lf 720655664502898824) (lf 9297996761853464100880) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1098981675520786580) (lf 90166329376804) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6778560549) (lf 12617023548) (lf 6778560549) (lf 6778560549)) (lf 3227973)) (node (node (lf 85837127663780156267462668) (lf 864776894657429532) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685107357) (lf 1044950569250971730) (lf 12685107357) (lf 12685107357)) (node (lf 16040911055) (lf 127550328799300) (lf 16040911055) (lf 16040911055)) (lf 3359103)) (node (node (lf 55528357437477) (lf 1080959575597105196) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921869) (lf 6789140486433576091660) (lf 44535388921869) (lf 44535388921869)) (lf 16846315707) (lf 107212853395484)))) (node (node (node (node (lf 1204359) (lf 107214061027372) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 131948912214060) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929432590) (lf 129751768203276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104664527069)) (node (node (lf 15944059559947) (lf 113260637044812) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384971407) (lf 981897974504931406) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718605853) (lf 97867675353126) (lf 68725718605853) (lf 68725718605853)) (lf 3490079)) (node (node (lf 46731190542357) (lf 92364077334552) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772715033) (lf 12617244732) (lf 31339772715033) (lf 31339772715033)) (node (lf 15638257833) (lf 129755660517446) (lf 15638257833) (lf 15638257833)) (lf 3391829)) (node (node (lf 270359) (lf 9298023790048298139676) (lf 270359) (lf 270359)) (node (lf 11806492703664705601568) (lf 90169080578056) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7718199347) (lf 837759150552727568))) (node (node (node (lf 2483200005) (lf 138549404860460) (lf 2483200005) (lf 2483200005)) (node (lf 10920940896786378440712) (lf 8855364992568851546158) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5436448785) (lf 6789140490831622602772) (lf 5436448785) (lf 5436448785)) (lf 974959)) (node (node (lf 85771571798154) (lf 131954482479188) (lf 85771571798154) (lf 85771571798154)) (node (lf 12550824083) (lf 74773166587912) (lf 12550824083) (lf 12550824083)) (node (lf 942181) (lf 11409162282) (lf 942181) (lf 942181)) (lf 3391789)) (node (node (lf 12282159239) (lf 837769590141796376) (lf 12282159239) (lf 12282159239)) (node (lf 32439015923739) (lf 990896933328093234) (lf 32439015923739) (lf 32439015923739)) (node (lf 16846250155) (lf 134156257230956) (lf 16846250155) (lf 16846250155)) (lf 3514795)) (node (node (lf 1564827) (lf 92364614238248) (lf 1564827) (lf 1564827)) (node (lf 126457663250626) (lf 9127460872) (lf 126457663250626) (lf 126457663250626)) (lf 16980549875) (lf 10939105304))) (node (node (node (lf 13355835527) (lf 1135002774548742190) (lf 13355835527) (lf 13355835527)) (node (lf 32438747504683) (lf 9298023806540972556346) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158293) (lf 81369229721620) (lf 64327135158293) (lf 64327135158293)) (lf 3285391)) (node (node (lf 13892968591) (lf 702640712478588944) (lf 13892968591) (lf 13892968591)) (node (lf 16443220153) (lf 860280997248581652) (lf 16443220153) (lf 16443220153)) (node (lf 1990819) (lf 11946033202) (lf 1990819) (lf 1990819)) (lf 3359035)) (node (node (lf 14698111123) (lf 1080977167783411736) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026781) (lf 909835982755938374) (lf 35738222026781) (lf 35738222026781)) (node (lf 138554371817700) (lf 891816085681651772) (lf 138554371817700) (lf 138554371817700)) (lf 3178869)) (node (node (lf 1581217) (lf 1134999473396219944) (lf 1581217) (lf 1581217)) (node (lf 1477237857751433224) (lf 1044909887320522760) (lf 1477237857751433224) (lf 1477237857751433224)) (lf 2007225) (lf 138551552344088))) (node (node (node (lf 92368171745412) (lf 927848738104918074) (lf 92368171745412) (lf 92368171745412)) (node (lf 33538124898317) (lf 105558888316992) (lf 33538124898317) (lf 33538124898317)) (node (lf 104576584825608357357895706) (lf 129753378816036) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326229)) (node (node (lf 87970662154376) (lf 927820693310636048) (lf 87970662154376) (lf 87970662154376)) (node (lf 31339772698647) (lf 12819152934) (lf 31339772698647) (lf 31339772698647)) (node (lf 15906676901) (lf 115461338054716) (lf 15906676901) (lf 15906676901)) (lf 3375433)) (node (node (lf 103914386186381) (lf 85767678689308) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472861) (lf 1044956066809110620) (lf 139101174472861) (lf 139101174472861)) (node (lf 1974385) (lf 1062977062656868420) (lf 1974385) (lf 1974385)) (lf 10939293740)) (node (node (lf 11342749829) (lf 100061195714604) (lf 11342749829) (lf 11342749829)) (node (lf 59929625469003) (lf 6936723446222775697420) (lf 59929625469003) (lf 59929625469003)) (lf 9298289549712696230074) (lf 92369915838504)))) (node (node (node (node (lf 1335435) (lf 105564055535660) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1135039055815114796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130855776895174) (lf 9002839847275296391180) (lf 130855776895174) (lf 130855776895174)) (lf 1139548161054703836)) (node (node (lf 42334217707533) (lf 10939449420) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664260750) (lf 1080983764853276756) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725718491165) (lf 11140726822) (lf 68725718491165) (lf 68725718491165)) (lf 3227941)) (node (node (lf 10182981046450943836164) (lf 100059182366744) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639145) (lf 13557555274) (lf 12416639145) (lf 12416639145)) (node (lf 1080992019110461608) (lf 14093533264) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3424599)) (node (node (lf 221199) (lf 1080949679992700956) (lf 221199) (lf 221199)) (node (lf 106115624304800) (lf 91268592222216) (lf 106115624304800) (lf 106115624304800)) (lf 16577880243) (lf 927831143100301328))) (node (node (node (lf 10000343173) (lf 837765199141748782) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 837769591349788726) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033618231379) (lf 7748398204264028389396) (lf 50033618231379) (lf 50033618231379)) (lf 2056431)) (node (node (lf 3154255887) (lf 138549404860502) (lf 3154255887) (lf 3154255887)) (node (lf 12685090995) (lf 1044909887320743944) (lf 12685090995) (lf 12685090995)) (node (lf 1925349) (lf 129753781469226) (lf 1925349) (lf 1925349)) (lf 3440943)) (node (node (lf 10330320810210796666888) (lf 102259682131992) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 94905178124558541550600218) (lf 990896933730746424) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68727060930605) (lf 990893079265837112) (lf 68727060930605) (lf 68727060930605)) (lf 3211625)) (node (node (lf 1318945) (lf 783718699776720936) (lf 1318945) (lf 1318945)) (node (lf 5436399685) (lf 129751499767816) (lf 5436399685) (lf 5436399685)) (lf 16980549861) (lf 107214597963800))) (node (node (node (lf 1122313) (lf 107214598144054) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 981886979388571706) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327135043605) (lf 93469494558756) (lf 64327135043605) (lf 64327135043605)) (lf 3244301)) (node (node (lf 82209907356971112272592904) (lf 8855193839290336739344) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443220133) (lf 81370236354580) (lf 16443220133) (lf 16443220133)) (node (lf 7852597349) (lf 108863999754296) (lf 7852597349) (lf 7852597349)) (lf 3375425)) (node (node (lf 1286173) (lf 756690504405811228) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 1062958370959122502) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584210991) (lf 1044938474622943292) (lf 7584210991) (lf 7584210991)) (lf 3252619)) (node (node (lf 352291) (lf 1080956277062533160) (lf 352291) (lf 352291)) (node (lf 99740291179273090748661770) (lf 7748524298456525225992) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8389615707) (lf 783715955829489692))) (node (node (node (lf 5033271307) (lf 1080971125435793466) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723173) (lf 113255469662284) (lf 59927477723173) (lf 59927477723173)) (node (lf 138003542139083) (lf 9002839860469435924516) (lf 138003542139083) (lf 138003542139083)) (lf 3473689)) (node (node (lf 5570453523) (lf 1134986279256686608) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 828755796300333098) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577798375) (lf 134153036005436) (lf 16577798375) (lf 16577798375)) (lf 3293515)) (node (node (lf 103914654638221) (lf 783712102170083356) (lf 103914654638221) (lf 103914654638221)) (node (lf 516155) (lf 1099005865245966440) (lf 516155) (lf 516155)) (node (lf 13577312605488510992464) (lf 1044943972181082182) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 119857706909763)) (node (node (lf 30239724216359) (lf 102260219002924) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162629) (lf 765688907835981836) (lf 59928820162629) (lf 59928820162629)) (lf 68727329366077) (lf 837761900606865448))))))
set_option maxRecDepth 524288 in
private def p21624 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe421d8c3a307610e9e1d3844088ef12b423b441589621052239c4ad08e51a4637586908dd31bac37446c58dd61b12341c6eb0d0519be375866e83531cdc0d4468d8e6e1a32386c7370e191b7639b872e8cdb1cdc33646818e6e1a02352c6dd0d49198e36e86628d9b1b7436640098e6a0022330c7350cc11cf63a8874e8e171d4438546c18ea21b0235cc7510d711c663b087188e3f1d8438f46f98ec21be239dc7690ecd1ca63b487288e2f1da438b46d98ed21b6235bc7690d6d18ee3b8863a8cb31dc432c47278ee21c9a38dc7710e351c163b887048daf1dc436b46cf8ee21b3a39cc7470eb11cce3a387328dfb1d7c37e465f8ebe197a25dc7630975193e3b1864e8e231d8c388463b8ede18ea25dc73909751a6639e84ba8d2f1cec25d41a98d2e06a234ac69503511a4634c81a88cb31a440d440098cb2002232ac6550011194e32980088c9f193c004433986fe0ce219ec37f06790cfe1bf833e88eb12b423a446b895e11aa234c4af08d111b6257846c882f12c420b43dd874a0f72221c3a7088538ce1c38e329c5307947144e21870e3882716c3ad1c59381e2938e06889b16942264dd38756374a6d8c3a31b6136f62748dbc9b9f0dfc6e74de18756378203dc38b00f50a761c5829c85470e2c151426783ce099a135c1e704d509a60f3826887d30eac1f443e387560f8a184c38906110c361c4830c861f0e241874445875a11121a8c38706a10d2e1c3834a86930e1c1a4421d83ca087210cc1e50431087e0f2821e84db079c1364447875a111a10bc1e5042d0ef61d483bc860f0e24183430b87120c2a6cdc3871b350af60f482bc84df079c13743bb87520eea1dbc3a9076d0ee61d483b887cb0eac1f243e787560f9a225c3ad08950e6e1c2839a9caf13dc6f44e1183ce38426fcc1cf1bf139562b4858c80ab03d402a821a8cfb1d8433e4e5384ae317a14fc217043a141c14f46ad8ec21ab2728c6d30e471cdc39146d18ec21b42727ce4b0b5939362b485889c971bcc3ad4e498cea1d6a723c50b0a06176a722c54b0a9a136214cc647053206f2721c0d501a2009a720c013098602ea71fc4cb0036086a224c3ad089138f61c580cd00f538ee0e283571c73051c0b5468f8dd61a3a71bc16b050605a271ac14b0bc610fc23a4e338bd60d2a718c5650ac61362224c5a5089138be6878c4d08aa34b2224c11108910d361c3834c9c5b041c2254e2b8026006c0384e2980a20872713c50b0a0e191a156c1e1055938961418bec9c470eb408384489c4317ac1a64e1f875a112232ec7350cb9387640387c90632221a70dc7c70632221270cc03f00ed385e1d48501077538560f285030431384e05f8290869f0e1c1a74e118a72024c13642a187160a82707c385039e0e6a706cbf9180e09e460b4c338ae215b426c4c2583be01f413143f79c1a0fdc61283f318650fde70683f707e2309a1fbc3f71c1b30b461584091841382e32486088cb70e94293865b1c0d35d61fc83f51ae9382601a8e049c0f077c04082629c0b139c1d846f38e6a1bca33ac7350ce919de37a86dd0ced380e26384c90bed36762868d9c9c03033c211439d870a075c1ce4dff83ae0e7a6fec55f070602fc1474dfb819a03ca6fcc377073d37de2af853f0b0137d632583949be7074c1cf4df18d5e1a6a6f7c0f70ce137966f386468d8f07546f240f78ec61b1a078c0f7035e03c26c4c0cf01dd35ce6b98d7109d636226b9c4e509ce35ca226c11108990bfe1c082fe9bdb13cc05d4deb89e637a602280ba8d771dc435d46878ed21a1a6f3c5e70bca13626f2c0cd01e9378e6388c9f044a2eda0fdc5310ae902ee0f181fa816f02dc00680ba8437079410d4de181120f926cec1e51b39377e69283f31a310e861c28325074137566ef8d711baa35a26efcddf07ea0fcc6184ddf9b0610346144ddd8a6a0f941f1801f0bda13626edc385074137660cf80e29baf052423b4dd587f60fcc611471381ae1c4a6e9c08907cd37460218101004d373e2f1814b067937362b186469b970e1c2fa86469b93075c1d04193819a074c0764191832206ac0c94a4386320c5c5214dc789c607ca6e2c5690b15370e3a1869e9b831c6c3b886789b7f17f422e85ae9b7b076c019828103e936ee0af811e9b73076c13881f49b6f149413d85468ddf1bbc3a1c75f0e8536d60bf80eb016136ce2ff85ae8caf195c3ac85ae9b6313ac01c845f076136be22b80fd023d36b627681f49b571a84339c7470ce51a4e0d487290ed21a4a6d4c5670b15369e0d781ad05421904186407b8ad20a8203cc07b001601e26d2c5d10c8d040e1d5853901260f92080c103020206f239fc6c70ec61d5a389c57308451bee1c5829e8d671d8c37d4005800a000c35947038ea21c0a357c7630d5d1bfe1fb8d088d93195c38946518ca21cfa359c3330b2a0aba353c6570d91196e1ef865b0d650a6e1c5829a8cb7196c37f466b8ec61a9a2acc7510cd515562ac84bf0aa9368e09b8135004d0e7e1c2839e9b4302fc0724d9f8b1613c42c64d9d80ba08726cdc36b039e0e7a0d3c1a7033e178419f860b0dae1dc43b2439786fa0e5a6ccc06d00de009a6cbc09b01b936565fc8281197d364e5f68c7704f6317a6c8c459089e352a0f8c1db03e1363e1f884711145016602a805903793636141827917f1362e13c827f18bd) (ReplayFast.packedGroup 6 0x153a7cec5f906f53e6e32f80a49f331d242c14931870e0e2c1c2893d1262095c4914f97870e0e2c7c44f95870e0e2c76c4f938b2a03ec7c882ad01ee1d5c2d64f91862a3e3e08e8f8d9c9216b27c5c07d0151197e32f869e9f13021c1334f87806e04746d5cdab03e53e1628083bc9f0707d47c0c5ad1eff1ce43504f7d8b2a16b27bdc38907163de602882169eef157c2c04f7586fe178431d46cf8d9e1b7a7b9c1e703ca0a727b8c51d0b113bae2d18eea9edf17843054f6d813a070c0b64f6b83aa12d27b4c55f0876160a777c0c71ddd3d9e32085889ecb04c42364f638192032c0134e819d020a3a7adc1470bc20cf27a6c1d709690c062e18133060137260e9832f865e376a14fc1d3070a03347a68dc905360e7c6ed837306520a7a7acc3731bfd37260e980cd1e9a021c7ad8f53070a37fc6e4837306d20c747ac4f6184da3d7e1b48dfe9ebb0cac6ed4f5b873e0da47664f5984da131c10e800b01713d5e39e868a9ba3021c0f38dd09eab021c05c4f53865237d27a6c3851e9a0ca46e44f51982a0a0463a4d85980a0a04634410f87ee1d9c6b5840d1b09042e087810b03793d360e980cd03263d341cf8ddb06d20c747a882a100a238a4263826d001a01da7a8c0cd052a3b347a7c00d002a01da7a6c6fb053615c46ed8329063a38a27a5c3751be50a7e18e829f1e93002c00a80b89e8f05441a74f458bde17cc6cf84d89dfb019477e4f4384160a8a7a0c57301ae109279fc27315d53cf66358c0704e632c278ec1331e393a7e1aa82571d3d3cee19f83970db21b8279cc0871e6f14bc13546b984d6022c04380f28d6b095c1aa82850d6a1ae435d86e504c618b41cb4f3581362fb232ac1c30c92027432a4dd9838619b43468dd88d2b1a540714f338092082278fc5731e3d3cc614d81b9061d3cbe03281429e5b14dc1364f2b8bbe182a794cf1302d53c9e01f80729e4b375c0394efb826206a220bc7050e363bec20b41a784ae069a791ce4305413c861d683ab09093c7e06b82a09e3b170c17f4f1b8e26384471a4f198c92070c29f809b1b993c5e348870e82af055c0de4f158646376a789c68d0db53c46105829d053619040dc830c9c6b035c71a4f0f83a212d275ec64b1d7a0a3a776c3871dd93c360da80f49e1719f4371828e9e13016c28483bc9e0f056c1a64f059bbe34120b4c11702d13c0e1cb816d1dc31a3437346558a7a3b820a6c14d029e3662095c12d02560ab435386549db7051c76d4f01829a053c0134eff82aa06f276dc35f1db53bf609781429df718dc23646958ab21a52383c7290e0d384e28880671c253b2e76580e49df315243a2c6630e893bde32583631d553bd66098c0907e23032779c70508293bc61ed8eef8ac21052776c5ef069a3bae2cf86469dd315841314ee7806a02a2772cee508160fe46814ee59a120fd468d4ee38be60d3a770c0bf0abe373276fc3650c960e5a76ec63f069d3b6e2f0833e9db314bc1344d69875e35a276bc64b1dab0e5c3058ed38e761b82755c1cb013e3aaa768c257067d3b3e03280e49d8f026c7634ea78c9a3a9a766c29b054215b41364ecb8cfa19a2764c6a50de93b1e05f825701c637f4762c6bb0cc93b0e1d783db1ad13b062f183db08ed3afe1ca8ebd9cca050a75dcda306193ae606384169d6f17d42444eb5876a3ace2e18eb1826611b2757c0c1082e0f242c14ead817e3aae1cb8e8101c53aa606580f49d4f3a1473585808edb14f4324849f0292177c1ed860b1d1211da347c68f0ed93a960ea8ea3819e03d2750c28117fd3a7e0a585e3067d037611280dc9d3b014410d4e9b84d60d426eccdd902d93a66281821a9d2f3a041cb4e958262050a749c1d1095212d2748c06701c93a3e28683bc9d1b06d40774e8b8292125c2ef84769d131b743b54e5d850236f46cbcdc30a911d962f08d970abe095c3a486bb0dae397413141a78bc2182c0d387650d76098a743c11702d5161619f82550df515fe2c2862d0afd3a160e28e838c9a0e5a740c66d0dcd39fe06686fa9cfb033472c4e7b8ab2039273cc73d0b0539de6848401182539d601e8e73811202e2738c3ff181139be2ae83b5082d39b631483969cd71ba43aa4e698d0e19ea733c3190721399634086e69cc710a4730c3db076a35e272fc3b507a939760cf833e9cb710fc23a4e598ad21bea71ac5730df538962b082909c27039433785828d931b243784e098e721952702c5df08e937de1168c749beb0e146e44ddd839e376a6ebc04d009e06f234bc0090d2d373607185810cdf19bc3aa4dc78ace10923a3c5df0e8d36fe06080e49b73159c2c64db598da13ac63c4dad88a6310a6d3c09b182d36862b4829c85330e2c14c429f83ca0a7a6cbc6491bed35d62728dbe8ee313b46d9476f8386365a3b4c4ad1c691d9e1fd8d748ec7103470447618bce373232dc0810cb51d7e13f8e248eb30e0c709475186fa37d23a7c3a31c091d1e2568dd68e6f06c46d34735806e36b2397c4ed1b71076e0ed8dc68dd700f46da439987563772155c1e105550a3e1be839884c70e0c14741df83be098a130c1df04c111060e58da086030e04180420983ba0822103c1dd040d0a461c1829087bf0e941ef42fd87020bf219dc37f06750a361c1828c83e7076c0f941f583b607d2157c1e1055d0e561be839487270df41c9439186fa)) (q (ReplayFast.packedGroup 6 0x1d6e29785568e6b14b41f246978a720f9a1efc07f0a460f7a339cacf02c21d6c33a8dae8af3149413d8c2486070c0c10e43df87f60f7a2a2c5bf0c4112ee01b833301f6077c35886af0d4e1a6c15784b703e90b0623c8e2c8407080c58c420589da16540f982ad01ee1a6a101c4bb15d601241608ac483bb077410182050d2d0b4676f82c58cb21b7a160c387070a0b041688adb08b6117c59b82c516750b4616082d10a8a2b6422f857916fe17641754671899e11122bcc2d71faa2ca22a2cad908b6117c2a28189164d151657b822709de00ec0f9869f0e860d4c1c38389070a0dec2fc8b2d05ae186c30c8b3f16f20bcc13a85250a8a27c44f9896b0af20cdc25cc1c51e050b467cb8387070a2b5c22d845f16162c34162c1891f510b061688b0f15b20b141608b2c858b03ec277803b07462bdc0ee838707161654162873503e619c4101820503fe289412e825f0d2d0b162ca8f80858312e41608adb15ee19c417982d715b90b06277803b15ee0e1c1c282c5058203ec33882f305ae2d0430c837b02be062408f8b3f0ce60fc437883b08ce30e1c1c4838b1482288412b89f6858313bc01d8af7070e0e1459c861906f60b5c0c48b31166e088c1f882c103e50b16277803b04ea0b1232ec3b10dea1a940fa44b9897213bc01d8b3315c603ec32e8b6304ea07d435186f307620ffc5b0465d89de00ec57b8387070a18641bd82d702be19c459e44b98cba12e45954671823e088c6d544b98c3212e232ec4ef007609d43388adb125a1a6c35187110de60ec42048ae90312186c255846f08f22b9c07f865c925b13bc01d81f48ce309d4277803b03ea1a6c35187110de60ec41ff8409164e062430d84ab08de11e45b480fd166a19762cb84428b370fcc29185488977012417285d705d9001e00382ae897313d4296855685a33e5c57c42c583ea0fcc160c6a30de60ec212cc4090e9d03e62808faa80d712e4156404980d62bac12c82c700920b3407c8fa116322b645928b15159e1d6c3798db107fe2c8212cc2cf165901261678b2d16322cac07c8ac51f2a16a47d086431cae0b34160804915ae2c2457e803908be03f4162811d0276096455942c581fa164c22f86710ce61c4437884431b6211bc7d98b0307d62c12024cb111cae0e8c2d4864315b22c9401c845f0b2603f40248259848a176a024cad915ee07741c4838b156a012409d811d126219c47c8864f123e096449640f981f213ac58c40f980d603e459684e1059e175457940f995da0b3c5aa406b83d601ac5a784ef09da17545aa406b96320b4425d806b158a2b645948b7101f20b1432e40f99f422db407c803b070e0e240f986a30cea047408f815f157a2b1c15e859b158604ec2ec8b4296e33e8422f803b016e2c940af85931f1a36ba5b6c4550baa2dd256ac01d001e02d2568c03d00e6005405a4ac7807a3ec255ec00f003a02ca32ecac715ed01ae1688ad915ee2b441118b19007612ec0f58fa103e61a8c35086750de61ce45628ad500d61154592406b95ee00ec06c822303e61a8c32e806b0cea2af207cc0f91fad2af601d838707122af45b882bd16da03e46dd4b718b362cb25b6c03d070e0e2415e801d01712af655e85d515852b566d8845f15aa16442d64ad58b520c447e78b6d08be2b525b6c45f1f420e1c1c48daf023e2da407c83ff07fa0af45b88b6d099e130430e855695ab0e1c1c2815f1f3a16c2568cb1905a22b42162c2c516592b4656c8ac515a22cb41628b1095a300ec7d08ad503ea2b445924ad59f2e2be45888271057e2c52568c59308ae3e02035c049027601aa567c4570b2636ca168cb1905862bdc01d82d10eba1a940f98ac784462c42168c2c91f961304267859105a23e845be8acf15aa2b1c22985af0ee217e42ab8ad096fb0b247e5810505a23e845be8b2d162a16442d7860100863f1c5934b7d80862e045ba844f1f8e2df25c0c04308a611647e38b6c96d72cb42298b2495cb14f46e644bb89760b441618ae496cf114c2d64ae58a1e2abe32185da89772c6425d83cb15c912ee58c803b15ee089c7d081db0d421ce425d845f07962da42c985ac89772bdc28781eb03fa0e1c1c484bb15aa166c1e782bd155e003c00b82c5049601da25dc4bb1f2e0f2c58244bb80762bdc11381db03d63e8425d83cb16d112ee57b84f90a1e0e1c1c480fd08aa0f3c1e584bb057a2dac1628017001e2bdc0fe824b00ee2ad225dc5910b360e8c57b81dd0d361c4425d84430a4a149c2378b811f662d9a7dac28103e12bde57b8fbf16320e241c58e15047e3ed458e83c315693f660c180b89faf03f41c383891f420af42cd8b749fab17541754b4f969e138c2708aec969f2d3c2778af29fa71c2c3904fd185ce061c0934fcf85de3f2c1734fbf9f7e2bda7e6c4bd098e154a7e5c38707123f2608282bc9f8f06140934fc5898e155a7e1c47908893efe7df8b289f8301f40524fbf96323ed41e08b1c9f7b14e4049826e9f771bd435281da9f7313b40f94fb78962031c0d44fb587120e2c286805d043d3ece2968dd29f6301cc00a80b28a8f1a6c351869f0d6619843a183df014a10cc2a34faf9dc205aa054c07f0d4619840544fad88f2374a7d5c05307793ea630d837a9f4f057c7ce49fb86be27ea7d2c13b12613e8e1bc896e9f430e1c1c481118222169415e4f9f8a5a) (q (ReplayFast.packedGroup 6 0x1f1a82ac88708522212812c1ad2049414e25f857494a3293c2148a50a03f132c80f50458c8a18fc82250518a620f92827c645209b021404181bca097015c1dd50498a6609aa823c08f03794116713821ea08713f42838250a08305cc05c4f0d83563c3256bc2b115ae06cc185503f808602e400e8126932726442148992a07b12a47b55023835a408a81dc015077540e61ba8dfe861f04a41875037819202e281ac53304d140ce00a80d51d9940c62b490149b0710ac1ed8d829e63079c0f281e91e6140be1958df487a70ed40988eb90e1219f437c871f027e0f4c22a8468a05b176c1678252a05713f428f50298c2e155a7f4c4c9099e15d23a8c11703920d9424e87510dc61b9c33e868d1fd13c1e15c8f06a04f37a405d804101e104de1858309026e086a812c1b901e9408e0dc80f2a04306ac1cf4c57822e0ebc62b40a783aa4044021806f014d407e2688574a03b14a42a84fd39fa6399a80dc15106de0ac41a6501983ca07a418450178a662cf27f4cfe902812cc631f8b309e5337bc1af81471e514056294855296e315bc5b850138026008405c50118c8a403e08081268c4b12a41bc86249e2b0c7c1058f14a01b010c0934f15856a0c2239bc1e9075a169426c432386463c541058736a0170ca4804c3750739401e3db87b909b13efe005801502f202e2731c2b5061535ee3868e669ac300f403b45e38bc6052c23a4bdb8852283a517c1e703ca3dfa516cbdb1af60f3c6b04a29811609aa383ce6f0e0e39e2347c68f02d5289e5148a27145a398c5174e9d801600540e680b88677178419d4a05940a10a450149b5936a10a44d940559d3a0152781cbd31e0609320b7c11702dd39a61968fbe827b39a409e5005826611aa5cccb991d99400e19285daa0033fac05c4fff887e11aa7fecdc10285282e217843514151c8609783b50b8611b439087250e161a0c733819902853fee0ea8dfb1d262e6405c4ff78c823fda7fcc20b063e092a7fbc32d0bb53fd61588ad69fe706cc1874ff1822e2df21cac1c907293fbe25284869da71d447698f2a999700ec1d84be599962f927f6c10d03793fae067808501122dfc7e384209ae300ec0f94ccd802e01ca665cd71078636025d3cccb199a0f0c5d34fc18e521b820b8c03302e23f0232fc033000205c632f81f082df05bc0ca81708a8b18fc2a24fe9833a05aa7f3c09d13653f9622f865c9f4712fc25e8dfb1f453f8e0aa8d989fc3246c4e8831513893f7e09382ea9f473e8c0794ebf83923afa7e2c0851f893f7604480b4990f321c6eb4fdb807a321a7ebc0cd16c53f3e543853f15113f2e0ad83509f67017410d4c818a7e15044eb4b9981a23eca37bcb990dee32027e3c05b07793f160bb80b09e0701741dd4c87810a05dc05c400d801a3c0a37bc3c3190d1b3e1da8e5f08da1c6c37b43958d9e0e527dfc6410b7a146c2ed4fb59f6a26d27dbc315062e26c27d4c1d5097e12f43638fa89f6b0ed44dc4fb3810e0a6a7d8c3b508d93ea607a8fa3819e15d27cec4a514393e460e98dda8157082c18640a783aa03b2000c0ab0002029a7c6c0531c2d26f64de853d13653dfe066829a9eb703347a8c1cd01e93d1604380b49e2f28444fe835914053c0e00a80729dfb07340c54ef5937627542a189e69de3014c1dd4ee993ce0d8c4e84ee5839a03b25b0c0fb16c12dd621d8b748ca7115c329454787da151a2d6c63f1e89137e26f85ac8ce713943394edf9ea234ca76ac1c71df9195621c86548ecb0d743b24ead83963ab26b2c4fd1ac91976277865c9d8300cc7da4eaf806e07ca599c0351665166e273859a9d1f0dd47d14e8d87063eda73cc0c71de139be0a58ec09ccf10bc7374e51838e399a130c27b04c12f7609b8bdc9c930d847424def86be3d6a3b1c1c51dbd0e8e1d18762975301045d44dc7819e371a6e6c32906f536ee0d581b501e536ce0c2818905dd2f2e1e08bca84c301f429282609b5f11e41f34dab80a638626bfc4a71e1d35be04380830df5359629484f109b1309628283ba97c7015c0de4bdd84220c325ebc1cd019606f25e9cd6517a630941e48be297a735945ee8bd3078a2f5a6b2cd6f184a35945f14d6f97ba2f426b2cc2507a2358a5f1cbe31add30961e683cf078635fa5f1c3d1078e35925eecc2517c60f045ee4c2587960efc5f04ba9848a37b25c0caf7044a2ad25bfc0cf03792df60e4814096f311ac7288f1c8f9b1f343e784d896eb157406086e70dca19b4386873d1d5e03925b8c56b09b12db629f86490b010246048848107cd197601d865c96d3021c1364b6383aa03ca2c2c145036a16125b0c59505592d561208076969f115c2d64b438a4209b25a0cf7f03e52cfe26784c10aad2cf6043826a9567113c1f88ab2967714bc1364b0d9e2e105237ec05100ed194e2c98b0d1b5d0f7e32986fd07bd2ce62ca85ae966f12fc13646578cae1bc259ac4bd1f892cce1fa83b096630de43104b278e76181a586ce490b5d2c2e31282d70c3d2c260638ee8960b0a3c581ce790dc92bf6769860895e7041c223444d875a1132576c52d07c52ba602983b895cf192c2ef8ed495c73b9477a4add83ca078c1254adb80ba3a3a56bc3711c41047607d8595023a37bc1574acf8216387a561c1ab1d192af61398ba88a8f01fc291854686830d0470844838bd2120a559c4711509) (ReplayFast.packedGroup 6 0x35ce01480a70ae615c47788b9b032d352e0a18e6507212e4e0288b929a8314a42a9906720a534565128a2b06ae2602667ca6d06c2266a623cdfb17251ae635c8c471c5d31f663e8cfa998f13dc05d4405880a102c6824c4d998e313422c8c42998f117422d8d0e9917029c014803d00ee3a4c7a44c8798e2348c1138c9e98fb31ac1138c9a98cb029c0758645005200f403b8dd70c7e31947df862298cb029c014803d00ee03ac3228c8697df2fbc60e40a7814e03c2630c9cd199d141e0ea8d888433141c10c4c5798ae3c0a5f9c2b11c6508b65d68ce9045a32625f7cc6104f62fba4e6c9cd04ea3a824e6cbf304f631924e0c917139a0c544e04c1d98fa30741398cc698c7364c13a8d94972b09ec1418c6294a3294413d82811729315e735907e97cf2f9c7414c5599d2314e66e83cf1759313e0348142987f11641d84be79cd636b24ffca0712ea0d5c4ff4bdb83a60dd41cd4bd9989e31542298c5297ab08bc5cf4bb389ce138464544e389c613a42778d769727141c10d4b919b6a13b42778d0e971f2e3c22f84551a952e3e6a084571a792af655e8b8f1722114c5c94abd957a117c22a8be6957b2f6422b8bd493df010c830461b93de2ef430d8b9693df27bc6fb8c5a93df08cc1128ca08d7338bc22b845f1a0d186e1198227173d15162c985ae89fb2efc5cb827517490a4627e8d0505222ec227ec4fd05220efc5d944fd93de2eda148c3c7079a3402053cbdb0ad2405c5bf90250ace158c27e8abd005218fc32085451bc214642dd85d91662187c4c9901320b238c473185bb1bd2029c7a5903f0c361cdc14886b912ae30f64928fb713e92f965cf8b9704462eb25edcb7f005213f47d4851e974f349413a8cb68a8b159c2a28c2506f23d2255ec645157a15942b3858717a62c0c74e8c24973713f4278851e971732f467d827118e92dfe5bf8b85976e348c5c1c3cf1a092dfe5bf83cb07a22ec25bfcbbd079a342a581d0251e1a03d45bf904a957b075429486451e1a40943638b7f20a6154a2a2c5670752309400c863f0c4215142db8e3094a32e1413a8b82946f2e2c55e8b9a944f0a5482440a5995e02946024a0b8502365a502c4e903e5186e172861b05d50296292827b00fa3be405240298052147484046b98d72029a4f7c3c31a21264e66e8cdf07862eb237bcd0d1a2e0f0c5df433998e20a0460740a79a1a345c1df8d248053029c03780290ae615c47788ffb047e065a0fdcba7146d029e3638029814e18fc014806d00de16ec8408b310c4213f45d48371206a18fc30f84a520020ef47f481fb088a0a4437b833892af0fb41ff8d028def1ae45058bdb14251ae632983bf0d2732cc13a8c6c8ca731bc13a8cb4867334341df8d16852334946828cb71a4e31c46ef8d1f04ea114c32e419d8a661ae20cbcd1501df341468883c11a4500a631f80a70b7618841b8903506a64204287861f16620cb48218dc90bf2156c0ea84a501de416c078902501ea3fa40fd903f209e02f422280b9005207dc12482eb03fa0a9481f80950916065c513899305221bdc35e8a0514a21b640a382570671065e3498197033a194c4d284b912ae19344f74653988a349c6b98d1f1606194a5d3cd8b197e09c463b4b0b996209ec67e4a6584ee363465f4a37996233f413a8c6a946718fc58546f78dee281c5018c571245264e4c986f712dd1a4e34981c51606255c50589ee92af07144ab864d20f212e42a08149028e297a4abca330852299454a8957146e095c1d7811718792c0e0e28a910dee27ba548c64d16063a12349c6930dee26964d28435085e26624d2c99f0852269237bcba717ca09d437b469386fa25cc4b6897912e2243c4b484b1018e052c73781c90d2503be06781d5094a09340774a33950e2a44530895114662a3408b8257087e30fa4f7cdcf1426280450d892913de1b6c0a38e8ca10f0dc41a74dcf943a373c500508586ae0d844fe508386b6293a085c10b088d4166008801f0171189631f8624849b19142b5856f1ba63fac21080b91f8e003c82c40a78a5209342b480a70aa60de431f85bf0952188a7d1c1f90aa53c0e326828e814f09342b480a70a52154c0ea8fa29b5b19342c040a79b5a03ac12680cd0ad214a425a80a70c3a185c2a9806f03f20bbc11e8ffa9b5b14a412685690aa615cc2b881f909e23c0a126c24d0b0e420268ad0831a29311e6d68c46a1070f141e58d009a2b342c1df8d14a08b13c42a9424d8a5209342a98379039a417c322863f098a07e482985bf1f46033c31180ad02f2061407a81bd1b3204241764105820a049a126c5290aa607e4278824d00de414c25e90018c8a419c0ea9000849b093412980f1063e3d2482250818c820cb483d507f8c9a15f283ec64120f716ec2ed50798c9a15f43b3ce6b1d0505c613981708d1f17840a384618d1e182a1fbc3f308c1043e1fb810f0ece103c2058d6ca0ef0f6c614404b80960822743c49d1d0d41d629e8f6ea0e7129430f5071979a0f0c6a0506f807a01ca836c1ab0969415e008801f0165398615a85a68f9f1f243e390570f9e39843e8506b8b6e0ad4173506982123fb27f1c1591fc5419e0ea9065819e03ca831c24104720c3282fc3a920bd41860838126a0bf0eac80f905d819e108282dc505076d414e25e90529d1b04c4746505982ba2dfa82bc7c90852)))) (q (q (ReplayFast.packedGroup 6 0x10940dd86468837066c25785a7054a0ae47948a5c883312b4257841b08322a2a20dcab90833120423f852309662aec20d8419157e3f1c7d581bd13de2aa255fc5010a122aac3234abb876e377c2808aaa957312c425684af152e106421a84371546242455c852d0b152ae625784ad09622a5c20d8dd316c52ac620d81bc954f0f3455f49ef879a2a9a496c0110046049a338c4790ce236ba364ce2309923eaa359c5671c01148e1e58b1a89b701045aa44a1802e049a1d3c41b2095055e59784bd02ae2c6c1e683cb077e2afc7d58b5c82af055c58d42c1a09a03ac837415789e20f341df81570a4613cc26084bd05822ac455c803b074e2aec1de80171c3d0e9e25684af074d0b0627984ad095e1b24578803b05822d641d3c4530b260e9c3a742c18076130425f84db09422b34140892d0cba151c22c845f16ae2d6c1608ae0894312b44f7874f0dda1bc4359873307ba2d5c7d68b5b0bfa12824f7c45908be2d6c4f78ae08d9312f47d5452389e212f45af8fab15810e9e36483a682af131426184bf097a10041ff83eb15a62ab45af8ac116ca378420d803d00a63f1c6e98089004e055c075807287bb12c4256852307b93bc608380268b2f165c1564edba06a3ef42114e6387121724323475b9cfa3f5c6e28d9f0d8e35bc5a1875a9bd319346f4469781261a5a02ec05d1cc53b561bc86269d83146428a84d89d2f159c25a81af08493a36008801f0169398e28683ba9be337c40fa4e4d8ad23a347268dff1bea0c74194837506d22cd47488b3b1d2d01ee2b4807b1cc60a7275cc1471db63c4c7b64ea189da3e0a74bc29d0df6035410e4e91802a034410e807a8b3b16842ce86469d1b17646fa4e81868e3cb2731c0d104d9389629d8dc48c0b177c24786049c27072c6e0c363072d29860e584311d21297e09181251c85288e0e58355072d271e0638e2491db045c0a08dc108d517162e385c509b119be21d864d088219bc7b4487391da288c2ec806510e6298428e89c700f20c645d648738c9a072c21d8873138e0c64731828f03461b8c33e8d6c90e7143c3268a59147e0e2421d85d50ba2072c28b851b13fa1934439887114be1cf42bf85830a7e156c6f28a6294bf193437283971c920d4c1b1898914c612a452e8a5f0c4529660e583151e163b52511c93f11da072c52e8a5b1c2604c452c8315147e17242ed85a90b76298c3258a230ab21b9474083969447192c03281cb13fa0d8c1cb86e30dc21b9433e873b0e7a04fc08b898903a2288c530843b0a7e2db431986069447192c1c48a230c8e17743048e85891612d252cc13100ca072c52c4e8186c627f2722ce450b8a16cc2ed4e6b876611b272ec1cb1cb9398e0e580631cbb3a040724e1383960c4409885d900ca29666b6867f0cfa15643718a591e06298252cc58d1447159c2b48a59144610c42204d6d838e3cba52fc93f026217a452f8a5b0c7a384c83d81c910e621c46b686d9138e298418c8069028638be7328f029c270724098843f06220c841968a3f138e170c0348ffd08d537de6fb8dc70ace03e42c64df7819e3d426f4c55f017e04aa6efc3b720b6375628486469a8f41c46a34dcf95b60a842b9905a9b6b3dcc0138e4300a20a826cbc011003201d26cac0570771364e0e583969b1b072c3268b75072d116e6828d2108b63112626ce9701cd31266268d091a62117c6244d8b8aba10bc2c14d6d8a36145c6f34ce98c7e162a36cc5190a2a379a35ec35504ae19342af86bd04c606640cf8f3a8d7b1af435d86d90dbe0cfc0ca8e8282431c34361411b8a3a1632001c1210006046a632c5010a3d15ee0d7807a882b0f6c2ae86490a7a124c2ef857b0ea61b743868477033e10524d6c359135919ce288857e806300c43394bb389de2eca4f7c18513dd30f62f5908697b717a47f74b0d8b963c52312c5f51e0d187e2b08eb88b6f13a4760424d8a1a3eca0cec4b1161904ae21d8e12820b04bc09540a78c7e2e6c052c5bb0c4100a608280a70c7e07543128ce9175216ec310861f06e212941268d6d0c7e041431083710b6e2f6c05380290bf2036432286411e9e322463280a502ba408c0798c271bae0334623819d061a16fc61e4ce98b6e41f2630cce919be0f0466e4b43807a3182052cb9119d631a466e8c050076103472e8b43014935de01e9022820b00a42db80a7198e3dac749861d0c2e322c173803f02090b96172861905d52e6e2c38b9a9917187430b82ee98c33a4c05c465f82c2197a613cdd5184e0ffc20383ed18412ff62b983ab17fa41422dbcc610b6e17642c74c89801e005c03b4c618b6e029c2c38b318aca159c519cef1032d1ab606380a30d6916fe6c98c631b2a09cc60b45b78052029c6b986ad0ae628cc2df85b720be2dc2519cc8b14661ab4598863f0c420dc4126c0cf03aa129412690668d5b16ec3569053005240ac0538d41032d27364e68c61186209cc64446ad8052029c31f8c8b0c420dc406686ad1e9e3b3401480a700a2075462346ad807a1bf45cc4237846e1ab43714bf1917a230c21f88b6972b2fc45ca4d6d8a620f8a616ca03210a25c2613cc2707de10046b64c27984e0fac6164bfd803e30ca5f8c28304f209fc5f54b95972a2fc413a8bfc972b0a045ca4d738022006403b4d4180a63092663c041198d322e6458d731a81356e1df83cb1ab5) (q (ReplayFast.packedGroup 6 0x8400983ab095212943f380b3111e222404e83db075e308214ec48b06fe2b4c443842d018212c420887e7013a051c1af8eb914fe0954342868b0cb2156406f829d111a04cc42d820b00ce200a208c48b15a6221c2168adf111e22241ed8e6f0e5a1c0c712841094ff027453f4af1876a2232208c3af0821208604f882095df22143cd802100260eac74985ed0fce02cc447809d20ed2b963cd8ad3110e224421988851a0a2b861d7888895bf129c55f4ad38ae60ea41d580d7084d2b361d68d3f1a92114c6a64acb87520eac2b384269583159c20f4abf82a63c8255dc3a917a52ae6010801301692ade15886a4890f13ac24343a1864a172418581ad074118d625e84c90a2a18d2556c5c90612391c09b4aab9e3e30941504aa98c22191a553c50906192a961ac8f6e8a1314247d543478a6e0d1c13745298a5214ac3234aa38dba11ca149c2931dfe2cea535cc3309b214bc37d49ad8a5214bc73f498d935a26341b28a6a935b0d5c4d644e39e3e414427145b98b8604c47fe8eb089c7040c14e44dd89c62ecc64284dd190516ce2d985b909b1022e297808a928b35bc05c4913922625120efc6410b19001e199800703bd022e59d826901160a8254dc0cd05412a660398041049510562158414952f14bc5b44a6586a62994706475f8ebe31dc13e8c16952714d423f83e6951f166423c844a951b082c1504a8b83960d8404d8c4c94ff051c1af816c81a7099c0698eda94eb3bac15e4a6f8c922b92531c42f1d4d297605184b894ab13dc1294a498b2603f47c7434386860af2508cdf51b9a0e7a4fec1d501123804322856f1fd5039e01f8ef081c303840cc80e693df06cc1a649ab8c96052424b84b88dff0fcc37f491383ae244c1978918867b18c419e4913934623347ac8913124e026c05b8221119a01e40338b869347074c7ae495b8c9241d210cc2191c2a16324aac08b208d242e1118225175924265ea8c98920b070c763490188f611120d0c4e90341220e5c78bd88f8f221444180268f8b1f1c3e2802691f70724785459781fe165a479c51d0b1d0f166aa8d53078a353a46bc5170a361362467c4d3098a155a445c88b14220d644fe488b86c60d54531487383ce16fc41141a180660a040d047298a82150c550471d89a613142a7471789a2130c2a74701871204d47f686a58b920c2a347c2b3060d19ee31f834c8c6b38c42c4462f862a24a22f8c041048a01da2a4c31303fe32622a3c5250a91148e0238dec890f114c5998e4b0a8911d62768b410a89119604380431fb106360a981d1094e0632230c48f0ed1106e0d68dda883318ac314843f08d611d4394871c87a338c42c6415786e60ca41ce406180c2055c2ea89ef15d20f421f6c1d30735018603084af15062b0403084af07da241406781d51b8e36e42808fab01e90fb62578061086e2a0a1eec31d0739069627a85568337056c2fa834c80c3106c0308157095e17544a684351b72256a030c1571afe12bc2e785d513de0f447d584bd0ade118403083ed133a0f746dc8f9e80c3055c2e784611b9617541e8805f1afe16a40cd81a5095e045c09f867b0e2e121c245846508ce10f41d78419151e018452e4487834a066c0ab85d507a2017c08b813f0cf61a1c2578f6b1e9a24045378873151e127471d44618bd2129432381b10969106e25684af02ae17546dc8aa3086a2a2a1e8c3d1154e2d4220cc3cb16de2aac227864708fe2dda1e8c3cb07a22ada1eec3dd0832191c23f8b4d07fe2dea20ccaa907fe2ab21eec3fd08062d4a030c49d022e01820d0c5471b7905ae0ad8eb680c306840cd81a50c5e0d7c347806102d5055e20c84b1095e17c41ee815715262a0c21a8ab90d662a721eec5ed096212bc54d8a8f086a10dc55286b31215055e2f88d7f0832148c59784b1095e055c0d581ad035e12cc0eb8487090a106c31e863f08921764211830b12aa268c53a8a49062a1d420abc419096212bc0ab894d12aa10d421b895b0d66233a0abc4190be235fc25a83ed0916055c1ee832b06a60e6a1f6c4b1095e26744d18435086e26ac35988d682af055c2f8848b083212c425783dd06a60d7c1b28a55111629d44468a6f0c4a10dc5b88e0111e50f7608b86350342066c0d2862f1d0e1184030c6890cfa04fc1e6806100d22d2456f8b4507da0f7416e870115de1a9450245f1883212b42578a8b095e12b42588a97086a10dc55186b3121117b6252906d17b512062f685f109b1106620c848111f612bc7b58ab891f712bc5414481890210641d58523165e12b4257841b14fe227c54583e10ba212d47b581b111f610ec54685671d8217b43234a7f896a3dac0e88901895e10dc1d788d709362d32240c419096212bc53f84af09623dac21b8900883b033c212441b96ee11645a84419896212b4257841908362a2c54b8435086e2a8c6e389088837120423f84790832122c0ab8b2f096212bc25984a5094e106c4f7841d152610d41d78a9915522d1c5a583c708ae147455b8adf1bae386220ec41908f2055c4f78b2f091611fc25284a7083612cc25783e11576159c20e854f157e2b0621a8a9c957f2afc1ff840716962b2c22b8adf0086404255fcb5308a62dca55dc4250376369255cc437120927be2918b5d077e2d4220dc3ab096212bc53f889f15062a3c4ce83e10b8a253408b841b16e2) (ReplayFast.packedGroup 6 0x8426883a90756123c3c887a90f422adc158828d0d8306cc213863f1d35123e41e83ad075605ac1d488870e2e0a34425885310a22154427842f076a10fc6be428d8c96067c1d683ab02d6031c45788ad156e0ac40d98483115607f4247843f1c0a1cb439886c10dd20a341cb825506a60d223b6c02110b21eb40638ab7056222cc0d984830eda225631f8a2706a120f61d483ab107a02fc063879520ba2182448c5c906190dae1b58e0e911f0c4414e836907390db614e836d07391a561d583ad0d29200671f880105621a12446c40108a630ba444c1852025221e1d583a920b9221669786ff1a3521be0a4849506c22972422c3111be91c5e42287171095216e21f90048f4315742af87a115a61e42422c55d0ac2215241cc02915352086032879490070f24236476d87520eac3b647f580ee2f4a139ccaf18d209cc60247f1819a2a323f5c07317a5037e33280de8fcf12bc25688ba8fb70ea41d58a2c8f4b0ac4174435f86be38e23cdc51d049d1db606784268ebb192c72e461f876a187a3adc64d0b051d1e7d78d928e2f157c458470b844a2eaa381cc7f199209cc60f469590f605ac45d46098bbe192c304468b813a1a5225cc09b09711a1618884828b0b13bc6b8457b89d616542cb86cd0eba2d9a27dcd7108a63e02241c5c9061111c60148e7e8867202c1da8806885b0ac418483070c7a27ba208c4ef03e10fce70d8804809713ec025439f813e0382191c53b18c50c1641480c7102d0a7614e889502d2223c191888507520eac82e8305110d0c8e4448885073e0c8c1d78d08873f0a7444a83230906223c442848d11110c8e1cf809506450e7e3cd829d112a0fcc20884a9073d10461d5841087e70a7444a8169111e0eac1d683f3181a11c4608441195c622121f9cc1306470a7444a8169111e12b40598323112221143cd80bf0706122c25488850fce222421c81c30292038c34a86650cce1aec3938687111a37f40b68769026609541a9886f17e6216a1cfc885013a1f9a191c0250036008400987c706460a7444a83810822221a191cab907562b8a0d3c35d034d0a7619187e715be223c4428889073e0e0444383db05390e7e19187e71112221456f888f0bf20ea41d583ad11221c5c29e8d83110e4174446879b087e10e46c343238bf2161444280b3108a0ea41d583ad06460d7c437816b073e221c1c088910caa41743cd439f911e221424f80b3108a104c1ed87470e5a1c2c82a8e788647221419188910702221c82a888515e20ea41d58d791ac60fcc6c0438187520eac5604323816621141d483ab0caa1e6c191905d110d0c8e0598845093e0eac1d680c70eda223c0b5886f12b61dac3868e67111902ce1d48ad301660c8c14f8887112a0e0444888850e2e14f4444888d075e0ed46b34381825602ca191c0b3053e2b4c443888502d2223c182c3db11120a7644283ab20aa35a20b4c4a5090504ae2b4875a81670a74059812a82af02c42df412b9c9a40e40ab8ad302d23d643f687f50fe219247a9812b0fb505a67ac87b08257071c060855d0255043e182821c81670a7408780b302ae05a4191809d10490c8e5698829018220e40e18e4d106a10cc2ae8a6f104905a672681570136057c01080130162122c56984c309a215440b483230702305c29f839e8703130c26885510136057c1d583ad1162232443483670702230c0b5842c87030e0406084b1038605240b686850cb204bc3e9416982be008400980b11c82130c268855100423d842df40b3853a043c0af815715a600840098e4d0166130c26883ab0aa605a4613882482d30eac0b48c27114905a604d84a50386122c012801b0042004c2bd8541113a228c44c8149018210cc07186670d0e05a43e2457b8af622642198c308af70eac613442d83ae00842688a1104da39042df43038a7e3dba14cc1ab0735043e14e810f02af39343d48ad30f42130c26583a903ae0cbc3d28e2b0f0a1e2c28f83b500d214445f0410f853a043c6fc81571bba2afc1c584d50036134426582990ad2366c2fb807b043a0c143234299957e130c2688551060620e44648299073f1504454430387560c0c55c8ae311490c0e55f84c309a2154414c853d0a7e209214cc3ab075a34746958d2f1b1e34320e7c1cf06ee0e6a087c29d0042004c059810f085a130c26885850906154c00d84cb0e060a641b6868b073a0e7c181857a8533009400d802109a2132c03d826d02ba087472c81af0372376c18282988e07008426885eb0c2609b4381839e89070eac1d684828b0b130c2688556821f2b4c1d5810f113210b43f58e4d114a157421980c11c8220943af809b1e32301c1ba88a8885b0eac21685850986134480585568e0706bc72c4585821e3714452442d885a15dc26184d10aa61612345c36d204238822c2c3ab021e402c454442d8aee2b4c26184d1075617e42a8810f104a22643f580c10866157478c429d853a15a4572429d95a6221c14e886f110a0eb41d5816b111e0f6c3cd842d10422ae4614429d8f362b4c4438885085a0a745778894853b0a743cd8ad3110e221401080130756178434587e70166070c04e849f06be29fc615868507b61b5c2c28f21111d1a2e1d58adf111e0f6c2498ae11ad50a763cd8ad3110e22142168ae50756104444a829d03861f9c56f888f1d862222208c79b110a))) (q (ReplayFast.packedGroup 6 0xa36009801b00ee40920b4c021075234ec1e68d428167172419a80b30036004c3e9828d02d201ca146c29d0f520ea445e8021004a004c44388b7116206cc1da8bf1178a34ec56f83cd08aa0a320b4c8bd0262072401083a907560eb402f81430cf21c6c44388b1076a3ec46a2862b17e23afc0b58adf02d2263214ec7d3075200840128013116e06cc0328bf117862f1456f8455077e0a360938c5084df2f2c5e241cf877e2f1a059c29d0166073c71f841b1121073e0e780b3053a3724146826f07410a361d480210a3a1f4c45e88550f5204c40e380bf1ada019433f8bc3178a1564146426f839e172481641cf853a006c00981cf1b9201ca0e7c01b002601da0d9c02107520eb46a28d3d07862f220ccc5c310b500860d984d50986134426583a9004239040cc87b507021f343e483b5039e08bc63741cf89a2132c0d984c309aa1f340cc83810f920ed40098021003601dc3e581cf071a0ea45e883af07e5066626180210996147c00d801307521fd2010c26f039e06cc012801b0042004c0cc836b07021e143dc87d70f9210c40608ef70f890dae0cc826f098613442a881b30036004c1d480730f721f5c3e9853f0ded066613781cf0366135426184d10996221c3dc87c90f9a1f5c1b1836b0fa610bc2ae853f16da2f9c3a981991af50dae1d4848e84df09bc0b480d90366135400d84c309a2132c00980730fa21f343e5843f07520eb45dc8d130786341a137c1b30f0a05a40d983a90756221c3e741cf8366135426184d10996401c13781b30fa60a7420a8dc90f0a10ec05987bd06220dac3e189050eca1ec40e787d686d709bc0d987d3053a10546e48785087602cc3de80bf0abe0c441b6836b0fae3c643d8441584de0c1600d84c30996004c1d4851f0fe909be14e81b306223e443c280b3053a09bc71f801306223e4400d807503661ef43da806703660c446ed8b9f035a07fc44887be84df0c447c8801b00260ea428e87ea836706cc2f884c309960ea4137851f17a509be0d985f10d7e0c440958f911c7e0a742fb872c83671afc2f881b30622372414e8315060a09bc20a886884df008426885c90d2a09bc19a887f10aa221c45888bd076a0ea441a825719690cd626184d10a3a163c83d8556860b1afc6e4829d062a221c0d9831107520c1434a886510c6217c1d78861076a3402182c5770d7e372414e8315110e407c18286310bba398c4328861107a04c47e98fb0860b1afc6e4829d110e06cc3b686bf110e06cc6e4829d03921af425881c906fa207440b8305105e04c4733870f0d8a1ba4348833516111af621788870aee1c5c3268791018e1af443d8e670e1e1c1436286e90e922c2474182790b011e4644385770e2e21041aa8be70a8221223b6c87710961af441447598a3a176a2fbd025112117c6009801b00ee1afc1888f91053a0c540d984c309a217c428e8f6b0236163c32090290bb517c6443802109a209b4009801b00ee130c2f88b430aa61d622f8c013003601dc01084d104da221c26185510eb203a404a81d5096a135401280b911122b7c0bc85f70be2080c0de81391e22417c73145f180360ea42f881968eb30eac8118c2710be1d642e490628eb3130c26883ab0aa6309c4528825113210bc4e6472d862a0c643fe47098136095c5fc46c19216242235fc01b002601cc1d482908d2b0084105889103723b3227dc59309f511ae5288a36884f11047628758882b0ea428e8bd2866b0cd4741428d877e03920d9c88f062a06cc432828d10420eb41d5816b10ce006c009807310c610fc5dc428d875a0eac0b5888f062a06cc4338319051a1ff41d48415091e21a220ac88710c2219409883b51cce1c2438f86c108d106ce0d9888f063210541888ab7035a12d41d683ab02d60c442e48ad70562120c105846b0955105618882b109060eb41c683ab02d60cc4400880d0f16105456984c30996004c09586fd0a3e10cc3ed83db07e506ce1d483ad111e0c641d5816b06220364213841303660ac4241820b101a202c71588090866019421f8bde8367109c1d683ab02d61f9c2e4828d111e07241988311156e2b5c09481b30d2a230416887ef08d70dbc3b641b381b20eb41d5816b0036004c1d481b310a6213c21f807300ca0ed45ef41b38b920ac424181fd156e06cc0948ad7075a0eac0b5802109a2271c35f86bb0e3e1b7c2358d9306a61cb2235c62b0c9611ac463843f1171109e146888f06320c4420a802107520eac55b82b1036606e42418791112a109a3c8c2b1156e06cc09485c915ae0eb41d5816b0fce072401084d1115e22cc16887ed06de1cb2168c37d02920b423b6c2b1156e06cc01084d10e5b09ac1a4441595a61cb2146c88f0632072418a8311051a2b4c20a80c110c21cb6403820b0562120a20ac415111e0c540e48319051a1e54095886915a621841d683ab02d6219c2178865076a21941d483ad1afa1b0621f8862882b223c18a81c906320a34569838d06220ac4241820b1c3a1e2c09583ad0562120c10583ab02d620342e48ad710262b4c00984150dfa10cc3ed83db10091056407850f082a2012146c311107a17243608ad705191b0605e802109a20ea41d580bf0182212c55b82b10d810a3641e83110eda0a3426184d10e5a1fec2ab88f28e5b02f456583a9018e201c247c51d032d0a3641e80bd0622) (q (ReplayFast.packedGroup 6 0x4bc3db414588ee15240a384d5017a11ac0e180bf01b20e0c0f4801f03ca004405888191046027460d8bf715920bcc0a2454981b2007c00880b10a9d135623b846b038603640f481e7000a38cc05e801f002202c42a485f109aa12bc580887904ae20b22f8c5270a9e173e41681310f6d153e0e180bd017e078c0f3809b172a1ad2293c00503d2079c71985268a9300140f481e71c66051c293c2e11035135605e80bf070607a40f286590dbe1a141c8447781b207a40f380051c6621b400f801101620b1440f446b9bfe11ac1ab835b103d11ae0f481e7000a38cc6ff841510d90e6e0ff806307360ccc5d0439b817a07940f381ff00c62e721c9c86d028e1f92187d05905c10bee04e8822858b0d6c1704005800a078c0f388cf03f5051616283908103192c6c987630f0d0016040832d0009020604088370c96001405e838303d2079456e850f0f6e0724241851d103220cc18a855f1e06336c62b8c991626334436f85fb05f618ea040cdff103d00166ff881f0fee00146ff84d703c6131426981e5099a20dc40d81450c96326c58b8c6b04460e4c37386df01020724803428b87b6209a0a2c46b103d020605e838303d207940f38c9b1962334c0ff828b05120cdc40c8f750352170418740059bfe02f40f481e7043a0d2c1a4839b0bba05140a884d51126204443588c50fe60c4c0ff8005010211dc25dc495114d020639586d1060222fa002c4d510220e6c4358331017a07fc6ff889303d2078c0f281e70a92326c62d8c8d192e381c293808109761ac43578c390d4e1a6c16d8005194513560f481e70692054426a87dc800b001439744fb806a3e2a26acdff09aa0d9440f44d5817a13ec26a81ff0fed13ee1cd881889ab07940f18c5d03d2079c649834902a20d2c2ee821d066237fc26a44e1838a3b5a26ac81f0fee20c43ee8313092e07144d5830515ce00cc2768df10af10e6e0f481e503ce0d2c1a4863d1fe506b60d6839a89a31f8c04d879686ff3a34467837e899702c4170415783c6007c0f3801102ad130e18f83068963335c1998cb68953192c709448f8f321e5c1ab878688d70d6440d443383920c640594021839619340104415882a1f741ab881a882b0d541b087e286ff078c0f3846a835f019c0348782827b0d646c940bd827a07940f38a2f1b420a6c20a80bd035e078c254871d1d1a21ca0d7c1af096904ce0f184c503ca133428f85d9049102f609e81e5003e138c09e81e503ce0a6c0d784b5027a28bc7b981e51e3e079c14d80bd0c823cc420a81b50c7e122c0f481e706a2225c3f488710f3a217425881470386227c0f481e706a221c41bf889b09ae008c0998e1f0d221224398876911411056262813d145e07940f38da11ee6135c5fe841520ae309c20dc4c509a6154a20bc4ad0292070c34544159d261c747468c26867b134c262855303c6079c74685be827b2054423813d0f1e027c20a833d181d04f620a833d027a20540f181e71ed6273430e88ce882b105409e433d827a0cf420ad05903123c3a19ec33d027a233c30e88471ed610dc3c7433d902a097e0f181e70b7d04f609e881503c6079c170825f03f50b860f181e71e7904f640a813d10860d541b1883f075a215a12fc25f0fbe233c81e8e8c84bf057c82c425d8bd2188a0eec4970c1104f640a813d1ea61fe209ec7bb04ba20ec20b833d082a20fc3bc802303c6079c18b832b03ba3d6409e8433201a1c0a09ec25d10761eec18b825f1eb21f7c1ba8857025e105441f81e505c2213408b849d1876089409e425f9eb21f7c3dd833d03c631fc1708c37022e21320eec1e903c607940f38c7b1a7233140ee8ca484bb0c740f481e508360c1a0eec25f04ba0aa415381ef03da077220bc415107e20541ae835b10ae37e43ef433d882e3d643ef42ff867a0bfa20bc15f082d10ce0f481e305d5105e2d481e903c624b419582ea86071924181413d838204f41af441583d2079c1b4902106910fce46785be843b056c10e43ad83d2079c1b88e328757183c314860c853318f41b4829906990ea61da84168743140c11f8e2887030d341a4836d8a6e2cf21b5c5cf0c8d0cd627784e118e90c163258afd07250a762b385d90b1909be00985ef0be63b0210ec1e903ce17d41a841cf838a070c3cc41b3981a340c2068d1c81671934582402589e2153a010cb751e05006e0e48e2f16f9004e00d80130aee0c1200dc02107520cb414e8c61004233741d68ce5044217541228ced172213ec634401380360cb401083a918c2006c28e88b700360cb401083ad016634f42ea851d11060094009812715be2fc2059c01b0baa0cb4010802500260eb405981cf1106364456681b3048a3f420d9c0210752351c22981b2839f006c28e88b68167006c28e83ad075602cc01284d5057a05ac1528869004222f45f885c302662de20b4c1ff1745006e0b4801b002601dc01083a917a617645e181cf178905a6059833506da09bc0b4801b0996087471e838106d60ea46e38432870300841d48ca90786329a1b6c05f0bb22aea1b5c0690f7a07fc3df40b3864202ca19ac33506d61ed219ac06900ca1e2a146c6e5072102ce059828d04df203c3e980210036130c2658013075201dc28f806904de2f0a146c0b3051a0cd21b5c0670f090cd6715829d80420ea44c9428d81660a34448812b1c7d) (ReplayFast.packedGroup 6 0x28400486cb0d56193c34d81e504120b147dc81f3096e0ab41728c1d05e63252172c023000a06cc3d5878d017a0eb43cb825703ce186466042c5804606cc3d5878d017a0eb43cb8257058908260f181e503ce14ec1408c590c1e0bcc035820885532fac5fd8167022600dc07d82e50c9e300434d8a04835f02f40a580c3018a068c011800503661eac1ba878d06f21e1c1d68797028e095c3cc81c5003e00440588773035e0d4c0f181d903ce0c4416b831f07221e4c37082ff0d6e0a9c15482f517d605b40b38c03050a00dc7048d7485eb008c0d987ab000a1e341bc878701461e720a5c023000a06cc3d583750f1a0de43c383ad0f2e051c05e82570f3207140d7835307060cf40a58311063e0e443c187930dbe04bc35d81a90c72098a0a5c023000a06cc3d583790f0e0eb43cb814706ea1e3419e80bd04ae1e640e2838303d207940f3814b0f260bd46478afb19860bdc0d442f5817a0e0c0f281e7060e06a417c82f519210c1e0f281e715ea0bcc57f414b804600140d987ab06f21e1c1d68797028e0dd43c6833d0f32071405e838303d2079418387a3025212bc0d44023835e052c002837903d2008c0f18011065a16ec7ef432984ae02fc36186e707c9055e0e581c30fc9052e0d980050296072c0e1889306e61fca0a5c1b3106e06bc00284c509a6052c440821d06de0da40ab88c50fe6052441b809b112602f405f800506a60fa43b7805f07e61b9c346832887e700141a981e303ca0e44188879a87d323143f98149106e026c00283530cce1a1c194c4bb02d9052e0d98837035e0ca40a3814b0fe635fc46243e584c618b45114329817a095c05f81e7067a11ac05e838303d207940d481290652130c435433d817a095c00283530d861b6c13186331da10ca609787d4861f001426b881e85170c3c00241b3835e06cc2fc83290f3a3a3414541b38bf23a3419e81b30517233c002801f09a6309c1f3821d1afe0dea0d9c5f9119e038c6d48005017a06cc32a843906e60a2a19ec5f9119e3a342fb43298032078c0f28011065201cc124428b800a0a2c1b480bd0fba1d943f1428b867a207c411828b0fb906be00c80110fee0f9403881af06fd0f963fb8789017a001400f81e700220eb41bc87ff01621c243ec41af835e1e2403287b286ef103c6864351877a2f4a145c64d000a0d4c05e8439013a3ab20abc55102ad097e3db80630fed06ce19e883281c7038c0d98431086e225a0dfc8cf0bed06ce3cf80e308521e720d5c81b043a20c2071c25f0366079c0f1801f002202c407189cd0fba1e34411809d181d038e00f80110162001405e81e90046006426981e70a76184c30e83e5096a3d342f681bf03560d4414580e3112e1e743f487c710e2031c04d86b481c702f407187870f3e1e5c356879881c700141a980bd03ce027c5ff825710ea21b4071887c851702f41c1878d0fba208c41880bf0b9e105a0d9c25f205e00140f1801f09a6079c00880b106f608741f488cf0bee16fc0d9828b1061097e0f181e71d1a097c74983f284bf134c00f83e504be1e344118827103e0ddc749883686ef02f400283530c963ab46c986e70dc21c3439d8e791dde20c41fd83f9043a183440d425f9d1a00141bb88cf04be309c411453980b62f8a049c0930a7209aa071c0c10396027c75583db01c618b477986648ef315742a08be6815f02bc77e47758c96150c1b18ed28edb0dbc3d24713849a1c4c02e444381fa110a3b4c043010a41023adc6410bb5037e060813100ca0ea406f47538a3a36e2398c5051ba9004e0098a6a8b67004c2d94635802618d2397c0131e45039e00980e68e5b004c46b4481802612021e8c01307a11cae0098db48e3b004c78046d980261b6238bc0131c89171600985c48e1f004c52f470780263aea381c0131fc50536009814c8def004c5b846c58026359235fc0131ec51af60098dd08d63004c61945ad802616b234ac0131c611a460098de48d1f004c6f3468b8026368a26cc0131b31009e009802688f7004c26c42ff8dc61b7c36886d705fd112e2d0847b08951a1601b85951d41135e1ba8836899b135c26284d3099a401a32cc1e903ca0c84241463b8eea1df42fd877e8c5307246a5460f83c6079c5f7413d8c9604f20eec36503b90c0e1ae83028c1b192c55246098abe1d6a2fdc365135517de0f188728be3072c6f4454f81822982208c03b082115261908ab68a4f1684480434397022baa086c10d068513560e58f02899704d4347448f810e3a0223bc061164511ae0308b0687a7004c14380bd1c8507862b083d2820b0784082441583823a1a1cdcba718e10c3e1b9881e85c3317c646822500eb01d45d242c583c6079c62f414597f209c45f64005828a3a4c0024145858a051418787dc858b051416282e11be61f92170c1e903ce00147198414858b07a40f380051c66051416284150fc90b160a2878703d2079c0028e330fc602f40f2839d07ba0ca46cb87e10f5e0e6c3ec4145828a07a40f380051c66007c0088dff058a1e3424784ca858b37fc0f481e7000a38cc05e84d70046007c2699059058a206c40f8823082a419c41383e51ed620ac24584a5184e20c4225861707b61c1c6a8888d1ab90b1600290591bfe07a40f38e33058a21b420a82e0828b37fc23b846b01b2007c00884d50162149c2a781451032))))) (q (q (q (ReplayFast.packedGroup 6 0x2be479f8ac487d707a420083eb1819133670b8290899731c40588d04898b13c42ab407b84da01ec2818e9089870194468443989e210e225dcfdb1e1912be2948552895b0ac41bd4475852a0922235c5ef0be61cb221cc5290aa1105e72385db0b92087a209c5f51f95103e82680b8867b005419e40ed836206ec07643f99e122ac21f9c5390779085e02c821687df0de432343e98642008c2ed43e58a720ee21e2c06511bd0eee2e4832120f50eb647888cd062a23a21c9ca7912b20c54525437f8e620eea1bcc5cd0b9611ea1b9c5350c8d0d3e03780b8867b007409c43398c26191a19bc5d30c8d0c8e29b8da4863b06c40dd80f4861f14a42ab430b8c8a1622183c3c51ab6357c1e08d5685ff2b6c5e942fb8aae179423d42f991d60d7447a42f78a522aa42ab41038206309a17ac0a50c7a41ea172c0870702099a170c75b1ee1043e285810e830318f42ed4179830205e40de4013800a0334170801285a30b441b1836113510b862b48e7d1e1a3bb454b42d194f60d9c4ca42938ad235bc01e872b07160014149868b07421632162c50920f50aee029805d15550abe72a8552855b04e40de41ad89e214bc11f81ad1e9e09b2154c5c50d210a9e00282a6851700f40288b3d010e131c1458266854f16b41a742998a563692146c0230eb50a2e0028027043e055415d838084e717f43018cfe84df0ce4692425f80521a4212dc1b1037603ca112c01720dd042608481388447194c68b421d98e632ec13a8d2e843713b475742099b0a33aa100cf3704d64124263858b0a3d07e61c3826f0c8d055e03f815683e7055401341ef8ace40aa0f6cbd71e9107a66048d0507de340a0eec1971a822dfa0eccf0512ae34741f58d0c839f14047e341bf885e0ea47cc406185620da403041b39e563a24702415984ca056476e86fa835f13c463241ad8a060e842d6847b0b96191a0d5c5c920050626028823f1d31055e6de80331f35052e26484c10a3d04762ca82f316c21cfc26f4119805a08bc23a41058b2a13ac7278db081c709d42a340df85e6165a06ec5030a3d030e2768b388163332c7648584813316142778ec91995025e2758e4f199502060e380de80eb12947b540719ff2082c58681f703f2132c358872e80c30c7414c81ad0615015602a8e9d0435008e2de85b508f5007e54c80788033165427285ff0a4a16bc3ab86af01ee001a008c13b149100262758459081217f432b874e8007018400280810186000c1b487c0800701d406e80230006025404f81be800701d400480bd04b602040308023012e0264001801e8013002411081e90032078c0f28011192e319c038870a803f020403a8061001200140f1801f03ca079c00880e301620dbc3e040e397da2fd45f4822305aa09ca04cc08100ea0184004800503c6007c0f281e700221f041b780b117da2fd460c822305ae09ca001c0fb001202f400281e3003e07640f280110b2a0abc36586cd0cea0264058818902be046400181ed08ba31ca04ccbed17ea07bc1008698812f00143bd8781043a0dbc31d408180ea002406e802304420064008806300e20dfa03ac061017a037405f802301c6104c002835303d2079c3bb8837103606ac1b78369095a1f740ab881f0bf6125c0a4864b01020b4404e809701321d1c37386e10dba1cec7458e0503ba196c22b8593195a041408e4061801202f406e8221003e079c008806102be02c4384825f017a002400882210032079403a81ff029501d60f380bd00120374030801f0022057c0588709000a008c198837b044200640f181e510320c740388be480c3002405e80dd044200640f38011035e01840d9825700e906ce14587dc80c3002406e8061035f02f40f181e700c606bc1128e53099906be05e81e503ce323412b84cc80c30024110801903ca0044030814b80e22e7a030c009044200640f1801100c201c45cb4061801202f406e81cb044200141a981e90032079c008822307221b9c0388ba51756095c19b806081bb030c01187ab000a0d4c05e81e3003e079c008878d04ae1e5c10e836f06d21e9c3c380b10f32177c24b832309c1030e00482210032078c0f281e700220b82011c0230012088400280bd0032078c0f281e700220eb41bc87dd01ba1f8a011c009000a0d4c0f1801f03ca00440af8375075a02c40e78023028e0e4c3cb881b09a2030c79a8bf50ab2088c14640238012088405e801903c607940f38011075a008c3c6879701bb095c17040238bf200141ba83ad004619b400f815f002202c400480bd03c607940f380bf01861c2417d80dc80c302f405f866d0706089426680e500c23bec41640dd97da03745fa40c3817a02fc00f815f002202c400481e303ca206c2688f350ede08945fa4023803e057c00880b1001200141a980bd03c607943738023017e030c79a809b067a2fd443682230721030e0028353061e394426640238dce1b6c0028353017a1e343cc80c30f2d00260028353017a06cc01187ab06ea0eb41bc87990f2e1e1c3c681c5028e002436d86e7018739b47684009804606cc3d583ad0f2e1a340618009054e19643c940c3804606cc3d5878d017a0eb43cb825703d2079c656400983b2008c0d987ab000a1e341bc878703ce078c0f483530ee6007c00880b106ea1e640e280bd075a1e5c12b81470296031406181af0552) (q (ReplayFast.packedGroup 6 0x175c15784e109ba036412d81971b3a112c058409785aa0afc16b82d30642043c03c825b191213340cb8d9d08960c2c04b8c870669112e624844b0d71025e04b83cb061513361378edf07960c32145c4250c8218fc2d386f683bf0a2c0ef8a45062e244a113c9c9139e0d644f040b1816213341138c6d1812197c621444b9f56112c39844cd8cba2fb463c803507621bd437886630e7200047be816118ce0b0c61a44cb99ba310422a8ce4880f013c448821984322702087c10f07ea0fee278851f098e4112087c10f080e41ec2e38fab032d0cd619a85390995043e19080791b76096c6448f4f198e101c014810f15363cdc61e8a750b76096c2e983fb05da0abe6d58196821f3dec028810f1c523de429484bd055d089e1138d0a812f31d46858d3519b2165404b44b98dee1092257c6b10541124e27a84ae880f0fd42aa4227993a089c63640b198fa02c21fdc02906710fd600980788023115c00843eb88561de2038c31f00e10e6e2498774810310c4040431d83820c72071c4e901c50c3e7b9872e82b3193418740d181a205621a4ca2f000506b60fe81ac85830054160431d826223b2189c36109710c3e2888d8a83d30fac0f48d1907ea303a186cc6d1a1a0a04604430b9a1e3354636868518850436175810d05dd0866521821885c3102469042b5856a305c7388c0e856b0ad4682840d1a490ad620384011a190ab666e865d18d10aa680c870685170ab448c421992860c4c49c41e59656103456241df86320c4c49d4157800a1afa095c2b7069101561fd8156802704ac0fc8f9100aa004c0f287f7061a1b640ef828d0052398a0f2c51d15ba0a2c56e830b03c904de2c681370b1d077e09581f900aa004c0ea82a9043214740ef89b3136e3ed41d78d3a84333dac2c6858f0c2e1d6a0f2cf670c6a0b843b085b2826f15943ad87170c320012095c12b026d077e70b8f8d1d5104de0fc81df061e14742818e150a32172410c813703ca162c15a8694861f077c0f281f90b1e2cfc1cd41df83f23e4402a801303be0c3428e85191362245418787f70b161a546718315135e0ad4241430f861a14740098055122a07e47c889b103be08644d7831519c50c360fc805500260c320efc0550026077c6d488f31369077e0fc830f034b077c2c685db0ac60692187c055002614741878219135d0c3e28e801300aa24540fc8f911362072428a831503aa137c1db89b91f6a34ec1e685b8861b16340f68add0fed0aa635990651d4637dc73a41f98bb209f2078c31d124501ee17583710579015602a802900f617241c480550ec207e428a85190cb20aa202ac22100f607e410c85151b8a0c34078805503f201ec18690250bb22242186c22100f607e410c858b1b8a17247a78d73172617641868d770e0d086628c85c907120c3a0fcc07b077601ec2c4807b0b920e242948b35119e0fa2065c0f50196133203dc27d00f617647c8407b844209f403d8e3d03f2004c49189e913e60c5c0ff85d9193107e600984bb0442075426f853509a501ee0f282191cfa15a46e289ad1caa367c0fc807a8a6b14542ec83b709ff337c67183bf19b9137e8328dc70bee3a8a25dc3190626247a244c6d90baa188218ec92b06b22482153c123024a009a126c24d154d0a4e01f8c89024d0a364d88915062a26ba145c7170b8e41ea0f6c5630aca0a320d6caf71c4d00ae39883f280270dfc015801309ee409a0a2ca5306b62652009c02b03da0014009854b0a9a05140d68587063a0aa42808290835b2dfc0a2c02b002615342a581ed000a06b40a2827104fa161c15484ff05ee3daa13ec58d0ace07720a2c1ad03da33d413e8cef07962e2a009c293052200ac0a281ed05160a4c0098f3909120c747868df30a022c0c15381cd0b99004e2788e3d0a06004a244c1ed0aa20a4e145827d035a09c4015858709e20a642ab427d83da33bc67a80f904f90a2e5bf802b166a0a4c29a41ad828a03ac0f6802b1e720a2c71e414581e200ac0f681450a5e1344002848909e206b2244c1ed028a00ac1bf8e551e9e3cda0d6c587035a07e40454191800a063c0c8803f0e390f461aa83611311088e2fa82228737077c1e884f50bb50ab64e78315138508066eb82ac83db08040f68b7e8447387c2444201840207b459842018b1a07b60158201063a07b20fcc5c503f1080610080eb06fe12ec01e80951e9e358405c8dd70306080a100c02b04b607b62c384f109be3692015c58f0402088c2c585671a8207b2008c02b0021088e1bf82011bd6162c6e29017044617bc1cd462d9bd613f22fbc0531ac117be1df85f68b9b17342f7898706ba265a100c37f01e22ea42df85191b8a3d3c10045898642196431a8f670b12176c2b180228c2706046ef460f958a2cac1408aea8c1b29945858e0c8bef1a4c68645ef86aa0d8c4c745cf9116293c1ae8a708b9b0d841b3835b14ad16be1348267098e40ea2d6caf904f22caa2d1c3c119f5165e5cb83cd18d9154667a8baf079a33ba149cfab1b8d0a2e149828a84e32be41388aea84fb0efc67841459e7a051413e827718bd14e61e5809918e902c663580b119dd14d659a8a328a17168c17344d19f2a1342270c75f18d6301c1408cfc89bf184c295855686ff14743a981dd023507b68128f0d063a07b46748da906fe0a4226bcadb0521134e0ee858c89a3) (ReplayFast.packedGroup 6 0x1be4315874d0b05096e48789770262234c03281c704b625cc060c0c11b7e0ea4332425b921e234c03281890bb2143c123897b0ae625a43378df512dd0626487825b0ada25a42b58973018e091c4bd855b0311096e487824712f6156c14685710ade25a44b980c70313096c83e897712fa04c41d486490e9206242c0428d8fba008c48786410bb6096e188824712f6156c196832b12ba25bc288828c848f004c2b3856911a625cc4b4890f00ca071c6df86650e0a187c4bb41898a7a25c2080c97b0026234a07ac00101e903263b38608804b407414c8024812f004c50480130c5e27e2042c001048e37d411f8245020202148338b631f1a032428b851b0ba2408c448825b1efe004c04b830b0a52062421c430b8b7e309c1a74085864602b481f85d50002091404a8203048e0bbc7b580850c2a00a46d240858002091c12280e9064602140568095040600746fa81d5061608021a7c925140627d418a84fe864700041228f6b048e17546d9834f000104060ea8001048e079c285832301d209141b6838b020241a47ea436d864600040f3850b003a41247cb836d1b490c8e00081e70a1600740ea8dfb04b64124191826a8a1701bc35f84d9010e2d8a281c245026d101e01981f083d307a411984a515d90ab610c8b14831f014c7934157855a101a092c1cd031e048c092815681972dfc75281d5019504e62e0846c80b7016c09c448f8e523f3a139c63f091e39fa0c3c60104e634da0bacd2f0bfe34c20abc18702ae05d227ac63f0c4113a62748a0b0b6d04160828b2c89bf031c0df44dd99ee33e46778ab319e50bfe17f8250831315d40c444db89b62efa151cadb05460e8482d4193870a2b0c0c9821687fb0ff46864399984e0e6226dcba5175e2f0400c8baa84e309c458a44d384163c7a25cc3631dad113e22c844f1a5908c65d880db1811087e6918c710462338a0d6c1ad043d12be69484531a61023604684b887d319641f44279869212ba038c34900e1006613c801889a3192c6e044cd89a2183a14bc533052d132e0018013106506fe2ae81be87f32abc30943e98b920fa215cc64307f107ce15c81f2898f0d544c540ab815606e47a14219843230b212ec4a504b90a5e14b8a28896312c467a4423979a2f0c2298bc8877b108c210856f07790abe1578d20896f349c3008d208943091c000400f801e3332243c435085210dc48144858a0a3eaa23ecd05181e347c68c84871a4d112e196800081af112c60440d59b9e035406b83b887a70f4c14d44519a0e343c2288d08880b05d40054233846639dc6904233880a30241fe8c0e837731c46918233176d05f61e986fa8217149c0dd802b08fa042a0bac17d02ea06f21f9c435086e237a182c35906090f463478622856f0adc24e849b13ad0ade4b3849912bd088e5448a6d06b2296a0a9c1530909002e00584a0837706d40dd802a84330f4484189908337056c0cd82b70445077e3478620834b301c67a80db175d05ae209809302d504de0ef813703be069410c415d877a0fcc00a815c888f28f412b8a688433163c0efc51d0026000c10c85871bea111c28a85d103be13c425b42198b1636a482d829083bf0e2458c81df075e0862262c90f062a25aa25fc36313ed0fbe1f7895f0136236a25dccff19fa17f467c44b78d2214a426244ad8a16102a225cc15079e2e1a223ccdd175a0f3467142f985f20d8c47a835511dd0e662e78f1686bb0e644a3835d127901ee03d82ee888b1674222440b85ce3f241774407937a26ea1f8c3f11a390fd66388bb7045e338a1f7c0a3013e23421d0c57301ae0a8a1ccc36306aa2502140cbbf172e0a045c34377820240321b9c5b1096e16aa1a5c6e50e7a0b421a3c1c91e0502ee02380ba866b016474c42d78c662c9a168c53f0afd0ab66408ef485271bdc20f41f386960d3413281f281d703ac1de417f85a22864503836512e903ae7018730800303ac0008d6100a62c8458e83bf163103ae03c80011ac205fc07587691bad05fe000807901d635846eb804f002600f437e817f029637ac2ec85d5021905fe00080b11ac105de0bf8177037901de00980770aa90a360e480b2849b09341f3426f84de30241bb8d0884df09bc204840b182d09be697840d182509362988372812f414404b421588f2111a104cae91f5615bc70041898d220ce4002416387121724294410d91220432000c0791e9e00040f482b520ce1cd2087c38907dd025e1cc864680ef00a455440559526191a000c0971bea025c0008055008201dc37e8406820b2b64587805d88be041202ac0550ba20fd415485d500023d3c03c8097021e096c02e83a1051a16fc270830d04de09ac16b83bf0ae635046058d17050231ba02ec07920463d3c1fa8189042a2244014800b007e311c0e6830a80ab01e48118001012e043c0cb8055099a0a3202ac549154e093478d805c8003025c0878001008201dc02980411bda3182000ccdd180a00d467584e700f203646448209055a31a40fa80550d463384330800102be0a4c62084cb08be058c6768a8f19cd0a3619a828c8553131c25f851e842b3d3c37e82a8831322442a48189042a39fc59b851e866b12ec4f9831712450c2e17784ad05d50b5e3238a9b068d0b4e02984da855f311422e8d26812f176404b84db0163014c0cb4097812e01e46448321021e))) (q (ReplayFast.packedGroup 6 0x7541508295128a03ca0bccc7101323412047c55502f214bc135808f1fea3b620bcc52f1f2a09ac0ea831682eb19241914173844200020a9cf2705dd03c600f825081bb13cc06e40bb8472000205ad06f158e0134027817881071004590405995b60e846ca82a28033147428b83d10049005605b8173030a0b3416c82dd05c6000c1a780150a4608ec123805900323a4c01240199daa006202cc12302f605cc1a780430e1e016435e83d28033383c5d482e50702020c00c80898976061c0ba4019811233bc67f8cf90032116450c408981e2019417c88e481072eec26d8bc108b22ec200cccb119de33fc67c8459088d005602180b505b20b741ce834f05c60b7416c82cd030a05cc0bd817d061e0224041838105ca00541288e5701763b542608acf02a606fc26e82270032136c11a822c802b05f400a82e305b2105a1aec40907e10c3e0b9817b069e010c79240f186ba03c20bec00302f60d3c0b9870f02460b3416c82dd05c6010c02c86bd0eb605f202cc059206619ec187401999b234cc65e80191a690d3e0d884b50693061481f4343844200041a143458072047c33b83b0804b13c4012432b819a03d2192c0d51e810a5e20f829708410c8e2af853f034d0c5e19e89548617164c5a74309800a12220efc1df05e908de03481c90c9a144411b80e485f714ac17d40dd8476037217bc50906110b2601f906085433a4c2aa4299847e0002139c5c90bb509b6042807884b70904000423d847a0002127c07f0b361d1477341df800a145c28d81de848f090c28141f380f204da0dfc451089e12ba054c24b000100ce01980a9080d064e0a48e5a810f13dc1a48e57008a06fc0c98a970a5e021c2f5837103e620e405a41f3841a083c0f9847a837f011427b81bf1ade155400980b4837f15a480e4193808a13dc2388ad5206205f20c4c18506ed05a62aa858709e20bda064c0c9121d046e0fe8a9a8203398c2f285e70e5a0eea072c319051d0326064903901c903260b488d3002625ec4be864901ca046c4b48977026203244b980c71b92257428881be819325d40b488d3002625ec07280c912ee04047008f6b09160f641c285a90202175c1b5839d0bba11fc1a98e0b12f21dac21f8aa282d30394422811b12d202fc0e38977026201940c940e5823625a44bb813112de0394469816900ca35b433f8559031106ae0988d6c82d3032407288d30392046c4b48311098a0c644ae85bb12fa01940b486e70cda06260c4844082d3192c0808e630fba0e5c09e835312da10b409cc46b0be6084c1f440e5802625ec32681c912ee03944ae831905320a3a072c0c9002625ec4bb85bb12fa25d42d4811b12d2040419680e5098a17245ee80eb12e610bc098864d018e06fc2af81c903c20ea409d83cf0dbe1c543a4839708ce180c6d640eb9cc60e247008f6b083a11fc56d80eb085a0d1424140e592ee004c4bd864d023625a42af81c9051e1b8c33e8e9500be091c62980b281930394469801312f625dc08081ab019204e40c085db1cc625ac0b4872112e610742848c5482d325ac262831712de37244ae41398ba203944698085019206ac4ba811b027225740b48aad0892108c18c896f073a0b2455e416992ba25a44b58e15062e05a209cc085002625ec4bb8dc912de072409c84c5068e399474a413992de145c28d897512ee04043ee83891cc61a44235848112fa25b41bd8979088a0d6421f8bce819306ac07288d3002625ec4ba811b12d225dc08087dd00d225746e4896f039204e426283890b92398c5ee85db0a1e3e1428d851709021a444bc844512fa10fc235896d06f60d646ac83c7019104e607288d300d225746e4896f039206ac08d8969002625ec2af897702620d1c371871f048e02cc28783c90272176a123c01304b506ae0d58069065a25720d5c0e511a6004c4bd824f048e06aa127c1c9065625ba0d5c31101ca234c009897b12ee25d408d896902023a540f0867d12e61b8c20e8f03076617644b785b9035625aa072c977023625a409881c7017e0394188824f12f601946b6843b1d95093e07285d902021632072c11b12d202fc0e38977026201940c98189023625a403280bf038e040407286690df2093c1eb850f0302398c4b584c5062e25bc7a9895c849f25d41d78970832735b44b8867f086e39ea08dc2a104e6064c4b7838b02021f7408d8311098a082c2e48b0d0906191c05582b10a6e09b4396800d0bb60b3c127411b92ee0a8413988d3032625bc09881011ada19f437184d5023625ea150c27311a6064c4b781c912ee04c44ae83191ada19e433f867d0e361564371854f051e25cc3158e6b1e8109ce0c9896f039225dc009897b04e6257418c834705331b8c33e828d8262313a139c19312de07244bb813102022a6c10581fd12d613142e183010da61c8c3408fb1028625cc02f8ea4832739344bd81d7071a0404197895d0326234c031832b073a10ec4b8851112ea0ebc1eb86f90e9a19cc29e8e8f12f9064e1c58f91066e37240ea8f91019a37fc19282a1000209cc0c94189886e25c2080c189020225cc2b3825b92f6091e21a8970820310c421781008313062412d8085048e3a944b9424784b6243c4bb81310312143c123897b0ab61f74146806912ba146c6e4896f0c9a072405984c5037e031c4b48b0d0d610a360988e5f0d9e) (q (ReplayFast.packedGroup 6 0xc641468a14803b02f414b801d019a01c42da85bd03aa06c414482790d62008c29b8228803b0a5c02c80bd003a03345b186c7010a01bc041823d047201dc4fe82bb18c101de0ea827700ee1362041c6c7010a3fdc54d406f803a0c44363806f010a03345b1875b1289007604181cd019a00745cc8dfa803b00740e680cd041608347ad8dfb047a08e40bb818302120baa03bc26905d5007604181cd003a0334009807101a207f410680af015a053c7728191037a08f411c812905ce102c152859f00ee138450b89f7124e193418a839505f903460668b9920662aac6788ee5010a168c6774083819a05440a6820d06de0344041414d86de033414d8265153618fc0a881cd069a09a426c80ca803b03341c68353003a0b040bf814d01a202bc03680ca829b0e34066829b011e2e647088398803b0d4c066820b041a0b940e680af003a02b40a782011dc902be041814d0195020e0e682a7015e020c134802685cb0d4c1c6817f059617ac238808f0c410b2e1c689ff06c2131a160c0cd15360a6c04784f4852f27b414b8a3100b224d40e4801314763a0c372873d0dc61c7c2a083eb086a36b451a86370ab6033c21283b31eca28e214bc05906c628f41b08981052e01641a98355144a0cb417a85eb011e3d1a14bc0850a1e016449a81c9002628ec7528a350aba0b04518842b016624d402c80bd052d0b060098a3b010a3a9451a855d00b224d40e48a3d085e27b429f82bd86c62f9a14bc3151442145c28d85c904bd01664d18a2b140e004c53c805914f614fc1928a730aba10bc5b6874d0e3e29dc0098a79085e0af475a8511052d01660098a79005229b42a082c11c023d0403a869700b10b0601480cd14e629dc1da86fb01aa023c68b42bd876a004c53c89130afe1d3437c871f07aa3ad40348297948a273c038c0cd04162c3418f807115360a6c13c808509e611d214ac0011779001e003900e8513001c18b4025800e009205ac0070169006600380188313001c0c44169800e05a2092c007024909de00383768217001c0854271800e101202ac00700a90576003815c84d7001c19a424d800e0932134c00720d105de003817684bf001c12f4077800e01da133c0070925098600383388403001c100402b800e00aa127c00707c908b6003840e842f001c10b422b800e1cc2114c00706d5089e0038528841f001c5544203800e375a0f8c0070d21079e0038646837b001c0de402383ce09ac107802283cb2a7c5508a790bf6269a0e2c1c71d9d06de2e481d517ba033c07583bd0e023dac31f856b0ade39a410a8023044e1bda0d8c6b11cfd062e0038da482e3095419d4161800e0cda091c1c51285041621d842f11ed03b6204865c81170884000861b01da022c11a8229194103b630d8b9f177a08ac045c25b0459020e176825b05d101fe7a08093052d01f64b2809b1375012603c8b7e808b071c7178d6c806b078c02286bf024640da019c8fb16f900c61d2807f07bd001e58c800707962c82003c0ed162a001c57b81fd070e1914018808b1652020c0248af7070e0e2457c8ac5161e0d3c199820315b2096c5d48b11156a0bcc09d893680630e1c1c58033012a0d3c7c48049040616b457b83870712096c57c8031161d00ce00381e51631001e00380ed16322bdc1c381b1036e0e241c58b1515f23ef458f8ed91f2e09a41338b2b158a1484267801d09ce0a0c15e8b0f006a0bcc588810505060e1c1c282d906862bac01984e906ca27ea01ac283070e0e241c289f113e60d5c1ac824e800f03b4003803500fa2ca458a8ad904b62c445d48ab5027624c41c78161124a2bdc1448b15070e09dc35a893e82c30e1c1c5891d06aa24ba03ec03504aa03b40d881b7040609c40b0403584aa03b458c8385069e00d41a1827115d62b14208807d0d461984773815f052900d607682cd069e2bdc1c38389162a2b14587825b04ee00c61998b1105e627c2003c25501da14ec018834f0c1a00d417182cd162a2cb40038b0e806b00c41a78113068614ec07682550c1a2c645758035158900c629d825501da06c40db8031040607ec0b0c095020b062c064816115b100c612d80ed15b22c545888105161e3e8402482cf164a00c45964105962a2bdc1c3838906660bcc51f40ed81da2ca458c8ad9007204140418ac50092080c7cb8b0f05be096c57c8b2d17522c44275845f1f263e9455a408381062c62082c0ed15b22ca40b88095020a2c641c383851f420b2c5928b6b165a03f42758db10de21ce41a28fa70a89041656c8b19020a2bac2668fe50baa2cb2082c105163105c658c80490406041616f810481db0d3c59480ed16322c841e683bf156a063c58e403589de00d40f886a30de60e8c206869f0e86198434d86af02e2098427d4127807e049a076c08501d90ab622f811c824f003c09341f3802607ca130c1c3081a36dc130857909f6151c24e864906be3d5c7b442a38026246a150c215003a19c214ac387055906be5bf81af052105860b08b1484b7096c2ec8b7e800f17fc27285250a8e1d0435780f70b2a001a123c0451ce503960e480e4832712440c942278b9639820aac34f058104ae0aa812a811f004c047419b8c4a066a0f6c5e920e5061e28e832d03d905f61f780c91fce2362046c3e7011a0f8a047c55503aa023c195808f1072023c065806f019a) (ReplayFast.packedGroup 6 0x16ba08ec0390cea047c1b08dff1489043e07d86ab0d5219d4353811f06b60aaa078c0f1048a010468284551a3e16640cb80531f5601cc2828fc31c022ba2078c11308b6090467182451a4608e464f8cd701e2348417982df19ea05940878e93201203244c2842d0285043e16f8cf50472327c1208ce319ae0bcc241839d148a12fc52640f18226349c157811c81ab312471681be813f08bc5d7400585aa0012028c09d013e0322005c611001614740b8400b80a2002c64581f705fe02c605880728017014474980f10c22049c128800b035a03545e940f180a2187430b80f109e213dc087813481e3058c078410f815208440a940f186fe014430e80050c22043c0788fa320d503c61bc8bdd0d8a11ec10980f080a318440ba8051028b00045bf40518c2e18440ba861d07da00a402881ab03ee051400985530a5a3a4c04781d51c02056c1fc80f3036a3b8c749830703d208620a2c61102ea004c0a241ab89ee014601481dd0c2205d430b827300a105d600981718356062a0adc0b9067a08b20a2c5c904ce09ca074c4d901d209a20a1c2cb028904d62788a5482432b6c124406b8cd603dc0358f32823717641ce40c1929e06644a6406182623ffa015c5f90aee1554492853f003600ac46580b71b4d00ae492853f00360d9c03089250a7e006c091894306ce046c76b863320f2143c573894f0c961d8c370873b1ede24fc0ad83ab0b5217740ea832d00561d6c20e80d11291018600989510036249403080c11286048c106811b893a252a060c5f9002615544a88925053e24cc060893f06d233f2060c17509163d32030c9170bf2004c2aa86330bc2177c49f894f02b603040e9829f00c20da410b8933127207fc65540c1922e004c4a8801b1286048c2889078810704c40e380650105006e00d80c101cb14742ec81f28183004c46a8911038e01944ce8131010636e44cc40838862030200dc99f0036080c4c8864d12220394371867d06320724146899c803724444cf820313220724326895f02e2006c1888327068e260c37186e5025e19f438f873d133a02cc7598eb502860ecc1e389990b06033c041401b933a0784152899f0406264448887e90036143c05989830b92120c2ed81fd041625fc2dd81b7133226944e381210c3d02ce09881c9062a170c1a386e30cfa1c7c4018142803707841528911133e080c4c881c9026a260c18a834700361b8c05986d10ab6157c180811b12fd04d6488813103aa080c4c8864d0fd21a9424181b9026a082c1098adb12fe137c4cc842520ba12d42b5821507d2146c2ea828a83c3267c10189910c9a24443f4822503e20c544c180710b9225fc4ce813103c2143c28b851b04be06dc26f899883c324444cf8203132207c418a8983133a266c038897f044a07243f483bb036e26644d281e100be0bfa0f8c99f044a2444101899103920d1c37186e50cfa1cf40f88983133a04c40a1805f0036314c05986090ab61fc44bf401b9222267c101899103920d1c371867d0262050c02f801b02261c7c1e38c5508d2266c2ea843d110507c64888203132207c41a342259222080c4c88311064e0d1c4c181f18dc61b4478e899c82e3257c4cf88d51222019421d8203132207243268a5913060c9c0f889a102e225fc2af8441084e15640fe86e509063a0c158821882e30c9c4c8820b09060a941588989043204f46c686df13321b5c0b883a083e3172419389910fd22b5c1dd82190a1e145c28d8d8d0cde07c44cc857312fd083629f84b88407075c197895f1222080c46a8f910002144403485d91779080e0eb832f12be14440338df50bb20a52100cd0d0dfe340a0eec08f1cfd013e6918235176d0136026804f04e106c62ec813683571904113904483530c3c563419188be061e2ea8d26804f000c01e800d1f8a1bac1018225004d05662cb8c7082a33a4c064414d89d630fa094c6ef01c50146125825300a206b2084c477035102f605e8d2507fa34ba05ec0bd1a0a100c68440bd87fe0b82057cfcd09e20bec0c5406f80de159c2c381dc80df15342968013000617141304059847231c2011c01d11ce24d405e8059062201bc0578a2b062a0c6451089bf0b92042451d864d0252143c28b851b029a28f456b81f10ab6160c3aa80230dd2364a0a6c1290a1e042451d801d11ce02bc515806f13da0d2c2544129815e28ac0848a3b0c9a016449a8315144201bc00e88e7038e0eec51e89ed06c612a429f81290dc22f9c2d482d68253016449a80af14560c5451085c90622176a084c9ed015e28ac49a8059062a288418c89bf0a3a0eec51e864b017a061c73185dd062217243ac85a9003a239c1b184a90dc21cec3038543146102be422805880df007403788e68107156c2124059946224d400e88e700ca10dc51c81ab0cfe156402c406f886e28c202cc39f13d9008e5158a251a2a0d647498a3c803b016400e806f1232072400989df0c9a008c0ea80830dc21b9439d873d015e27841b18109086a274a084c53f16da18cc742860a81a3157453140af8026277c3268e9313a62584437807513b9020e2688e4913c23a4c4b0406f8026016400e806f126a28ec0e4831900023c0c75286e5146a1cf40ac4077839204c414686790cfa1c6c371846d0c560a3a037c1d50655008e02c801d136e004c50b864d124e0394371867d0392)))) (q (q (ReplayFast.packedGroup 6 0x9c4a9892506c600d44a8853f1296192425a8d7f0916253c4a6843f15ce06540d94027929616ec749801b0072122c248894f03da14ec7b5803512a2249481c894300360d8406889491c921b9439e86e10d6e1934465843b004e3ddc12a8e35126500e64929039128600d44a88e930036392437383610072232c21d809b1bb100e6014894d124a40e44a1803512a23a4c00d8e490dce1b74371871f129601d44a780c1032624e42ee8e62806b0014009803500f206c413e40358026232c21887531291009e1b0809b0509006600c84f1097a2f4c1d38fc702ee3d241a840198a5a155c037855280230414540843111f9003e01d8258800b0014008800f006a00e400bce2309923f1c7c2805704e100160028011188a005c0238ce30892034a007c00f0032311400b800508b6009c691823b0486327c671804f00d5003e0078019188a348422e8017044200145c281790a3a02f414884f100b1006601c81870032341469084590bb2013200cc005002e14740998bb71a0a00bc0088d2109e60b8c6938e230b22002469282dd0031005e002801100720a442808f85076e005c70f84c10b4207bc0c5401f8072176400f804d8022001402d8290808f176401c4035800a0a42007c00f1a4d007e00280271a460a4427985d9026e3192008cd1f000a2edc0078d270b26007c638802d09da00d462280fd08ae004434d86a30d421c4433a87390886047c2a2846f02be125c2fc84ab1a41004601a8c45003e31c40078d27000a086c00881ba806b00d401ccd23000a2e0c5db4035800a2edc00f8c71005a003c6938d1f006a335c07f8039193e378c10282f30bb2338a01acd1f001e007c01a8039800a135a01acd271a0a114c6388005176e378c1618ce302f204dc124811913be14f40d78d24803f003c6938d1f000a007c6228d0508a6009c6918039006a303c1d186ed01ee0b6467180471bda0b3411d8cd701be327a01ac2d905ba005401a8cf51e1a409400e83ed037a0a1c0e682cd0702012e0a189fe8073007c62280051a3e003c6938d0508a6009c69182d919c6349416e8039002a395c0438f0d011e0b3411d83810096335c2588c9f05e6290201cc00f1a4e007c62280051a3e341422980271a460b7467a8bb7005e164c01c804d0bf217440b4404d9a3e349c2c98005176e3414017845319ea00e423e82910a5a14047e38091074e12cc0de40399a4e34142758d21046612dc32b814c803f003c008800f1a4e347c22b8005004e348a007c0050baa2e12002c005188a003c0b984a10002348c1208c71006e007c682800f000a311422f85d71a4d003e6718005188a341400780ef1a46013466b80391a4e0ab405d8c9e80730014622804d001e03bc69180011a0a00e411080f1003d01360028c45001e03bc02682cf1a4d01366828005188a003c691803908be05cc00f4005807e0004026808500e6349c036808b000a3414054871d00f6116469082d5030a408c092407b80f631c40268001010a341401d8d230442007a054c07b18e20134000808500e6349c682803b1a4608841648d1f08a6007a045c07b009a0214077407b8002013404280731a4e02ec1208c9f19c634140cb82cd19ae0bcc2bd86c91a3d01ce16d82e301dd013601f80730002014c0458c71009a34841108d0500f602640cb8459030d022e122819680f706a4119405b80f605e402d8adb01de03e427881370492319203dc21f01f20fd202dc1d9054202f202ccc650bb20482027c0590522012c0274059801e0162027c4f30a021754027801100b30b34622404f889a1cdc08883b7058e0f840cd404b8522073c44840279a0a2edc287802f04b6338c027801f9a0a143c02d8c4516fe0f3c0cb807b1a4e012c67180ef03c607ac020800100b2327c035802719ea014c000801f07da022c162817e81171c740e68efd015a03a203dc50f00b631145bf844b19c603bc0f582cf000201640358c9e80b7143c5bf8197031e143c02d8d2705b60b8c0548adb032d016e000806d002600fc2878d0500f6338c56e8197011631c402c82dd059a327c66b82f705e615ec68f810701ce418402d8155029e0492045c50f03d62b6c054407b84b60b541618c7119ea335c0ed85950d421ce406187710bf201ea025cbb7047a341422f80390a1e2edc2758c9f011613e407d804b05a631c2025c1db0d421ce47be804a81f7341422f803909d633d41698c7103b61a8434e87390ca20dcc28985f90bfe15dc03dc5551a49012e15f8cd6804f341415682c719ad00466828d1f001e2edc69384eb0bb20044671400f8942000411082451a0a31c467185d51a4e161434d80f91a22043c68f86a30de636c4335808502260a64000800f193e03ec28e804b0b4a0bc403d82ef0aaa009c15a410f8b0a1a8439c84ef061503be5bf810f1f5603ba087c0ef0a1a02a207dc06b193e08fc56d80ee81a7335c18880fb04422edc09d80d304a631c468284ef03223e1a069c06b193e08ec5bf406b99ae03ec11082f301a62edc09d806b0daa0c6a069ccd703fa0c4411080d3049631c41798d050b0a1a6c335804b01f23442069ccd7048a348c069810f05be349a069ccd701a6349c087c2ad1a09034e287831103fa094412580f119ea13e466b82f301f6088468280390782344417b89f7021e081c143811d0d960aac19884b101a6) (q (ReplayFast.packedGroup 6 0x9ec71b8b09022a00c409680c50211008601e8021134e241c031831903963a4c75e8aa0807b00844d3801b120e018c18c81a31d262a8421b875c8043006c483809d0632241c0e5803d0ab21b940108390807b241c03180e1007310dc00d40278016188a010c361142d004e196801303f20fec02440138002004c0d7401f8bce179439681808037009c8178a6d003e23e40328047150e193421d802100362a2c5064021803e23e40328047150e10ec8178a6d0c9a008444d8e93151200e452c8a470b92018452d8223027a17846c686e70dbe29f433686d7038a11040cf8023067e15cc12a80aa80733a4c544801f11f240bc5368047150e0c4401c401fa05e29b400f8a0d199e0d8c7498a88803f00f40cf902f14da009c0e48047150e3a0c36f86d70dce1a3402b842f14fa007414381d50042226c506801f1d2601d47b5802900362a142458e011d3e05b40498a5b012a30f43818d88803f40bc53680270392011c5438e830dca1cf402b801d0abe007c2aa907f0796343201ec89b0042015c0238a87085e29f400e855f205e29b401381c91d061b7c35d826304aa283412b8a5b019e07540798ea5007a27f426c80b906de04aa02bc047150e00742af8027205e29b450680571d26006c6678a910a1e2a0c05983bb148d015e506902f14da009c0e48047150e00742af8a89003e0af2023c01311f2009c010851d1b72011a010c9d3004201a4013402193a60004013902f14da008447c80131d4a00745438a7d0abe14442178432804340bc5368319175a0084543829d008f29f40418a8280430c642f880470042008c0fe8f1f14f90146028806900ce2332028c8dd00ca2462019c0f9024100960128884801b09b411f8245094237d402d8051010a143c006805900ae00ca02cc0f9047e3c7c0428245094237d402d805100be143c03f805880af138c613805680b70214568403380be00cc02cc2b50b7e0162019c033000901660158a0313d619bc470405780220012028c085000600d62789015015d00961ae82008033015c0158019004a17e402883dd1dd2000401a8bae80af006402b8311073a3f8202bc057003237fa02bc91b138a04bc01580250bf2274477480251236014432580351d7d0066817802b06a600942fc805111be246c0e389df13a212a4373868d00ae25941b7801880af127404d816e804b014446f891b038e277c4f38e9312ca045c81789d100ae0d4c1b889cb00fa051c0b386870dc200941c8405793ce16ec81789d11d26259448d89df00a2237c12e89e5092205244f1813108320c4c4dd405180a240bc4e84019939617844f389d50032055c76b4051871a014402b8fe103aa03d40da81b9019a033c127889104d6065a02bc1d5096a0a8c4f189df0392015c4b28e931afe27544f389e5073626ea012c31101b20dd41b885bb1fc200ac03e8273000200d41548025170e2da431640578262072408b87510282279c33c84a50e361c9c02b89e480a3278c18882a30262014439280591d660c844e24059876617640cb4051854607243748683051e192c4f38e9313be3fc44b2404580b21d8a019c103002100ae507803302be285c01588e3016e01141d78437184500ae50d89290066285c0358a09005626ec18c80770ea20ecc1da8a1f142600a420e402b941e285c1d7806b141200cc24d892914360cb401589f9012e170c3a8831d143e10fc7ce8d3e8057283c50b83af099601c40158a1f00520402015c06b1412283c0198a17093624a408b8a1b0ec600ac37186df028e1c6436b8a0108c6016c028406b941e00cc50b849b1252045c50d81c1026237fc81c8369143e28041af86890cfa04fc03588e31b9201a44dd406b943624a40988033142e045c0e09039143e283c24d8dff06d228041af86890cfa019409f4033819200cc7ac8a08806703245078e93143e00cc24c8a168067285c06480331d26287c265831112520c644dd831513f2018450083590c9607241cb86e70dba283c50d8461075e28742538d0880c30dbc2168139203500ce49481c90192283c50d813102a2287c3258061051e1b8c37386e10e321b7439d8a17093200cc089806b14020dbc0c68a1d0bbe10fc30283f708e501ae2f0830480c316a449481c90192286c098864b051e1b8c373871f0dba018450b848b094e00cc50e811308ae178c0cc8a0113f20c843b640619e1e032202dc2a5056237bc5004051887a10fc0b58a1c808b014404d8a0e803f123c50c853d1419006600c848b1e1d006600c82b712c2127c4f0401989163dac24580190936125402283f3003d01164ee88dd013a24642f489db0102276474b8567045605840224019891625842468963121a25842dd81ed04ba0ebc00085ed1ed60064261817d171101667e08e8a80af064c3188060809f06140bd84b4805f00bc01d8b96809b02140934047863208da012cb9b004a174413040459f5604da01cc43b00ca1d740d18044806b0f1448d402b8ec60d947708414804f00d44a8802b122e14440138953124a14fc4a5803900360d9c24e80471286048c83c86330419011e0138953129600e400d849d124a00ac01a895103ae011c3a5873b06063d7c49f4047806a254448b8511004e254c29f864905a215f421d855f11960cac499403980723d644a1402b9ea6009c4a9803512a2250c015803983a2) (ReplayFast.packedGroup 5 0x345df8021803a3432006c00b001a00041108c4b1a6600c463b80371f76008415a8035017901360068d328097002c00640219a1a312c6d88d370baa34cc1e58004803f010c024401d879a0012008c02b087600f2005c0e504f9000e001832d0021000e00885bb03be000c00586228023051474985bb0ba2176405381e70bd617a400f8627002212f427984ad05ce0bbc159804d096605741484011803a029c2e881e70bd20aa40a58c65000a016402b8010803f029c2e881e70bd217ac00e814b02363a4c2dd8001041e0354028804b175d004e20480208017004c005401d803a0c22008c01f002101160298044804f0074013402388f22bca00fc023090d000e001801e80a3008c028405980060232008c02300210056011801480af000c149405580460eb2024c0231fb9011e0118f44808b008c79340418046233201fc02311f900f601188e08077008c47f40038046000a00cc2750032038a011c023019500d601180b48063008c03c8245008202c2014c0f915b6092a010c03b0bfa11640104027883600d2011c00100da02140ea84b5032e14241dc8209090a419c4fe8054804304a43a7401d802604dc1bf80008033370c0fa4007803a00640038959004240bc53c401d8046299c7a98a7912b200744d38007120e00ac03280271542192c01c8a8a804f0cb42dd85eb06e2009c0524023803a269c0158f5314f20d841be8959000e241c04d81c3028e2a74098806501022a54314839309a6008c05f8109065100764ac80071eb229e40108019120e01947498aa1003a2a74014802b0952020c3738a950cda134c22080228053001c7ac8a79120e3a4c550864b14b2292a00ec0070072241a003c01d000e00a4196802b0aaa123c6754029800e2a848178a790c9625640e4801d00320a3c371867d051a2a7200ec311003a37d453c401d8622001c00e828712b20e3418c8393003200a431f8e69203a00c44d3901b005640d4533848f04ae32fa018ce69203a156c550864b071a006c00e828702be00f453382b1005600c420980a3091e405c60b403d9542006c24f801d0056123c0d340298b922f744ac81c9000e2a8400d801d153a03ac0988a95018e10a41d486df09a2285a003c03d1e9629e474989a712b2072400d801d070601d454f8149000e2a542b080c707b606740988a9c800f01d47b581d50052001a01ec1d500523a4c00d84291ed601d454a8007883a3804003906713fa091c6e9824d099e0ae478485d30b762b6c0864007819e07540c48007007e141a018ca9f134e052453c802b06c200744ac81c9070622d455081e509a2011424b80a10dce1b7c573868d0d76))) (q (ReplayFast.packedGroup 4 0x245cb800f001a0ffc02e865d01322eac13f84fd04421b0404f83410e2500260e78009112200e402a400b879a310c09d8cdc800f002c003400980160372001c027000600240ac400380160b7400a8027000a0034001843b0462069401583cd05062e1a001c00b004e005415a800d000a0b740018011007e14fc01d400f801613c40198c64801300240078bc1003a343a007c5d516fd00260068009001e34242fe8bb1005a07ac2728005017a006465980130086011a009c30d046200f2007c349056a00245d88349181207ac186800501b600f2004c00906920024006800f08a6004c00b801d1772008c5da401783420012009cc11170e0f0c06b80171815003e00682b503d6026432e828109c208bc16a8d8480130024137801b08b200745dd400983d600bc00684e50b52010c0048459037e003c0fa869f0e86004c044859b0092346a009c04303064182007c1eb001e0032004c00b03d600bc00680070026002400f800f84fe08742328cf88013003c00485fd08121bc42c887331c5a40fc237815f0945004e0f5802f001a0084004801301da164c65c827f08ca33da010c00d1a522eec00f80250a7e0464673401f803e1972006c00b00422efc0268021177e00340228d1707823432012c04f0086005416a8f5503f5007e00f8024801b) (q (ReplayFast.packedGroup 1 0x4001cb7f0bb2000c2ea8291000a1ae462484b3021500160048005000e10ec02040098006001400585d5000600145d68bc1171a0a445d8845f1bea) (ReplayFast.packedGroup 0 0x6000419680010062012c01481968003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21624 : (runProg 6 (evenMask 217) (s21624,get4 s21624 0) p21624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h86 h88 h90 h98 h100 h102 h104 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u112 (R u108 Z2274 108) 112) 124)
  have u106 := (R u124 (R u112 (R u108 Z2280 108) 112) 124)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u112 Z3296 112) 124) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s21624 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4208,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z924,(R Z5360 u86 86),Z924,Z924⟩,⟨Z1937,Z6944,Z1937,Z1937⟩,Z3196⟩,⟨⟨(R u1 Z213 1),Z4510,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1095,(R Z5793 u102 102),Z1095,Z1095⟩,⟨Z2330,(R (R Z7250 u98 98) u104 104),Z2330,Z2330⟩,Z3437⟩,⟨⟨(R u65 Z434 65),(R Z4877 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,Z6307,Z1366,Z1366⟩,⟨(R u113 Z2623 113),(R (R (R Z7522 u24 24) u88 88) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3670⟩,⟨⟨Z712,(R Z5095 u106 106),Z712,Z712⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6710,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2883 u24 24),(R Z7780 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3971⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4272 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,(R Z5436 u106 106),Z970,Z970⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6993 u98 98),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R Z3225 u128 128)⟩,⟨⟨Z264,(R Z4602 u102 102),Z264,Z264⟩,⟨(R Z1180 u88 88),(R Z5851 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2369 u48 48),(R (R Z7317 u24 24) u88 88),(R Z2369 u48 48),(R Z2369 u48 48)⟩,Z3493⟩,⟨⟨(R Z485 u26 26),(R (R Z4940 u76 76) u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u124 (R u90 Z1424 90) 124),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨Z2700,(R (R (R Z7548 u24 24) u88 88) u104 104),Z2700,Z2700⟩,Z3721⟩,⟨⟨(R u15 Z734 15),(R Z5164 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1657 u88 88) u128 128),Z6766,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,(R u113 Z2955 113),Z4020⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4324,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1010,(R Z5591 u106 106),Z1010,Z1010⟩,⟨Z2104,(R (R Z7083 u24 24) u88 88),Z2104,Z2104⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z309 15),(R Z4692 u107 107),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1316 90),Z6023,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u113 Z2527 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3540⟩,⟨⟨(R Z588 u44 44),(R Z5001 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1478,Z6486,Z1478,Z1478⟩,⟨Z2769,(R Z7651 u98 98),Z2769,Z2769⟩,Z3810⟩,⟨⟨(R u15 Z759 15),(R Z5238 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1821 36),(R (R Z6805 u24 24) u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z3018,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4440,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1046,(R Z5677 u102 102),Z1046,Z1046⟩,⟨(R Z2157 u44 44),Z7190,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3378⟩,⟨⟨(R Z376 u24 24),(R (R Z4790 u86 86) u102 102),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u90 Z1333 90),Z6135,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u49 Z2544 49),(R (R Z7504 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3615⟩,⟨⟨Z688,(R Z5066 u106 106),Z688,Z688⟩,⟨Z1514,(R Z6602 u104 104),Z1514,Z1514⟩,⟨(R u63 Z2826 63),(R Z7733 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3861⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5297 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,Z6853,Z1911,Z1911⟩,(R u63 Z3128 63),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4228 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R Z5370 u86 86),Z941,Z941⟩,⟨Z1941,(R (R (R Z6949 u24 24) u88 88) u98 98),Z1941,Z1941⟩,Z3200⟩,⟨⟨(R u65 Z227 65),(R Z4528 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1141,(R (R Z5801 u102 102) u106 106),Z1141,Z1141⟩,⟨(R Z2347 u111 111),(R Z7276 u104 104),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3454⟩,⟨⟨(R u65 Z446 65),(R Z4889 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z6326,Z1389,Z1389⟩,⟨(R u113 Z2634 113),(R (R (R Z7527 u24 24) u88 88) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3683⟩,⟨⟨Z717,(R Z5129 u102 102),Z717,Z717⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6721 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z7832 u104 104),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,Z3982⟩⟩,⟨⟨⟨Z35,(R Z4284 u86 86),Z35,Z35⟩,⟨Z978,Z5456,Z978,Z978⟩,⟨(R u36 Z2031 36),(R Z7009 u104 104),(R u36 Z2031 36),(R u36 Z2031 36)⟩,(R u63 Z3232 63)⟩,⟨⟨Z272,(R Z4620 u102 102),Z272,Z272⟩,⟨Z1248,(R Z5915 u98 98),Z1248,Z1248⟩,⟨(R u112 Z2390 112),Z7334,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3503⟩,⟨⟨Z512,(R (R Z4949 u76 76) u86 86),Z512,Z512⟩,⟨(R u90 Z1431 90),(R (R Z6390 u24 24) u88 88),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2727 113),(R (R Z7553 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3735⟩,⟨⟨(R u15 Z741 15),(R Z5177 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6791,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2965,Z4040⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4336 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1017 u88 88),(R Z5626 u107 107),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R Z7091 u24 24) u88 88),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z328 79),Z4728,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1320 90),Z6059,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u113 Z2531 113),Z7433,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3559⟩,⟨⟨(R u15 Z622 15),(R (R Z5021 u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1494,(R Z6539 u98 98),Z1494,Z1494⟩,⟨Z2778,Z7674,Z2778,Z2778⟩,Z3826⟩,⟨⟨(R u15 Z764 15),(R Z5251 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1828 36),Z6823,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u127 (R u124 Z3051 124) 127),(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4460,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1071 u86 86),(R Z5692 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2211 u44 44),(R (R Z7203 u24 24) u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3394⟩,⟨⟨Z380,(R Z4831 u106 106),Z380,Z380⟩,⟨(R u90 Z1337 90),Z6154,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u49 Z2548 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3619⟩,⟨⟨Z693,(R Z5073 u86 86),Z693,Z693⟩,⟨(R u90 Z1527 90),(R Z6630 u104 104),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 Z2841 127),(R (R Z7741 u98 98) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5316 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R (R Z6887 u24 24) u88 88),Z1923,Z1923⟩,(R u127 Z3153 127),(R Z4154 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4250,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z951,(R (R Z5389 u86 86) u102 102),Z951,Z951⟩,⟨Z1945,(R (R Z6953 u24 24) u88 88),Z1945,Z1945⟩,Z3211⟩,⟨⟨(R u65 Z238 65),Z4544,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),(R Z5808 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2355,Z7295,Z2355,Z2355⟩,Z3460⟩,⟨⟨(R u65 Z452 65),(R (R Z4912 u76 76) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,(R (R Z6354 u24 24) u88 88),Z1394,Z1394⟩,⟨(R u36 Z2666 36),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3697⟩,⟨⟨Z722,(R Z5139 u102 102),Z722,Z722⟩,⟨(R Z1627 u24 24),Z6742,(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2912,Z3992⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4294 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z985,(R (R Z5474 u102 102) u106 106),Z985,Z985⟩,⟨(R u36 Z2037 36),(R Z7020 u104 104),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z294 u86 86),Z4640,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1262 90),Z5963,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7400 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3522⟩,⟨⟨(R u15 Z519 15),(R Z4955 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,Z6402,Z1447,Z1447⟩,⟨(R u113 Z2738 113),(R (R Z7563 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3741⟩,⟨⟨(R u79 Z745 79),(R Z5197 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1737,(R (R (R Z6796 u24 24) u88 88) u98 98),Z1737,Z1737⟩,(R (R Z2991 u26 26) u60 60),(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4348 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1021 u88 88),Z5655,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2142,(R Z7111 u104 104),Z2142,Z2142⟩,Z3320⟩,⟨⟨(R u79 Z340 79),Z4751,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1324 90),Z6094,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2535 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3575⟩,⟨⟨(R u79 Z647 79),(R (R Z5026 u76 76) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,(R Z6559 u98 98),Z1499,Z1499⟩,⟨(R Z2801 u86 86),(R Z7689 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3830⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5265,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u36 Z1837 36),(R Z6839 u98 98),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u124 (R u108 Z3105 108) 124),(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4478 u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1081,(R Z5724 u102 102),Z1081,Z1081⟩,⟨Z2300,(R (R (R Z7208 u24 24) u88 88) u104 104),Z2300,Z2300⟩,Z3412⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4852 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1341,Z6199,Z1341,Z1341⟩,⟨(R u113 Z2568 113),(R (R Z7513 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3637⟩,⟨⟨Z697,(R (R Z5079 u86 86) u102 102),Z697,Z697⟩,⟨(R u90 Z1533 90),Z6666,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 Z2850 127),(R (R Z7752 u98 98) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3881⟩,⟨⟨Z887,(R Z5340 u86 86),Z887,Z887⟩,⟨Z1929,Z6906,Z1929,Z1929⟩,(R u127 Z3164 127),Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4262 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z965,(R (R Z5402 u86 86) u106 106),Z965,Z965⟩,⟨Z2015,(R (R Z6958 u24 24) u88 88),Z2015,Z2015⟩,Z3221⟩,⟨⟨Z258,(R Z4592 u102 102),Z258,Z258⟩,⟨Z1174,(R Z5825 u107 107),Z1174,Z1174⟩,⟨Z2365,(R (R Z7308 u24 24) u88 88),Z2365,Z2365⟩,Z3467⟩,⟨⟨(R Z480 u26 26),(R (R Z4930 u76 76) u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1411,(R (R (R Z6362 u24 24) u88 88) u98 98),Z1411,Z1411⟩,⟨(R u124 Z2684 124),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3710⟩,⟨⟨(R u15 Z728 15),(R Z5157 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1631 u24 24),(R Z6757 u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u113 Z2946 113),Z4006⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4312 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z999,(R (R Z5488 u106 106) u107 107),Z999,Z999⟩,⟨Z2046,(R (R Z7054 u24 24) u88 88),Z2046,Z2046⟩,(R u63 Z3244 63)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4672 u106 106),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1268 90),Z5995,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2515 49),(R (R Z7405 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3531⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z4982 u76 76) u102 102),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1468,Z6442,Z1468,Z1468⟩,⟨(R u113 Z2745 113),Z7567,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3765⟩,⟨⟨(R u79 Z751 79),(R (R Z5202 u86 86) u107 107),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z6800 u24 24) u88 88),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u124 Z3002 124),(R (R Z4060 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4368,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1026,(R Z5672 u102 102),Z1026,Z1026⟩,⟨Z2153,Z7173,Z2153,Z2153⟩,Z3325⟩,⟨⟨Z353,(R Z4768 u86 86),Z353,Z353⟩,⟨(R u90 Z1328 90),(R (R Z6114 u24 24) u88 88),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u113 Z2540 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3591⟩,⟨⟨(R u79 Z658 79),(R (R Z5039 u76 76) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1504,Z6579,Z1504,Z1504⟩,⟨(R (R Z2805 u86 86) u102 102),Z7699,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3847⟩,⟨⟨Z811,(R Z5285 u106 106),Z811,Z811⟩,⟨Z1871,(R Z6847 u98 98),Z1871,Z1871⟩,(R u124 (R u108 Z3117 108) 124),Z4122⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4490 u107 107),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1085,(R Z5735 u106 106),Z1085,Z1085⟩,⟨Z2326,(R (R Z7214 u24 24) u88 88),Z2326,Z2326⟩,Z3432⟩,⟨⟨Z406,(R (R Z4869 u102 102) u106 106),Z406,Z406⟩,⟨Z1355,(R (R Z6294 u24 24) u88 88),Z1355,Z1355⟩,⟨(R u49 Z2598 49),(R (R Z7518 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3654⟩,⟨⟨Z706,(R Z5083 u86 86),Z706,Z706⟩,⟨(R u90 Z1545 90),Z6694,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2870,(R Z7769 u104 104),Z2870,Z2870⟩,Z3915⟩,⟨⟨(R u90 Z905 90),(R Z5349 u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1933,(R (R Z6932 u24 24) u88 88),Z1933,Z1933⟩,Z3177,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4212,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z925,(R (R Z5364 u86 86) u102 102),Z925,Z925⟩,⟨Z1938,Z6945,Z1938,Z1938⟩,Z3197⟩,⟨⟨(R u65 Z221 65),(R Z4518 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1096,(R (R (R Z5796 u102 102) u106 106) u107 107),Z1096,Z1096⟩,⟨(R Z2342 u111 111),(R Z7254 u98 98),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3439⟩,⟨⟨(R u65 Z437 65),Z4880,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,Z6318,Z1369,Z1369⟩,⟨(R u113 Z2624 113),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3675⟩,⟨⟨Z714,(R Z5118 u102 102),Z714,Z714⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6714,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2884 u24 24),(R Z7801 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4278 u86 86) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,(R Z5445 u102 102),Z972,Z972⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z6994 u98 98) u104 104),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R Z3226 u128 128)⟩,⟨⟨Z267,(R Z4604 u102 102),Z267,Z267⟩,⟨Z1181,(R Z5854 u107 107),Z1181,Z1181⟩,⟨Z2373,(R (R Z7319 u24 24) u88 88),Z2373,Z2373⟩,Z3495⟩,⟨⟨(R u90 Z491 90),(R (R Z4941 u76 76) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1425,(R (R (R Z6375 u24 24) u88 88) u104 104),Z1425,Z1425⟩,⟨(R u49 Z2706 49),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3722⟩,⟨⟨(R u15 Z735 15),(R Z5166 u107 107),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6767,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2956 113),(R Z4026 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4326,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1011,(R Z5599 u102 102),Z1011,Z1011⟩,⟨Z2108,(R (R (R Z7085 u24 24) u88 88) u98 98),Z2108,Z2108⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z314 15),Z4700,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1317 90),Z6026,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2528 113),Z7411,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3542⟩,⟨⟨(R Z590 u44 44),(R (R Z5003 u76 76) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1479,Z6490,Z1479,Z1479⟩,⟨Z2773,(R Z7653 u104 104),Z2773,Z2773⟩,Z3813⟩,⟨⟨(R u15 Z760 15),(R Z5240 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1822 36),(R Z6819 u98 98),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u63 Z3037 63),(R Z4076 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4444 u106 106),Z158,Z158⟩,⟨Z1048,(R Z5679 u102 102),Z1048,Z1048⟩,⟨(R Z2158 u44 44),Z7191,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3380⟩,⟨⟨(R Z377 u24 24),(R Z4796 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1334 90),Z6138,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2545 49),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3616⟩,⟨⟨Z689,Z5068,Z689,Z689⟩,⟨Z1515,Z6622,Z1515,Z1515⟩,⟨(R u127 Z2834 127),(R (R Z7734 u98 98) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3866⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5300 u107 107),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1918 u102 102),(R Z6866 u104 104),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u63 Z3140 63),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4232 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z948,(R (R Z5382 u86 86) u102 102),Z948,Z948⟩,⟨Z1942,(R (R Z6950 u24 24) u88 88),Z1942,Z1942⟩,Z3201⟩,⟨⟨(R u65 Z232 65),(R Z4530 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1142,(R (R Z5802 u102 102) u107 107),Z1142,Z1142⟩,⟨Z2348,Z7290,Z2348,Z2348⟩,Z3455⟩,⟨⟨(R u65 Z447 65),(R Z4893 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,Z6334,Z1390,Z1390⟩,⟨(R u113 Z2635 113),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3684⟩,⟨⟨Z718,(R Z5131 u106 106),Z718,Z718⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6729,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R (R Z2909 u88 88) u104 104) u128 128),Z3984⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4286 u86 86) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,(R Z5457 u106 106),Z979,Z979⟩,⟨Z2033,Z7012,Z2033,Z2033⟩,(R u63 Z3233 63)⟩,⟨⟨Z273,(R Z4624 u106 106),Z273,Z273⟩,⟨(R Z1256 u26 26),Z5943,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R Z2399 u102 102) u106 106),Z7351,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3505⟩,⟨⟨(R u15 Z513 15),(R (R Z4951 u76 76) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u124 (R u90 Z1433 90) 124),(R (R Z6394 u24 24) u88 88),(R u124 (R u90 Z1433 90) 124),(R u124 (R u90 Z1433 90) 124)⟩,⟨(R u113 Z2731 113),(R (R Z7555 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3737⟩,⟨⟨(R u79 Z742 79),(R Z5180 u107 107),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6793 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2988 u26 26) u60 60),Z4046⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4340,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1018 u88 88),(R Z5635 u106 106),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2134 u106 106),(R (R Z7093 u24 24) u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z331 79),(R (R Z4742 u76 76) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1321 90),(R Z6063 u98 98),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u113 Z2532 113),(R (R Z7446 u98 98) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3560⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1495,(R Z6547 u98 98),Z1495,Z1495⟩,⟨Z2781,Z7677,Z2781,Z2781⟩,Z3827⟩,⟨⟨(R u15 Z766 15),Z5255,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1830 36),Z6826,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u127 Z3057 127),(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨Z162,Z4466,Z162,Z162⟩,⟨(R Z1072 u86 86),Z5706,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2212 u44 44),(R (R Z7204 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3395⟩,⟨⟨Z390,Z4838,Z390,Z390⟩,⟨(R u90 Z1338 90),(R (R Z6178 u24 24) u88 88),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u49 Z2549 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3620⟩,⟨⟨Z694,(R Z5075 u86 86),Z694,Z694⟩,⟨Z1529,(R Z6650 u104 104),Z1529,Z1529⟩,⟨(R u127 Z2846 127),(R Z7744 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3878⟩,⟨⟨Z864,(R (R Z5318 u86 86) u102 102),Z864,Z864⟩,⟨Z1925,Z6902,Z1925,Z1925⟩,(R u127 Z3154 127),(R Z4156 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4252,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z952,(R Z5394 u86 86),Z952,Z952⟩,⟨Z1977,(R (R Z6955 u24 24) u88 88),Z1977,Z1977⟩,Z3212⟩,⟨⟨(R u65 Z239 65),Z4550,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,(R (R Z5817 u106 106) u107 107),Z1167,Z1167⟩,⟨Z2356,Z7296,Z2356,Z2356⟩,Z3462⟩,⟨⟨Z459,(R (R Z4914 u76 76) u106 106),Z459,Z459⟩,⟨Z1399,(R (R Z6355 u24 24) u88 88),Z1399,Z1399⟩,⟨(R Z2669 u60 60),(R (R Z7533 u24 24) u88 88),(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z3703⟩,⟨⟨Z723,Z5140,Z723,Z723⟩,⟨(R Z1628 u24 24),Z6747,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u49 Z2920 49),Z3998⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4302 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z986,(R Z5478 u102 102),Z986,Z986⟩,⟨Z2040,Z7032,Z2040,Z2040⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z295 u102 102),Z4648,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1264 90),Z5970,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u112 (R u108 Z2493 108) 112),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,Z3524⟩,⟨⟨(R u15 Z531 15),(R (R Z4957 u76 76) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,Z6418,Z1452,Z1452⟩,⟨(R u113 Z2739 113),(R (R Z7564 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3746⟩,⟨⟨(R u79 Z747 79),(R (R Z5199 u86 86) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,(R (R Z6797 u24 24) u88 88),Z1765,Z1765⟩,(R u124 Z2992 124),(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4352,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1022 u88 88),(R Z5656 u106 106),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2144,Z7112,Z2144,Z2144⟩,Z3321⟩,⟨⟨(R u79 Z341 79),(R Z4752 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1325 90),Z6095,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u113 Z2536 113),(R (R Z7490 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3578⟩,⟨⟨(R u79 Z648 79),(R (R Z5028 u76 76) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,(R Z6563 u98 98),Z1500,Z1500⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z7690 u98 98) u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3831⟩,⟨⟨(R u79 Z792 79),(R (R Z5278 u102 102) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u36 Z1840 36) u44 44),(R (R Z6841 u98 98) u104 104),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,(R u124 (R u108 Z3107 108) 124),(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4480 u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1082,(R Z5725 u106 106),Z1082,Z1082⟩,⟨Z2316,(R (R Z7211 u24 24) u88 88),Z2316,Z2316⟩,Z3417⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4853 u107 107),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1343,Z6222,Z1343,Z1343⟩,⟨(R u113 Z2571 113),(R (R Z7514 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3639⟩,⟨⟨Z702,(R Z5080 u86 86),Z702,Z702⟩,⟨(R u90 Z1538 90),Z6667,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u127 Z2852 127),(R (R Z7753 u98 98) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3895⟩,⟨⟨(R Z888 u26 26),(R Z5341 u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1930,(R Z6910 u104 104),Z1930,Z1930⟩,(R u127 Z3165 127),Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4266 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,(R (R Z5405 u86 86) u107 107),Z966,Z966⟩,⟨Z2016,Z6960,Z2016,Z2016⟩,Z3222⟩,⟨⟨Z261,(R (R Z4594 u102 102) u106 106),Z261,Z261⟩,⟨(R Z1176 u88 88),(R Z5827 u107 107),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2366,(R (R Z7309 u24 24) u88 88),Z2366,Z2366⟩,Z3488⟩,⟨⟨(R Z482 u26 26),(R Z4934 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1418 u26 26) u60 60),(R (R (R Z6363 u24 24) u88 88) u98 98),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R u124 Z2688 124),(R (R Z7542 u24 24) u88 88),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3716⟩,⟨⟨(R u15 Z730 15),(R (R Z5158 u102 102) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1653 u88 88),Z6762,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u113 Z2947 113),Z4008⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4318,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1000,(R Z5491 u106 106),Z1000,Z1000⟩,⟨(R u36 Z2049 36),Z7056,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4676 u107 107),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1273,Z6007,Z1273,Z1273⟩,⟨(R u49 Z2524 49),(R (R Z7407 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3536⟩,⟨⟨Z579,(R (R Z4984 u76 76) u106 106),Z579,Z579⟩,⟨Z1469,Z6446,Z1469,Z1469⟩,⟨Z2753,(R Z7643 u98 98),Z2753,Z2753⟩,Z3773⟩,⟨⟨(R u79 Z754 79),(R Z5205 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1814 u100 100),(R (R Z6802 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u124 (R u90 Z3004 90) 124),(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4428,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1027,(R (R Z5673 u102 102) u106 106),Z1027,Z1027⟩,⟨Z2154,(R (R Z7174 u24 24) u88 88),Z2154,Z2154⟩,Z3326⟩,⟨⟨Z366,(R Z4775 u102 102),Z366,Z366⟩,⟨(R u90 Z1330 90),Z6118,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2541,(R (R Z7501 u24 24) u88 88),Z2541,Z2541⟩,Z3595⟩,⟨⟨(R u79 Z660 79),(R (R Z5044 u76 76) u107 107),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1508,Z6587,Z1508,Z1508⟩,⟨Z2806,Z7702,Z2806,Z2806⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5292 u106 106) u107 107),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1873,Z6848,Z1873,Z1873⟩,(R (R u124 Z3119 124) u128 128),Z4124⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4492 u107 107),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1086,(R Z5737 u106 106),Z1086,Z1086⟩,⟨Z2327,Z7227,Z2327,Z2327⟩,Z3433⟩,⟨⟨(R u1 Z414 1),(R (R Z4870 u102 102) u107 107),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,Z6299,Z1356,Z1356⟩,⟨(R u49 Z2610 49),(R (R Z7519 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3661⟩,⟨⟨Z708,(R Z5085 u86 86),Z708,Z708⟩,⟨(R Z1550 u86 86),Z6695,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2880,Z7773,Z2880,Z2880⟩,Z3927⟩,⟨⟨(R Z913 u86 86),(R Z5352 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1934,Z6933,Z1934,Z1934⟩,Z3186,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4220 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,(R Z5365 u86 86),Z926,Z926⟩,⟨Z1939,(R (R Z6947 u24 24) u88 88),Z1939,Z1939⟩,Z3198⟩,⟨⟨(R u65 Z225 65),(R Z4520 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1100 u24 24),(R (R Z5797 u102 102) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2343 u111 111),(R Z7255 u98 98),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3451⟩,⟨⟨(R u65 Z440 65),(R (R Z4883 u106 106) u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,(R Z6322 u104 104),Z1376,Z1376⟩,⟨(R u113 Z2632 113),(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3680⟩,⟨⟨Z715,(R Z5120 u106 106),Z715,Z715⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6716,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2885 u24 24),Z7813,(R Z2885 u24 24),(R Z2885 u24 24)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4280 u86 86) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R Z5447 u106 106),Z973,Z973⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6997 u98 98),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R Z3227 u128 128)⟩,⟨⟨Z270,(R Z4612 u102 102),Z270,Z270⟩,⟨Z1235,(R Z5861 u107 107),Z1235,Z1235⟩,⟨(R u112 Z2377 112),Z7332,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3496⟩,⟨⟨(R u90 Z502 90),(R (R (R Z4943 u76 76) u86 86) u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u124 Z1427 124),(R (R Z6378 u24 24) u88 88),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u49 Z2707 49),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3724⟩,⟨⟨(R u15 Z737 15),Z5169,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6779 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2958 113),(R Z4028 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4328,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1012,(R Z5601 u106 106),Z1012,Z1012⟩,⟨(R (R Z2130 u106 106) u107 107),(R (R (R Z7088 u24 24) u88 88) u104 104),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z317 15),Z4706,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1318 90),(R (R Z6046 u24 24) u88 88),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2529 113),Z7423,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3543⟩,⟨⟨Z618,(R (R Z5005 u76 76) u106 106),Z618,Z618⟩,⟨Z1480,(R Z6495 u98 98),Z1480,Z1480⟩,⟨Z2775,Z7654,Z2775,Z2775⟩,Z3817⟩,⟨⟨(R u15 Z761 15),Z5244,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1824 36),Z6820,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u127 (R u124 Z3045 124) 127),(R (R Z4086 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4448 u107 107),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1063,Z5684,Z1063,Z1063⟩,⟨(R Z2159 u44 44),(R Z7195 u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3392⟩,⟨⟨(R Z378 u24 24),(R Z4798 u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1335 90),(R Z6142 u104 104),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u49 Z2546 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3617⟩,⟨⟨Z690,Z5070,Z690,Z690⟩,⟨Z1516,Z6623,Z1516,Z1516⟩,⟨(R u127 Z2837 127),(R Z7738 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3873⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5304,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1920 u102 102),(R Z6867 u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3151 127),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4236,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z949,(R (R (R Z5383 u86 86) u102 102) u106 106),Z949,Z949⟩,⟨Z1943,(R (R Z6951 u24 24) u88 88),Z1943,Z1943⟩,Z3202⟩,⟨⟨(R u65 Z233 65),(R Z4532 u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1151 u24 24),(R (R Z5804 u102 102) u107 107),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2353,(R (R Z7293 u24 24) u88 88),Z2353,Z2353⟩,Z3456⟩,⟨⟨(R u65 Z449 65),(R Z4904 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1392,Z6346,Z1392,Z1392⟩,⟨(R u113 Z2636 113),(R (R (R Z7529 u24 24) u88 88) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3686⟩,⟨⟨Z720,Z5135,Z720,Z720⟩,⟨Z1606,(R (R Z6734 u24 24) u88 88),Z1606,Z1606⟩,(R (R (R Z2910 u88 88) u104 104) u128 128),(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4290 u86 86) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,(R Z5458 u107 107),Z980,Z980⟩,⟨Z2034,Z7014,Z2034,Z2034⟩,(R u63 Z3234 63)⟩,⟨⟨Z275,(R Z4628 u107 107),Z275,Z275⟩,⟨(R Z1259 u26 26),Z5947,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7398 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3510⟩,⟨⟨(R u15 Z517 15),(R Z4953 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u124 (R u90 Z1435 90) 124),(R (R Z6398 u24 24) u88 88),(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨(R u113 Z2732 113),(R (R Z7556 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3738⟩,⟨⟨(R u79 Z743 79),Z5191,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6794 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2989 u26 26) u60 60),Z4048⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4342 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1019 u88 88),(R Z5637 u106 106),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2135 u107 107),(R (R Z7094 u24 24) u88 88),(R Z2135 u107 107),(R Z2135 u107 107)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z334 79),(R (R Z4744 u76 76) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1322 90),Z6067,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u113 Z2533 113),(R Z7454 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3561⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5023 u76 76) u102 102) u107 107),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1496,(R Z6555 u98 98),Z1496,Z1496⟩,⟨Z2790,Z7684,Z2790,Z2790⟩,Z3828⟩,⟨⟨(R u79 Z786 79),(R Z5259 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1831 36),Z6828,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u127 Z3062 127),(R (R Z4098 u76 76) u107 107)⟩⟩,⟨⟨⟨Z173,Z4470,Z173,Z173⟩,⟨(R Z1074 u86 86),(R (R Z5718 u102 102) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2214 u44 44),(R (R (R Z7205 u24 24) u88 88) u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3397⟩,⟨⟨(R Z400 u88 88),(R Z4840 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1339 90),(R Z6194 u98 98),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u49 Z2550 49),(R (R Z7511 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3632⟩,⟨⟨Z695,(R Z5076 u86 86),Z695,Z695⟩,⟨Z1530,Z6658,Z1530,Z1530⟩,⟨(R u127 Z2847 127),(R Z7746 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3879⟩,⟨⟨Z876,(R (R Z5320 u86 86) u106 106),Z876,Z876⟩,⟨Z1927,(R (R Z6903 u24 24) u88 88),Z1927,Z1927⟩,(R u127 Z3162 127),Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4254 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R (R (R Z5397 u86 86) u106 106) u107 107),Z961,Z961⟩,⟨Z2001,(R (R Z6956 u24 24) u88 88),Z2001,Z2001⟩,Z3213⟩,⟨⟨Z247,Z4552,Z247,Z247⟩,⟨Z1168,(R Z5820 u106 106),Z1168,Z1168⟩,⟨Z2357,Z7305,Z2357,Z2357⟩,Z3464⟩,⟨⟨Z460,(R (R Z4921 u76 76) u86 86),Z460,Z460⟩,⟨Z1400,(R (R Z6358 u24 24) u88 88),Z1400,Z1400⟩,⟨(R u124 Z2678 124),(R (R Z7536 u24 24) u88 88),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3707⟩,⟨⟨(R u15 Z726 15),(R Z5141 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1629,Z6749,Z1629,Z1629⟩,(R u49 Z2921 49),Z4000⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4304 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,(R Z5481 u106 106),Z990,Z990⟩,⟨(R u36 Z2042 36),(R (R Z7039 u24 24) u88 88),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u63 Z3239 63)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4661 u106 106),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1265 90),(R (R Z5974 u24 24) u88 88),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R Z7402 u24 24) u88 88),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128)⟩,Z3527⟩,⟨⟨(R u79 Z550 79),(R (R Z4959 u76 76) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1455,(R Z6422 u104 104),Z1455,Z1455⟩,⟨(R u113 Z2743 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3756⟩,⟨⟨(R u79 Z748 79),(R Z5200 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1770 36),(R (R Z6798 u24 24) u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u124 (R u90 Z2995 90) 124),(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4360,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,(R Z5657 u107 107),Z1023,Z1023⟩,⟨Z2145,Z7117,Z2145,Z2145⟩,Z3323⟩,⟨⟨(R u79 Z343 79),(R Z4759 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1326 90),Z6098,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u113 Z2537 113),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3581⟩,⟨⟨(R u79 Z656 79),(R (R Z5030 u76 76) u107 107),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1502,(R Z6566 u98 98),Z1502,Z1502⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7694 u98 98),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3832⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5282 u102 102),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z6842 u98 98),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,(R u124 (R u108 Z3111 108) 124),(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4482,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1083,(R Z5726 u107 107),Z1083,Z1083⟩,⟨Z2318,(R (R Z7212 u24 24) u88 88),Z2318,Z2318⟩,Z3418⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4858,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1344,Z6235,Z1344,Z1344⟩,⟨(R u113 Z2572 113),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3641⟩,⟨⟨Z704,(R (R Z5081 u86 86) u106 106),Z704,Z704⟩,⟨(R u90 Z1539 90),Z6670,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2855,(R Z7764 u98 98),Z2855,Z2855⟩,Z3903⟩,⟨⟨(R Z889 u26 26),(R (R Z5343 u86 86) u102 102),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1931,(R (R Z6918 u24 24) u88 88),Z1931,Z1931⟩,(R u127 Z3166 127),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4268 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,(R Z5409 u86 86),Z967,Z967⟩,⟨Z2019,Z6980,Z2019,Z2019⟩,Z3223⟩,⟨⟨Z262,(R (R Z4596 u102 102) u106 106),Z262,Z262⟩,⟨(R Z1177 u88 88),(R (R Z5840 u106 106) u107 107),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2367,(R (R (R Z7310 u24 24) u88 88) u98 98),Z2367,Z2367⟩,Z3489⟩,⟨⟨(R Z483 u26 26),(R (R Z4937 u76 76) u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1421 90),(R (R Z6366 u24 24) u88 88),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u124 Z2691 124),(R (R Z7544 u24 24) u88 88),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3718⟩,⟨⟨(R u15 Z731 15),(R (R Z5159 u102 102) u107 107),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1655 u128 128),Z6764,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u113 Z2952 113),(R Z4014 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4320,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,(R Z5493 u106 106),Z1004,Z1004⟩,⟨Z2083,(R Z7072 u98 98),Z2083,Z2083⟩,(R u127 Z3253 127)⟩,⟨⟨Z300,(R Z4684 u107 107),Z300,Z300⟩,⟨Z1287,Z6018,Z1287,Z1287⟩,⟨(R u113 Z2525 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3538⟩,⟨⟨Z586,(R Z4991 u76 76),Z586,Z586⟩,⟨Z1470,Z6462,Z1470,Z1470⟩,⟨Z2767,(R Z7646 u98 98),Z2767,Z2767⟩,Z3774⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5207 u86 86),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z6803 u24 24) u88 88),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u124 (R u90 Z3006 90) 124),(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4434 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,(R (R Z5674 u102 102) u107 107),Z1031,Z1031⟩,⟨Z2155,Z7177,Z2155,Z2155⟩,Z3357⟩,⟨⟨(R Z374 u24 24),(R Z4777 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1331 90),Z6122,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u49 Z2542 49),(R (R (R Z7502 u24 24) u88 88) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3613⟩,⟨⟨Z669,(R Z5057 u86 86),Z669,Z669⟩,⟨Z1509,Z6591,Z1509,Z1509⟩,⟨(R u63 Z2814 63),Z7706,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3849⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5293 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1892,(R Z6849 u104 104),Z1892,Z1892⟩,Z3124,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4494,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1093,(R (R Z5789 u102 102) u106 106),Z1093,Z1093⟩,⟨Z2328,Z7236,Z2328,Z2328⟩,Z3434⟩,⟨⟨(R u1 Z415 1),(R Z4873 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1362,Z6302,Z1362,Z1362⟩,⟨(R u113 Z2621 113),(R (R Z7520 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3665⟩,⟨⟨Z710,(R Z5087 u86 86),Z710,Z710⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6698,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2881 u24 24),(R Z7776 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3931⟩,⟨⟨Z917,(R (R Z5354 u86 86) u102 102),Z917,Z917⟩,⟨Z1935,Z6935,Z1935,Z1935⟩,Z3194,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4224,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z939,(R (R Z5366 u86 86) u106 106),Z939,Z939⟩,⟨Z1940,(R (R Z6948 u24 24) u88 88),Z1940,Z1940⟩,Z3199⟩,⟨⟨(R u65 Z226 65),Z4524,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,(R (R Z5799 u102 102) u106 106),Z1129,Z1129⟩,⟨(R Z2345 u111 111),(R Z7258 u104 104),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3452⟩,⟨⟨(R u65 Z441 65),(R Z4886 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,(R Z6323 u104 104),Z1388,Z1388⟩,⟨(R u113 Z2633 113),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3682⟩,⟨⟨Z716,Z5127,Z716,Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6717 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2886,(R Z7821 u104 104),Z2886,Z2886⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4282 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z974,(R Z5455 u102 102),Z974,Z974⟩,⟨(R Z2029 u111 111),(R Z6999 u98 98),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R Z3229 u128 128)⟩,⟨⟨Z271,(R Z4618 u102 102),Z271,Z271⟩,⟨Z1247,Z5875,Z1247,Z1247⟩,⟨(R u112 Z2378 112),(R Z7333 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3498⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4945 u76 76) u86 86) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u124 Z1429 124),(R (R Z6386 u24 24) u88 88),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u49 Z2719 49),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3733⟩,⟨⟨(R u15 Z738 15),(R Z5175 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6786 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2961,Z4030⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4334 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1016,(R (R Z5618 u102 102) u106 106),Z1016,Z1016⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z7089 u24 24) u88 88),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩,⟨⟨(R u15 Z320 15),Z4708,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1319 90),Z6058,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u113 Z2530 113),Z7432,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3553⟩,⟨⟨(R u15 Z621 15),(R Z5011 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,(R Z6535 u98 98),Z1482,Z1482⟩,⟨Z2776,Z7659,Z2776,Z2776⟩,Z3823⟩,⟨⟨(R u15 Z763 15),(R Z5249 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1825 36),(R Z6822 u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u127 (R u124 Z3049 124) 127),(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4452,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1070 u86 86),(R Z5690 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2162 u44 44),(R (R Z7202 u24 24) u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3393⟩,⟨⟨(R Z379 u24 24),(R Z4806 u106 106),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u90 Z1336 90),Z6146,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u49 Z2547 49),(R (R Z7508 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3618⟩,⟨⟨Z692,Z5072,Z692,Z692⟩,⟨Z1520,Z6626,Z1520,Z1520⟩,⟨(R u127 Z2840 127),(R Z7739 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3874⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5311,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1922 u102 102),Z6873,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3152 127),Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4244,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,(R (R Z5387 u86 86) u102 102),Z950,Z950⟩,⟨Z1944,(R (R (R Z6952 u24 24) u88 88) u104 104),Z1944,Z1944⟩,Z3203⟩,⟨⟨(R u65 Z237 65),Z4536,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),(R (R Z5806 u102 102) u107 107),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2354,Z7294,Z2354,Z2354⟩,Z3458⟩,⟨⟨(R u65 Z450 65),(R (R Z4905 u76 76) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1393,(R (R Z6350 u24 24) u88 88),Z1393,Z1393⟩,⟨Z2647,(R (R (R Z7530 u24 24) u88 88) u98 98),Z2647,Z2647⟩,Z3688⟩,⟨⟨Z721,Z5137,Z721,Z721⟩,⟨Z1618,(R Z6738 u98 98),Z1618,Z1618⟩,(R (R (R Z2911 u88 88) u104 104) u128 128),Z3990⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4292 u86 86) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z984,Z5459,Z984,Z984⟩,⟨(R u36 Z2036 36),Z7015,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u63 Z3235 63)⟩,⟨⟨Z284,Z4632,Z284,Z284⟩,⟨(R Z1260 u26 26),Z5954,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7399 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3517⟩,⟨⟨(R u15 Z518 15),(R Z4954 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u124 Z1438 124),(R (R Z6399 u24 24) u88 88),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u113 Z2733 113),(R (R Z7562 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3739⟩,⟨⟨(R u79 Z744 79),(R Z5195 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1723 36),(R (R Z6795 u24 24) u88 88),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R Z2990 u26 26),(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4344 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1020,(R Z5654 u102 102),Z1020,Z1020⟩,⟨Z2141,(R Z7108 u98 98),Z2141,Z2141⟩,Z3317⟩,⟨⟨(R u79 Z335 79),(R (R Z4745 u76 76) u107 107),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1323 90),Z6078,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u113 Z2534 113),(R Z7472 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3572⟩,⟨⟨(R u79 Z646 79),(R (R Z5024 u76 76) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1497,(R Z6558 u98 98),Z1497,Z1497⟩,⟨(R Z2800 u102 102),(R Z7688 u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3829⟩,⟨⟨(R u79 Z787 79),(R Z5261 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1834 36),Z6833,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u124 (R u108 Z3100 108) 124),(R (R Z4100 u76 76) u107 107)⟩⟩,⟨⟨⟨Z179,Z4472,Z179,Z179⟩,⟨Z1075,(R (R Z5719 u102 102) u107 107),Z1075,Z1075⟩,⟨Z2295,(R (R Z7206 u24 24) u88 88),Z2295,Z2295⟩,Z3399⟩,⟨⟨(R Z401 u104 104),Z4848,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1340 90),(R Z6195 u98 98),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u49 Z2551 49),(R (R (R Z7512 u24 24) u88 88) u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3635⟩,⟨⟨Z696,(R Z5077 u86 86),Z696,Z696⟩,⟨(R u90 Z1532 90),Z6663,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 Z2849 127),(R (R Z7751 u98 98) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3880⟩,⟨⟨Z877,(R Z5324 u86 86),Z877,Z877⟩,⟨Z1928,Z6905,Z1928,Z1928⟩,(R u127 Z3163 127),(R Z4168 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4256 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,(R (R Z5400 u86 86) u106 106),Z964,Z964⟩,⟨Z2002,(R (R Z6957 u24 24) u88 88),Z2002,Z2002⟩,Z3220⟩,⟨⟨Z249,(R Z4590 u102 102),Z249,Z249⟩,⟨Z1171,(R Z5823 u107 107),Z1171,Z1171⟩,⟨Z2358,(R (R Z7307 u24 24) u88 88),Z2358,Z2358⟩,Z3465⟩,⟨⟨Z472,(R (R Z4928 u76 76) u102 102),Z472,Z472⟩,⟨Z1402,(R (R Z6359 u24 24) u88 88),Z1402,Z1402⟩,⟨(R u124 Z2682 124),(R (R Z7537 u24 24) u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3708⟩,⟨⟨(R u15 Z727 15),Z5147,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1630 u24 24),(R (R Z6750 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u49 Z2932 49),Z4002⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4310 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z995 u24 24),Z5485,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u36 Z2043 36),Z7041,(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4664 u106 106),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1267 90),(R Z5991 u98 98),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2511 49),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3528⟩,⟨⟨(R u79 Z555 79),(R Z4979 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1464,Z6434,Z1464,Z1464⟩,⟨(R u113 Z2744 113),(R (R Z7566 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3763⟩,⟨⟨(R u79 Z749 79),(R (R Z5201 u86 86) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1812 u100 100) u107 107),(R (R (R Z6799 u24 24) u88 88) u104 104),(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,(R u90 Z2998 90),(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4366,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1025,Z5662,Z1025,Z1025⟩,⟨Z2146,(R (R Z7130 u98 98) u104 104),Z2146,Z2146⟩,Z3324⟩,⟨⟨(R u79 Z346 79),(R Z4762 u107 107),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1327 90),Z6110,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u113 Z2538 113),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3589⟩,⟨⟨(R u79 Z657 79),(R Z5033 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1503,Z6571,Z1503,Z1503⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7698 u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3842⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5284 u102 102),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z6845 u98 98),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,(R u124 (R u108 Z3113 108) 124),(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4484,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1084,(R (R Z5732 u106 106) u107 107),Z1084,Z1084⟩,⟨Z2319,(R (R Z7213 u24 24) u88 88),Z2319,Z2319⟩,Z3420⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4868 u102 102),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1349,(R (R Z6238 u24 24) u88 88),Z1349,Z1349⟩,⟨(R u113 Z2574 113),(R (R Z7516 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3652⟩,⟨⟨Z705,(R (R Z5082 u86 86) u107 107),Z705,Z705⟩,⟨Z1542,Z6691,Z1542,Z1542⟩,⟨Z2859,(R Z7766 u98 98),Z2859,Z2859⟩,(R Z3911 u86 86)⟩,⟨⟨(R u90 Z904 90),(R (R Z5345 u86 86) u106 106),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1932,Z6921,Z1932,Z1932⟩,Z3175,(R Z4190 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4270 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R Z5416 u86 86),Z969,Z969⟩,⟨(R (R Z2024 u104 104) u111 111),Z6981,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R Z3224 u128 128)⟩,⟨⟨Z263,(R (R Z4598 u102 102) u107 107),Z263,Z263⟩,⟨(R Z1179 u88 88),(R Z5844 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2368,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2368,Z2368⟩,Z3491⟩,⟨⟨(R Z484 u26 26),(R (R Z4939 u76 76) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1422 90),(R (R Z6370 u24 24) u88 88),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2696 u100 100),(R (R (R Z7546 u24 24) u88 88) u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3719⟩,⟨⟨(R u15 Z732 15),(R Z5162 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1656 u88 88) u128 128),(R (R Z6765 u24 24) u88 88),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,(R u113 Z2953 113),Z4018⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4322,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1006,(R Z5589 u102 102),Z1006,Z1006⟩,⟨Z2084,Z7076,Z2084,Z2084⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z308 15),(R Z4690 u107 107),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1315 90),Z6019,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u113 Z2526 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3539⟩,⟨⟨(R Z587 u44 44),(R (R Z4993 u76 76) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1471,Z6478,Z1471,Z1471⟩,⟨Z2768,(R Z7648 u98 98),Z2768,Z2768⟩,Z3794⟩,⟨⟨Z758,(R Z5215 u106 106),Z758,Z758⟩,⟨(R u36 Z1819 36),(R (R Z6804 u24 24) u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u90 Z3009 90),(R Z4072 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4436 u102 102),Z141,Z141⟩,⟨Z1032,(R Z5675 u102 102),Z1032,Z1032⟩,⟨Z2156,(R (R Z7188 u24 24) u88 88),Z2156,Z2156⟩,Z3375⟩,⟨⟨Z375,Z4781,Z375,Z375⟩,⟨(R u90 Z1332 90),(R Z6131 u98 98),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u49 Z2543 49),(R (R Z7503 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3614⟩,⟨⟨Z671,(R Z5064 u102 102),Z671,Z671⟩,⟨Z1510,Z6595,Z1510,Z1510⟩,⟨(R u63 Z2815 63),(R Z7715 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5295 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1894,Z6850,Z1894,Z1894⟩,(R u63 Z3127 63),Z4130⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4504,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1094,(R (R Z5790 u102 102) u107 107),Z1094,Z1094⟩,⟨Z2329,Z7237,Z2329,Z2329⟩,Z3436⟩,⟨⟨(R u1 Z426 1),(R Z4875 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,Z6303,Z1364,Z1364⟩,⟨(R u113 Z2622 113),(R (R Z7521 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3668⟩,⟨⟨Z711,(R Z5093 u102 102),Z711,Z711⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6706,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2882 u24 24),(R Z7779 u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3955⟩,⟨⟨Z922,(R (R Z5356 u86 86) u106 106),Z922,Z922⟩,⟨Z1936,(R Z6939 u104 104),Z1936,Z1936⟩,Z3195,Z4206⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21624 ok21624)
