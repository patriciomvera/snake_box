import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s24764 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918823944650850332) (lf 8117477227315245695044) (lf 57349)) (node (lf 12953329809) (lf 113258019799064) (lf 12953329809) (lf 12953329809)) (node (lf 1062970472097464460) (lf 9395757068) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68726792364093) (lf 97865930522636) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944059559947) (lf 107214598537270) (lf 15944059559947) (lf 15944059559947)) (node (lf 6863008549520194945170) (lf 810743595270570030) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777753) (lf 990896933328093234) (lf 1777753) (lf 1777753)) (node (lf 3375385) (lf 1098959680723943444) (lf 3375385) (lf 3375385))) (node (node (lf 46732801155093) (lf 119859854573658) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150620029098) (lf 1008905280899776564) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 990907379560972370) (lf 1843423) (lf 1843423)) (node (lf 3260747) (lf 13288128548) (lf 3260747) (lf 3260747))) (node (node (lf 51131384569869) (lf 1008885489690476560) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926681115941660810297348) (lf 7516880968) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943791) (lf 12616957960) (lf 16040943791) (lf 16040943791)) (node (lf 3473791) (lf 134151828045866) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1204363) (lf 837765199141748782) (lf 9003074065242245660740) (lf 1204363)) (node (lf 32438747488267) (lf 783712101901647900) (lf 32438747488267) (lf 32438747488267)) (node (lf 102157552558725185994768402) (lf 9932890132) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105583) (lf 8117450174931155845132) (lf 2105583) (lf 2105583))) (node (node (lf 918813498284261508) (lf 918841539252813888) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538930286613) (lf 1008901980485746734) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398278219) (lf 882810542942093372) (lf 51133398278219) (lf 51133398278219)) (node (lf 3195173) (lf 118757188632596) (lf 3195173) (lf 3195173))) (node (node (lf 98966516703364) (lf 918813493921251344) (lf 98966516703364) (lf 98966516703364)) (node (lf 4362575901) (lf 100063880314934) (lf 4362575901) (lf 4362575901)) (node (lf 876645) (lf 1062926485121237000) (lf 876645) (lf 876645)) (node (lf 3211609) (lf 891806189405683750) (lf 3211609) (lf 3211609))) (node (node (lf 121508719763613) (lf 1008901980485435416) (lf 121508719763613) (lf 121508719763613)) (node (lf 40136939708425) (lf 112158508220492) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443662515) (lf 972888576092618760) (lf 16443662515) (lf 16443662515)) (node (lf 878304191582781456) (lf 7969939293626715226162) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 10000375941) (lf 107214061568046) (lf 120960372670546) (lf 10000375941)) (node (lf 7315365925) (lf 837755297430192156) (lf 7315365925) (lf 7315365925)) (node (lf 64327135158341) (lf 108858027065380) (lf 64327135158341) (lf 64327135158341)) (node (lf 8657969217) (lf 81367618846740) (lf 8657969217) (lf 8657969217))) (node (node (lf 11745222791) (lf 119859854393416) (lf 11745222791) (lf 11745222791)) (node (lf 134153036538004) (lf 864790089333997620) (lf 134153036538004) (lf 134153036538004)) (node (lf 68725987057755) (lf 990899682979577924) (lf 68725987057755) (lf 68725987057755)) (node (lf 3424567) (lf 311332) (lf 3424567) (lf 3424567))) (node (node (lf 48929945346057) (lf 6641611572038928285712) (lf 48929945346057) (lf 48929945346057)) (node (lf 105565801316508) (lf 102262903570490) (lf 105565801316508) (lf 105565801316508)) (node (lf 6778560549) (lf 103358119837704) (lf 6778560549) (lf 6778560549)) (node (lf 3473761) (lf 15838576678) (lf 3473761) (lf 3473761))) (node (node (lf 516119) (lf 100063074762776) (lf 516119) (lf 516119)) (node (lf 113813212455051) (lf 119854284357716) (lf 113813212455051) (lf 113813212455051)) (node (lf 2023543) (lf 666609714423037964) (lf 2023543) (lf 2023543)) (node (lf 89619862355984) (lf 945864778902454328) (lf 89619862355984) (lf 89619862355984)))) (node (node (node (lf 40133852274697) (lf 98966986260532) (lf 9003074076237361938520) (lf 40133852274697)) (node (lf 1433745) (lf 918820091528314908) (lf 1433745) (lf 1433745)) (node (lf 65426915254343) (lf 12819185706) (lf 65426915254343) (lf 65426915254343)) (node (lf 3293449) (lf 93468420816916) (lf 3293449) (lf 3293449))) (node (node (lf 5570207763) (lf 113262784905294) (lf 5570207763) (lf 5570207763)) (node (lf 1405158271937331252) (lf 8265060178308352278580) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 105181121531399715726983244) (lf 14093639762) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3522881) (lf 1098976173398310948) (lf 3522881) (lf 3522881))) (node (node (lf 6107144219) (lf 837748701165731856) (lf 6107144219) (lf 6107144219)) (node (lf 17248559293) (lf 8265105220901695832128) (lf 17248559293) (lf 17248559293)) (node (lf 1941613) (lf 11408850952) (lf 1941613) (lf 1941613)) (node (lf 3178869) (lf 7305757423382114566186) (lf 3178869) (lf 3178869))) (node (node (lf 1826959) (lf 105561438289944) (lf 1826959) (lf 1826959)) (node (lf 59928551661581) (lf 107758515421192) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753999134936) (lf 846753699786440716) (lf 140753999134936) (lf 140753999134936)) (node (lf 123158389325848) (lf 7969876248729490063420) (lf 123158389325848) (lf 123158389325848))))) (node (node (node (node (lf 90119) (lf 963877533110681628) (lf 120959433146436) (lf 90119)) (node (lf 303139) (lf 7516880920) (lf 303139) (lf 303139)) (node (lf 12322920488879339945998) (lf 1004418175020449804) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 114852675792889672121417788) (lf 882782497342423052) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946296333) (lf 918836589504331834) (lf 1946296333) (lf 1946296333)) (node (lf 8929061901273685835922) (lf 810743598760230958) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348809) (lf 122608163455032) (lf 53332287348809) (lf 53332287348809)) (node (lf 3375389) (lf 107762072190996) (lf 3375389) (lf 3375389))) (node (node (lf 83418980732527781374738436) (lf 123158389456992) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1548349) (lf 864791189650931766) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1099000918718709842) (lf 1843297) (lf 1843297)) (node (lf 3457359) (lf 14093533220) (lf 3457359) (lf 3457359))) (node (node (lf 85837127663781805736280076) (lf 85766739034136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13222035588) (lf 117656066375752) (lf 13222035588) (lf 13222035588)) (node (lf 1657395039200723052) (lf 909834881834975240) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 10939662403) (lf 11945836594) (lf 10939662403) (lf 10939662403)))) (node (node (node (lf 1597587) (lf 107214061240366) (lf 120959567364166) (lf 1597587)) (node (lf 837765199679471754) (lf 6715425576528734748700) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1089990970954113218) (lf 1004421474092253204) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2056431) (lf 111060070252556) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 963877535526600768) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 7084369478396991160372) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357895706) (lf 12819333180) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162407) (lf 7969939277134040809492) (lf 3162407) (lf 3162407))) (node (node (lf 5838675991) (lf 981863889643962384) (lf 5838675991) (lf 5838675991)) (node (lf 8389107765) (lf 100063880544310) (lf 8389107765) (lf 8389107765)) (node (lf 106994141370981130044981282) (lf 846758097832804360) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473755) (lf 129749620293670) (lf 3473755) (lf 3473755))) (node (node (lf 121508719730829) (lf 98960878764056) (lf 121508719730829) (lf 121508719730829)) (node (lf 1477229061188648968) (lf 1008918475039309900) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16846315699) (lf 14764703752) (lf 16846315699) (lf 16846315699)) (node (lf 918823943845543952) (lf 972880879511109688) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 1105927) (lf 837768497676632116) (lf 129756868477016) (lf 1105927)) (node (lf 1351139265865924620) (lf 7527136358968959959068) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 64327672078421) (lf 1826852) (lf 64327672078421) (lf 64327672078421)) (node (lf 17248821441) (lf 972858889278357524) (lf 17248821441) (lf 17248821441))) (node (node (lf 1187857) (lf 8322089027) (lf 1187857) (lf 1187857)) (node (lf 65424633258023) (lf 7896071253637961613364) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605901) (lf 1099000917779185732) (lf 68725718605901) (lf 68725718605901)) (node (lf 3277113) (lf 846770192460890148) (lf 3277113) (lf 3277113))) (node (node (lf 48932092846101) (lf 6862999522521609830416) (lf 48932092846101) (lf 48932092846101)) (node (lf 516143) (lf 1008911876090298432) (lf 516143) (lf 516143)) (node (lf 7315742795) (lf 115454224138248) (lf 7315742795) (lf 7315742795)) (node (lf 3162467) (lf 801734195918815274) (lf 3162467) (lf 3162467))) (node (node (lf 1319063) (lf 102260219002904) (lf 1319063) (lf 1319063)) (node (lf 8634004080183119200394) (lf 8322416724) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023639) (lf 76968364376076) (lf 2023639) (lf 2023639)) (node (lf 95668450738200) (lf 14496235576) (lf 95668450738200) (lf 95668450738200)))) (node (node (node (lf 9740205143287027277828) (lf 864791194952532022) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 32439284441139) (lf 918820094212669468) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215052822) (lf 1062972119015325738) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3375377) (lf 801722101290909716) (lf 3375377) (lf 3375377))) (node (node (lf 14161191059) (lf 7516880931) (lf 14161191059) (lf 14161191059)) (node (lf 33539064487979) (lf 8043708256622689763380) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890977949) (lf 14967046232) (lf 123709890977949) (lf 123709890977949)) (node (lf 3260741) (lf 118753161838628) (lf 3260741) (lf 3260741))) (node (node (lf 10537361555) (lf 79170474934288) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 1008911877969543232) (lf 581699) (lf 581699)) (node (lf 8389501005) (lf 11945787400) (lf 8389501005) (lf 8389501005)) (node (lf 3252619) (lf 8707709972986590625834) (lf 3252619) (lf 3252619))) (node (node (lf 2214830097) (lf 123151745351704) (lf 2214830097) (lf 2214830097)) (node (lf 130305886871749) (lf 115461539381256) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255135803) (lf 6567806579146423091212) (lf 8255135803) (lf 8255135803)) (node (lf 13087244312) (lf 118759872987196) (lf 13087244312) (lf 13087244312))))) (node (node (node (node (lf 1106053) (lf 1008913529384468508) (lf 8117513256112264724548) (lf 1106053)) (node (lf 1466531) (lf 117656066375704) (lf 1466531) (lf 1466531)) (node (lf 1071978770998051014) (lf 122605478903828) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1056887) (lf 1062926485121597452) (lf 1056887) (lf 1056887))) (node (node (lf 5167620109) (lf 963877535123947578) (lf 5167620109) (lf 5167620109)) (node (lf 31339638579221) (lf 95663149350958) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287332377) (lf 1826872) (lf 53332287332377) (lf 53332287332377)) (node (lf 3490077) (lf 8707745989688981749780) (lf 3490077) (lf 3490077))) (node (node (lf 83418980840616371656237060) (lf 13087244400) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4094124085) (lf 100063074910262) (lf 4094124085) (lf 4094124085)) (node (lf 12987084341976450695200) (lf 666609712007053320) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195219) (lf 16375513124) (lf 3195219) (lf 3195219))) (node (node (lf 103914386186389) (lf 85769423388696) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217821735768226848834) (lf 123152819290184) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 202318730371180) (lf 990899676335603720) (lf 202318730371180) (lf 202318730371180)) (node (lf 878287698908119056) (lf 103366038880306) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 2483101701) (lf 95668451049518) (lf 9003074066341757288518) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 7600869292068403839004) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 1098983322371915796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023647) (lf 118756651761676) (lf 2023647) (lf 2023647))) (node (node (lf 3154239495) (lf 1008913531800387648) (lf 3154239495) (lf 3154239495)) (node (lf 64324987297813) (lf 819754095744565300) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675210) (lf 1098983325056270396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326247) (lf 8117540251321749930004) (lf 3326247) (lf 3326247))) (node (node (lf 12282159251) (lf 6641530507245635469328) (lf 12282159251) (lf 12282159251)) (node (lf 106115557187741) (lf 102260219117626) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990851) (lf 945837291111350280) (lf 1990851) (lf 1990851)) (node (lf 3195229) (lf 1062952873400696870) (lf 3195229) (lf 3195229))) (node (node (lf 8117414157133615939724) (lf 963869282075574296) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 50033081278475) (lf 113258019848270) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727329169461) (lf 990907372917112840) (lf 68727329169461) (lf 68727329169461)) (node (lf 107212048072720) (lf 891820483057057848) (lf 107212048072720) (lf 107212048072720)))) (node (node (node (lf 2617434119) (lf 927848737702264884) (lf 134156257230956) (lf 2617434119)) (node (lf 61026049810471) (lf 918820090991411228) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327403610133) (lf 129757338239012) (lf 64327403610133) (lf 64327403610133)) (node (lf 3219847) (lf 882786895388786708) (lf 3219847) (lf 3219847))) (node (node (lf 1224996691971784716) (lf 113262784577614) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 104465887019158) (lf 864790092823658548) (lf 104465887019158) (lf 104465887019158)) (node (lf 68725987057749) (lf 1062972120894373958) (lf 68725987057749) (lf 68725987057749)) (node (lf 3440955) (lf 945849385739436068) (lf 3440955) (lf 3440955))) (node (node (lf 84628054144109948558278664) (lf 7600869285471334072336) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564847) (lf 8265060184905422045248) (lf 1564847) (lf 1564847)) (node (lf 15906726091) (lf 93461307244552) (lf 15906726091) (lf 15906726091)) (node (lf 3285391) (lf 97867943788586) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 105557948629016) (lf 1269911) (lf 1269911)) (node (lf 51132458688581) (lf 1008923972597448790) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577650871) (lf 846753699786424332) (lf 16577650871) (lf 16577650871)) (node (lf 107214866432024) (lf 990907372917112888) (lf 107214866432024) (lf 107214866432024)))) (node (node (node (lf 9597722763) (lf 107214598209590) (lf 9597722763) (lf 9597722763)) (node (lf 102816619602099) (lf 85770229153820) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441649815) (lf 860290894866645042) (lf 119311441649815) (lf 119311441649815)) (node (lf 3490065) (lf 7748434233061047418900) (lf 3490065) (lf 3490065))) (node (node (lf 14161240211) (lf 10939760724) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 1008905279020630068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123160135155868) (lf 15838576703) (lf 123160135155868) (lf 123160135155868)) (node (lf 3211591) (lf 12616957988) (lf 3211591) (lf 3211591))) (node (node (lf 14698111123) (lf 79173159288848) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 1008918473160097864) (lf 1630403) (lf 1630403)) (node (lf 15906717900) (lf 107756703383560) (lf 15906717900) (lf 15906717900)) (node (lf 3375485) (lf 7748524317148222898218) (lf 3375485) (lf 3375485))) (node (node (lf 4362346521) (lf 963882476215304216) (lf 4362346521) (lf 4362346521)) (node (lf 130305886871693) (lf 122604942049292) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250171) (lf 7305676342096147333132) (lf 16846250171) (lf 16846250171)) (node (lf 878300893853155356) (lf 8707809062073997606972) (lf 878300893853155356) (lf 878300893853155356))))) (node (node (node (node (lf 1597573) (lf 810743601377476654) (lf 8707836088069808390212) (lf 1597573)) (node (lf 10847144912192639614982) (lf 123152819290136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8781650092016033906830) (lf 882810540257738772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974959) (lf 8707709956493916209164) (lf 974959) (lf 974959))) (node (node (lf 86321394720901) (lf 107214866874426) (lf 86321394720901) (lf 86321394720901)) (node (lf 29140480991253) (lf 918829987132964910) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691792317210438565912) (lf 120959097602104) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3473695) (lf 8707754996888236507156) (lf 3473695) (lf 3473695))) (node (node (lf 85771907383428) (lf 819734300642705424) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860061) (lf 918834387863830582) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397716005191840) (lf 801717702841434120) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424599) (lf 1062970465587003428) (lf 3424599) (lf 3424599))) (node (node (lf 88521223348365) (lf 864786790262095896) (lf 88521223348365) (lf 88521223348365)) (node (lf 117661570228418) (lf 963882476215369804) (lf 117661570228418) (lf 117661570228418)) (node (lf 7852679219) (lf 945864778902454280) (lf 7852679219) (lf 7852679219)) (node (lf 878300893047848976) (lf 107764085456946) (lf 878300893047848976) (lf 878300893047848976)))) (node (node (node (lf 4630618117) (lf 981891932828155950) (lf 8707836091368343273546) (lf 4630618117)) (node (lf 4093992973) (lf 810733702350274588) (lf 4093992973) (lf 4093992973)) (node (lf 48933972369429) (lf 12818251812) (lf 48933972369429) (lf 48933972369429)) (node (lf 8658067569) (lf 8707836057283482812428) (lf 8658067569) (lf 8658067569))) (node (node (lf 11745239183) (lf 107215269625920) (lf 11745239183) (lf 11745239183)) (node (lf 134702859460757) (lf 837768492375031860) (lf 134702859460757) (lf 134702859460757)) (node (lf 9224371956382669815962) (lf 14966882372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506479) (lf 9003001981259928535060) (lf 3506479) (lf 3506479))) (node (node (lf 14429905047) (lf 702640712344371216) (lf 14429905047) (lf 14429905047)) (node (lf 105565801365684) (lf 918836584202731578) (lf 105565801365684) (lf 105565801365684)) (node (lf 7315693637) (lf 1098959680723648520) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 13288128550) (lf 3318163) (lf 3318163))) (node (node (lf 270351) (lf 98964368424984) (lf 270351) (lf 270351)) (node (lf 99740291233316286277107722) (lf 1008923970718318676) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 112434676543674628493180980) (lf 1098997064119549960) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 1008895936393117712) (lf 990899676335603768) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 13745036271623) (lf 1008905283517022260) (lf 9003002015344788996178) (lf 13745036271623)) (node (lf 16040452267) (lf 1008892084880998428) (lf 16040452267) (lf 16040452267)) (node (lf 64327135043605) (lf 105014769418282) (lf 64327135043605) (lf 64327135043605)) (node (lf 3350935) (lf 1098959680723795988) (lf 3350935) (lf 3350935))) (node (node (lf 10805715085) (lf 1008919579315667022) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558581) (lf 1008905279020531764) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057693) (lf 1004418179181199434) (lf 68725987057693) (lf 68725987057693)) (node (lf 3408193) (lf 97860293378084) (lf 3408193) (lf 3408193))) (node (node (lf 1269787) (lf 810727106085814288) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 981890277923520576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250187) (lf 134148203528200) (lf 16846250187) (lf 16846250187)) (node (lf 3457393) (lf 11408965674) (lf 3457393) (lf 3457393))) (node (node (lf 1237135) (lf 963875879145439256) (lf 1237135) (lf 1237135)) (node (lf 51132458688525) (lf 123153624727648) (lf 51132458688525) (lf 51132458688525)) (node (lf 2105589) (lf 972854491231846412) (lf 2105589) (lf 2105589)) (node (lf 13086916632) (lf 1098999263142838328) (lf 13086916632) (lf 13086916632)))) (node (node (node (lf 11476787339) (lf 1008913531129298998) (lf 11476787339) (lf 11476787339)) (node (lf 133603213615283) (lf 1008892085954936860) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191327264458147414166) (lf 12819251250) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227925) (lf 846758097833099284) (lf 3227925) (lf 3227925))) (node (node (lf 46730922074131) (lf 117660831416406) (lf 46730922074131) (lf 46730922074131)) (node (lf 103916399583387) (lf 8265123228703135580212) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 16376127604) (lf 794719) (lf 794719)) (node (lf 3457353) (lf 1098981670956531748) (lf 3457353) (lf 3457353))) (node (node (lf 8043618171440365453450) (lf 79172354080784) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 46734412161093) (lf 113258019799112) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584210991) (lf 118753161838600) (lf 7584210991) (lf 7584210991)) (node (lf 3506557) (lf 115460130095146) (lf 3506557) (lf 3506557))) (node (node (lf 6510092321) (lf 112158508154904) (lf 6510092321) (lf 6510092321)) (node (lf 130306960629901) (lf 860290892316508172) (lf 130306960629901) (lf 130306960629901)) (node (lf 70926889558109) (lf 9002776796880513089548) (lf 70926889558109) (lf 70926889558109)) (node (lf 864780749122306076) (lf 9003074060844199149628) (lf 864780749122306076) (lf 864780749122306076)))))) (node (node (node (node (node (lf 90117) (lf 927848736091652124) (lf 8707773037675025088580) (lf 90117)) (node (lf 15100813457) (lf 117653516222488) (lf 15100813457) (lf 15100813457)) (node (lf 8707854107422429315212) (lf 9396019212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 114852675792889672658419804) (lf 8707664920497642422284) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1140957195) (lf 864793393975787578) (lf 1140957195) (lf 1140957195)) (node (lf 8929061901273753084066) (lf 810743596075876398) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332287348821) (lf 1062954527366152242) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408153) (lf 103364025614356) (lf 3408153) (lf 3408153))) (node (node (lf 29139004465157) (lf 119857707188314) (lf 29139004465157) (lf 29139004465157)) (node (lf 9224227824150620029082) (lf 98964368916532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 1062964973599031378) (lf 1827035) (lf 1827035)) (node (lf 3490125) (lf 1062958370958917668) (lf 3490125) (lf 3490125))) (node (node (lf 85835946946058649289785356) (lf 783712100156669976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 97926681115943859833552900) (lf 8322187336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040714415) (lf 972880879511109640) (lf 16040714415) (lf 16040714415)) (node (lf 3539327) (lf 8707836073776157229098) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1335435) (lf 878304193596047406) (lf 111063962566726) (lf 1335435)) (node (lf 102816082649227) (lf 7527055294175667142684) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 14966489108) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2105567) (lf 8707745985290935238668) (lf 2105567) (lf 2105567))) (node (node (lf 918820095555379338) (lf 927847087293972544) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 64325524332597) (lf 95665028497454) (lf 64325524332597) (lf 64325524332597)) (node (lf 67626206978123) (lf 1004410481660166204) (lf 67626206978123) (lf 67626206978123)) (node (lf 3260709) (lf 120956211920916) (lf 3260709) (lf 3260709))) (node (node (lf 1237015) (lf 927820693310210064) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 8265123229802647207990) (lf 8389140541) (lf 8389140541)) (node (lf 942181) (lf 81366276538376) (lf 942181) (lf 942181)) (node (lf 3277145) (lf 1062942977795899430) (lf 3277145) (lf 3277145))) (node (node (lf 103914386137229) (lf 95665028186136) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166964745) (lf 8265123241897275113548) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577880275) (lf 990902974870536200) (lf 16577880275) (lf 16577880275)) (node (lf 864780748316999696) (lf 9002956961756329164850) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 13221601413) (lf 95668451377198) (lf 129756465823826) (lf 13221601413)) (node (lf 7315169293) (lf 7527109337371195686940) (lf 7315169293) (lf 7315169293)) (node (lf 46734814781461) (lf 122609103093796) (lf 46734814781461) (lf 46734814781461)) (node (lf 8657838145) (lf 846758097832935444) (lf 8657838145) (lf 8657838145))) (node (node (lf 13892706439) (lf 123158389325896) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 7527136372163099492404) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 1062957277017636932) (lf 53332555816989) (lf 53332555816989)) (node (lf 3506487) (lf 129749620146212) (lf 3506487) (lf 3506487))) (node (node (lf 31338296188949) (lf 783705504831881232) (lf 31338296188949) (lf 31338296188949)) (node (lf 532543) (lf 981886981670387770) (lf 532543) (lf 532543)) (node (lf 7449927719) (lf 107756703219720) (lf 7449927719) (lf 7449927719)) (node (lf 3490145) (lf 16375513126) (lf 3490145) (lf 3490145))) (node (node (lf 516111) (lf 100063880069144) (lf 516111) (lf 516111)) (node (lf 129207314784459) (lf 119855089664084) (lf 129207314784459) (lf 129207314784459)) (node (lf 7986798679) (lf 81373255860236) (lf 7986798679) (lf 7986798679)) (node (lf 107212048400400) (lf 972886377069330488) (lf 107212048400400) (lf 107212048400400)))) (node (node (node (lf 9739988966106397196292) (lf 107214464319540) (lf 9003074078436385194076) (lf 9739988966106397196292)) (node (lf 1581201) (lf 7896125283639350624284) (lf 1581201) (lf 1581201)) (node (lf 48934106488855) (lf 11409285162) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 8117333085738890510356) (lf 3326217) (lf 3326217))) (node (node (lf 10134659219) (lf 117660831105108) (lf 10134659219) (lf 10134659219)) (node (lf 1405154423445291032) (lf 918833287546896436) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 105180088500219139439820828) (lf 14966997074) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3547567) (lf 103358120001572) (lf 3547567) (lf 3547567))) (node (node (lf 3959644179) (lf 837748703850086416) (lf 3959644179) (lf 3959644179)) (node (lf 1153027620231151776) (lf 8265123235300205346880) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 68727060930637) (lf 1062942977795899400) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277173) (lf 103365502009386) (lf 3277173) (lf 3277173))) (node (node (lf 8191210140627507527822) (lf 113254932742168) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59929625468941) (lf 1564680) (lf 59929625468941) (lf 59929625468941)) (node (lf 2056315) (lf 882782497342275596) (lf 2056315) (lf 2056315)) (node (lf 10939662360) (lf 8707746011679214305340) (lf 10939662360) (lf 10939662360))))) (node (node (node (node (lf 155655) (lf 981874339434151964) (lf 129755526299716) (lf 155655)) (node (lf 319523) (lf 8322187288) (lf 319523) (lf 319523)) (node (lf 12322920488879339913230) (lf 1062954524816015372) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 114852565098911132447113276) (lf 9395699724) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 42333143965709) (lf 927843788759089210) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 819750795330633774) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 107764957872184) (lf 53332287348761) (lf 53332287348761)) (node (lf 3391773) (lf 7748515297854340235284) (lf 3391773) (lf 3391773))) (node (node (lf 83418980840616371656237074) (lf 123156242071648) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362575931) (lf 8265006136212335362102) (lf 4362575931) (lf 4362575931)) (node (lf 12987084341976450695256) (lf 990910678095855704) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3490127) (lf 14496235556) (lf 3490127) (lf 3490127))) (node (node (lf 85837127663780156267462668) (lf 918820090991050776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 112163408068740) (lf 1008926169741606984) (lf 112163408068740) (lf 112163408068740)) (node (lf 202317723713644) (lf 13153894408) (lf 202317723713644) (lf 202317723713644)) (node (lf 89619861536784) (lf 972875381952938034) (lf 89619861536784) (lf 89619861536784)))) (node (node (node (lf 7158066364012550996100) (lf 918829992434565166) (lf 129755660517446) (lf 7158066364012550996100)) (node (lf 1053944579064422562) (lf 7084360458003596869660) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 981902380672499858) (lf 990896931314827284) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056415) (lf 8117477196528920117260) (lf 2056415) (lf 2056415))) (node (node (lf 1140973579) (lf 981890282822516800) (lf 1140973579) (lf 1140973579)) (node (lf 33538661720085) (lf 819754093060210740) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733439179) (lf 12617244732) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211559) (lf 8117513229723985657876) (lf 3211559) (lf 3211559))) (node (node (lf 5838659603) (lf 1008885487810838544) (lf 5838659603) (lf 5838659603)) (node (lf 68723570810909) (lf 864793387868880954) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990891) (lf 882786895388639240) (lf 1990891) (lf 1990891)) (node (lf 3490139) (lf 12616957990) (lf 3490139) (lf 3490139))) (node (node (lf 6936696433977169445004) (lf 918833285130780696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663051) (lf 981897974504915022) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 15838576648) (lf 16309182643) (lf 16309182643)) (node (lf 927831143100301328) (lf 990895278289027128) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 1006706695) (lf 878304193998700596) (lf 134154915053656) (lf 1006706695)) (node (lf 1351139265865875468) (lf 8043645193033766928412) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 51133264076821) (lf 122609640030244) (lf 51133264076821) (lf 51133264076821)) (node (lf 3162371) (lf 990873288056274964) (lf 3162371) (lf 3162371))) (node (node (lf 9346855575561) (lf 13087244360) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 8043645206227906461748) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398229021) (lf 13289119814) (lf 51133398229021) (lf 51133398229021)) (node (lf 3309881) (lf 882798990016725028) (lf 3309881) (lf 3309881))) (node (node (lf 31338296188937) (lf 7084360451406527102992) (lf 31338296188937) (lf 31338296188937)) (node (lf 1581247) (lf 105560633049152) (lf 1581247) (lf 1581247)) (node (lf 7181262891) (lf 118753161674760) (lf 7181262891) (lf 7181262891)) (node (lf 3195235) (lf 6936777505910978658346) (lf 3195235) (lf 3195235))) (node (node (lf 1319055) (lf 1008908577555300376) (lf 1319055) (lf 1319055)) (node (lf 8634058123378647646346) (lf 8265123247394833252438) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023607) (lf 765688905285795852) (lf 2023607) (lf 2023607)) (node (lf 107214061027352) (lf 14764703800) (lf 107214061027352) (lf 107214061027352)))) (node (node (node (lf 2885787659) (lf 878307492667850806) (lf 2885787659) (lf 2885787659)) (node (lf 32439150206995) (lf 981870486714220572) (lf 32439150206995) (lf 32439150206995)) (node (lf 119311441748167) (lf 1098983323848310826) (lf 119311441748167) (lf 119311441748167)) (node (lf 3408145) (lf 6936777493816350752788) (lf 3408145) (lf 3408145))) (node (node (lf 12013723795) (lf 10939662420) (lf 12013723795) (lf 12013723795)) (node (lf 94902964506261946789871642) (lf 927840486801653812) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510733389981) (lf 14765514844) (lf 121510733389981) (lf 121510733389981)) (node (lf 3293509) (lf 129749620293668) (lf 3293509) (lf 3293509))) (node (node (lf 10537361547) (lf 981863889644355600) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 105561438683200) (lf 614467) (lf 614467)) (node (lf 15906717900) (lf 972875381952888840) (lf 15906717900) (lf 15906717900)) (node (lf 3449251) (lf 7305793452179133595690) (lf 3449251) (lf 3449251))) (node (node (lf 4362346525) (lf 7516782616) (lf 4362346525) (lf 4362346525)) (node (lf 112713566560397) (lf 134153237331976) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846315739) (lf 765688906225369100) (lf 16846315739) (lf 16846315739)) (node (lf 783715955829489692) (lf 120958896275516) (lf 783715955829489692) (lf 783715955829489692))))) (node (node (node (node (lf 1138821) (lf 89620667564060) (lf 8707809066472044118084) (lf 1138821)) (node (lf 10773348927598900822020) (lf 1008926169741606936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 999912930287337614) (lf 860280997248581652) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1056879) (lf 1098955282677432332) (lf 1056879) (lf 1056879))) (node (node (lf 81000833945388945089052676) (lf 981886984287633466) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325255864371) (lf 1008901980485648430) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972287513) (lf 122609640030264) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522845) (lf 9002893894868871446548) (lf 3522845) (lf 3522845))) (node (node (lf 99516339626131) (lf 702640708586242064) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723570860085) (lf 100063880216630) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450662432) (lf 76968229961736) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3227987) (lf 1062964968028782628) (lf 3227987) (lf 3227987))) (node (node (lf 121506572230805) (lf 85770228695064) (lf 121506572230805) (lf 121506572230805)) (node (lf 98530627489893313900199942) (lf 123153624596552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990771) (lf 1062957271447273480) (lf 1990771) (lf 1990771)) (node (lf 783715955024183312) (lf 8117414167024857743410) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 4630585349) (lf 107214061338670) (lf 118760812511306) (lf 4630585349)) (node (lf 4093992997) (lf 810733700471226396) (lf 4093992997) (lf 4093992997)) (node (lf 51133264076883) (lf 1099000914557960212) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023615) (lf 120955675049996) (lf 2023615) (lf 2023615))) (node (node (lf 5301985295) (lf 105564055928896) (lf 5301985295) (lf 5301985295)) (node (lf 103915996995733) (lf 7084387492795500675124) (lf 103915996995733) (lf 103915996995733)) (node (lf 8191345281055680184474) (lf 1099000917242314812) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3391789) (lf 8707836061681529323540) (lf 3391789) (lf 3391789))) (node (node (lf 14429642899) (lf 7084252365015470014480) (lf 14429642899) (lf 14429642899)) (node (lf 103916399665309) (lf 1008908577555415098) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990819) (lf 972858889278226440) (lf 1990819) (lf 1990819)) (node (lf 3244381) (lf 13153894438) (lf 3244381) (lf 3244381))) (node (node (lf 8117414155484147122316) (lf 981883680853491736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99740291233317385855918146) (lf 8265123242996786741326) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13724936101522781798452) (lf 1062964968028782600) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 963877532305375248) (lf 13153894456) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 4765048839) (lf 963877534721294388) (lf 8117540285406610391122) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 927827290380369948) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045637) (lf 134155384815652) (lf 64327672045637) (lf 64327672045637)) (node (lf 3227907) (lf 9932423188) (lf 3227907) (lf 3227907))) (node (node (lf 1224996691971784712) (lf 963883583041880142) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135252682399922) (lf 927840484519903284) (lf 135252682399922) (lf 135252682399922)) (node (lf 53332555767837) (lf 13557555274) (lf 53332555767837) (lf 53332555767837)) (node (lf 3506491) (lf 972870983906312228) (lf 3506491) (lf 3506491))) (node (node (lf 84628054252200188107210772) (lf 810727103401459728) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1581121) (lf 918839884616663104) (lf 1581121) (lf 1581121)) (node (lf 15906726059) (lf 107756703236104) (lf 15906726059) (lf 15906726059)) (node (lf 3375473) (lf 8707664936990316838954) (lf 3375473) (lf 3375473))) (node (node (lf 1269903) (lf 918839882200645656) (lf 1269903) (lf 1269903)) (node (lf 59928551710789) (lf 1008926170815397978) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023669) (lf 882782497342259212) (lf 2023669) (lf 2023669)) (node (lf 107215269134360) (lf 1062964968028782648) (lf 107215269134360) (lf 107215269134360)))) (node (node (node (lf 10403029131) (lf 963870386754863158) (lf 10403029131) (lf 10403029131)) (node (lf 100617462112403) (lf 8265123215508996046876) (lf 100617462112403) (lf 100617462112403)) (node (lf 118211661586583) (lf 1004406082942500914) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522833) (lf 7969795161945964691476) (lf 3522833) (lf 3522833))) (node (node (lf 14161436819) (lf 13087244372) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648939) (lf 98963563380788) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510666272924) (lf 15839256684) (lf 121510666272924) (lf 121510666272924)) (node (lf 3227975) (lf 972880879511109668) (lf 3227975) (lf 3227975))) (node (node (lf 12550627467) (lf 918813494458548240) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 112157702848584) (lf 1663171) (lf 1663171)) (node (lf 1941708) (lf 108856349229064) (lf 1941708) (lf 1941708)) (node (lf 3391869) (lf 8707755008982864412714) (lf 3391869) (lf 3391869))) (node (node (lf 6509830169) (lf 981896874993221656) (lf 6509830169) (lf 6509830169)) (node (lf 130306960629957) (lf 1004396184787566604) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846119099) (lf 93467883945996) (lf 16846119099) (lf 16846119099)) (node (lf 878301993364799516) (lf 8707836083671761879100) (lf 878301993364799516) (lf 878301993364799516))))) (node (node (node (node (lf 1138823) (lf 878300895061114926) (lf 9002983993249698086980) (lf 1138823)) (node (lf 1400875) (lf 123153624596504) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1004410478975811604) (lf 1728595) (lf 1728595)) (node (lf 115457138689183988937637950) (lf 9002857861673805905932) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 112710479126669) (lf 102265521143866) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412517) (lf 927837186387722286) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101272279) (lf 129755190755384) (lf 15101272279) (lf 15101272279)) (node (lf 3490079) (lf 111060607123476) (lf 3490079) (lf 3490079))) (node (node (lf 98966516703378) (lf 837748699420622864) (lf 98966516703378) (lf 98966516703378)) (node (lf 4362575925) (lf 981884780365381686) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564941984) (lf 846753699786227720) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473751) (lf 1099008059235991588) (lf 3473751) (lf 3473751))) (node (node (lf 103914654638229) (lf 918829986595848216) (lf 103914654638229) (lf 103914654638229)) (node (lf 113263053914246) (lf 981896874993287244) (lf 113263053914246) (lf 113263053914246)) (node (lf 16577896691) (lf 1098987168514752520) (lf 16577896691) (lf 16577896691)) (node (lf 819744752043212816) (lf 118759201898546) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 2483200005) (lf 1008901984982138926) (lf 9002983996548232970314) (lf 2483200005)) (node (lf 7315365931) (lf 810733703155580956) (lf 7315365931) (lf 7315365931)) (node (lf 51132995625029) (lf 105015977410596) (lf 51132995625029) (lf 51132995625029)) (node (lf 8658067553) (lf 8707854071681992327180) (lf 8658067553) (lf 8658067553))) (node (node (lf 13892722831) (lf 113262784528456) (lf 13892722831) (lf 13892722831)) (node (lf 103366241173652) (lf 8264979113515059462196) (lf 103366241173652) (lf 103366241173652)) (node (lf 1810525) (lf 1004418178778546244) (lf 1810525) (lf 1810525)) (node (lf 3522863) (lf 9003074038853966594068) (lf 3522863) (lf 3522863))) (node (node (lf 963870385950048390) (lf 8043483056850111528976) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 864795044787683484) (lf 981886979388637242) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7315693605) (lf 2550431752) (lf 7315693605) (lf 7315693605)) (node (lf 3375457) (lf 14093533222) (lf 3375457) (lf 3375457))) (node (node (lf 221207) (lf 100060390408216) (lf 221207) (lf 221207)) (node (lf 99740291233317385788735498) (lf 117655261069396) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13724936101521842143284) (lf 1062970465587003400) (lf 13724936101521842143284) (lf 13724936101521842143284)) (node (lf 1008913528579162128) (lf 1062957271447273528) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 40133852209159) (lf 1008913530995081268) (lf 9003074072938827055186) (lf 40133852209159)) (node (lf 131403384971407) (lf 85769423749148) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 882810541734133802) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 6567806583544469602324) (lf 3178761) (lf 3178761))) (node (node (lf 87970662170764) (lf 113260637323342) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339772813337) (lf 98963563282484) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718556749) (lf 1062972121162809418) (lf 68725718556749) (lf 68725718556749)) (node (lf 3440961) (lf 846774590507466788) (lf 3440961) (lf 3440961))) (node (node (lf 1946378259) (lf 819734301850910736) (lf 1946378259) (lf 1946378259)) (node (lf 11806492703664705601568) (lf 1008911876090396736) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250155) (lf 801734195516096520) (lf 16846250155) (lf 16846250155)) (node (lf 3482023) (lf 1062942977796014122) (lf 3482023) (lf 3482023))) (node (node (lf 1564823) (lf 981890277923356696) (lf 1564823) (lf 1564823)) (node (lf 59928551710733) (lf 105012755791880) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248985305) (lf 990868890009763852) (lf 17248985305) (lf 17248985305)) (node (lf 117658683621400) (lf 1099008059235991608) (lf 117658683621400) (lf 117658683621400)))) (node (node (node (lf 11476885643) (lf 100066497790006) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 1008892086760243228) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571222) (lf 11946156082) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277077) (lf 882786895388934164) (lf 3277077) (lf 3277077))) (node (node (lf 29139004465171) (lf 1008926174237950042) (lf 29139004465171) (lf 29139004465171)) (node (lf 138001394393259) (lf 981883682330198068) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 16375513183) (lf 778331) (lf 778331)) (node (lf 3162443) (lf 13153894436) (lf 3162443) (lf 3162443))) (node (node (lf 1286173) (lf 79173159387152) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 117653516222536) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449960527) (lf 134148203675656) (lf 7449960527) (lf 7449960527)) (node (lf 3539325) (lf 118758665027626) (lf 3539325) (lf 3539325))) (node (node (lf 10805813393) (lf 113255335444504) (lf 10805813393) (lf 10805813393)) (node (lf 1062970472097464516) (lf 882810539720867852) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727329366109) (lf 801717703244398604) (lf 68727329366109) (lf 68727329366109)) (node (lf 878307490923020316) (lf 108864805060676) (lf 878307490923020316) (lf 878307490923020316)))))) (node (node (node (node (node (lf 155653) (lf 89620667334684) (lf 115461874925636) (lf 155653)) (node (lf 15101075617) (lf 119852807913496) (lf 15101075617) (lf 15101075617)) (node (lf 1062970472097415308) (lf 14966423564) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 114852675792889672658419772) (lf 9002812825677532119052) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 42333143932939) (lf 878307492936286266) (lf 42333143932939) (lf 42333143932939)) (node (lf 8929043885775664726162) (lf 8264952088618760306734) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106603593) (lf 1062972119552196658) (lf 48934106603593) (lf 48934106603593)) (node (lf 3424537) (lf 7969840197942238478356) (lf 3424537) (lf 3424537))) (node (node (lf 46732801187861) (lf 119859854671962) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150619963546) (lf 837769591886659638) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 1062972121699680338) (lf 1827031) (lf 1827031)) (node (lf 3359055) (lf 1098987168514752548) (lf 3359055) (lf 3359055))) (node (node (lf 85837127537679366701088780) (lf 810733698323546136) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13691822274) (lf 1008923970718318664) (lf 13691822274) (lf 13691822274)) (node (lf 131407344681134) (lf 1062952873400696840) (lf 131407344681134) (lf 131407344681134)) (node (lf 95668450910254) (lf 8707854088174666743850) (lf 95668450910254) (lf 95668450910254)))) (node (node (node (lf 1597579) (lf 864786796906020910) (lf 115462009143366) (lf 1597579)) (node (lf 129205167055019) (lf 7600842270470639566876) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361377491) (lf 1004418175557320724) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105535) (lf 108861046964236) (lf 2105535) (lf 2105535))) (node (node (lf 918820095354028164) (lf 927848738507571264) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339638464533) (lf 95665833803822) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398212635) (lf 891816086688284732) (lf 51133398212635) (lf 51133398212635)) (node (lf 3309861) (lf 129752305074196) (lf 3309861) (lf 3309861))) (node (node (lf 1677910023) (lf 79170474541072) (lf 1677910023) (lf 1677910023)) (node (lf 68723839311901) (lf 1008906379606097974) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 765693303332175880) (lf 942183) (lf 942183)) (node (lf 3293529) (lf 103358120001574) (lf 3293529) (lf 3293529))) (node (node (lf 121506572181645) (lf 95665833492504) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166948361) (lf 981896877275037772) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577880243) (lf 14093533192) (lf 16577880243) (lf 16577880243)) (node (lf 878307490117713936) (lf 882808885621522488) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 13221666949) (lf 107214061666350) (lf 134154512400466) (lf 13221666949)) (node (lf 7315365901) (lf 837755298235498524) (lf 7315365901) (lf 7315365901)) (node (lf 64327135158293) (lf 1564708) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105569) (lf 882786895388770324) (lf 2105569) (lf 2105569))) (node (node (lf 13892968591) (lf 10939662408) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 7600923348458071916596) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605909) (lf 1062972120760156228) (lf 68725718605909) (lf 68725718605909)) (node (lf 3178809) (lf 801734195516096548) (lf 3178809) (lf 3178809))) (node (node (lf 31337759285257) (lf 783705505637187600) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 918839882200711232) (lf 516155) (lf 516155)) (node (lf 7986798631) (lf 108856349065224) (lf 7986798631) (lf 7986798631)) (node (lf 3514795) (lf 1098993765584617510) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614215221262) (lf 864793387331960856) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478226456770) (lf 123152819290196) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7986667575) (lf 7969660049559096819724) (lf 7986667575) (lf 7986667575)) (node (lf 89620666875928) (lf 13556596792) (lf 89620666875928) (lf 89620666875928)))) (node (node (node (lf 9740205138888510980100) (lf 837769597188259894) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12886327440) (lf 8265060165114212745244) (lf 12886327440) (lf 12886327440)) (node (lf 103366625961301253300994070) (lf 945860936517435434) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3244301) (lf 8707628896098669903892) (lf 3244301) (lf 3244301))) (node (node (lf 10403094675) (lf 119859854393428) (lf 10403094675) (lf 10403094675)) (node (lf 1405158271937314840) (lf 918833288352202804) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 105181121517887267174711324) (lf 14497079384) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3178821) (lf 107756703383588) (lf 3178821) (lf 3178821))) (node (node (lf 3959644171) (lf 8265006115321614434320) (lf 3959644171) (lf 3959644171)) (node (lf 1597507) (lf 981890280205271104) (lf 1597507) (lf 1597507)) (node (lf 8389533805) (lf 97860293378056) (lf 8389533805) (lf 8389533805)) (node (lf 3309941) (lf 7969840210036866383914) (lf 3309941) (lf 3309941))) (node (node (lf 1318945) (lf 5637734424) (lf 1318945) (lf 1318945)) (node (lf 100344827939107644646129676) (lf 778248) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389615707) (lf 9395552268) (lf 8389615707) (lf 8389615707)) (node (lf 13087146008) (lf 108864268189756) (lf 13087146008) (lf 13087146008))))) (node (node (node (node (lf 155659) (lf 981891931620196380) (lf 134153572876356) (lf 155659)) (node (lf 417827) (lf 1008923970718318616) (lf 417827) (lf 417827)) (node (lf 100949364644899552838074382) (lf 1062972117002059788) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 114852675792886373586534460) (lf 945832893065134092) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5167521805) (lf 927848738104918074) (lf 5167521805) (lf 5167521805)) (node (lf 33538930286643) (lf 837765193840148526) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106505241) (lf 1564728) (lf 48934106505241) (lf 48934106505241)) (node (lf 3440925) (lf 7969876226739257507860) (lf 3440925) (lf 3440925))) (node (node (lf 83418980840614172431630340) (lf 123158389555296) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35738222026781) (lf 864791191529979958) (lf 35738222026781) (lf 35738222026781)) (node (lf 12986944728738600517664) (lf 1098999268176199772) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3539279) (lf 14764703780) (lf 3539279) (lf 3539279))) (node (node (lf 85837127663781805736230924) (lf 85767544340504) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 119854284357704) (lf 1630279) (lf 1630279)) (node (lf 1657395039200723052) (lf 945863679390810120) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 107212047581200) (lf 1062947375842525234) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 872488965) (lf 927837191689322542) (lf 134153707094086) (lf 872488965)) (node (lf 1053937981793255562) (lf 810733699665920028) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089988771729391762) (lf 1062954525352886292) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2056383) (lf 8707773006888699510796) (lf 2056383) (lf 2056383))) (node (node (lf 3154255887) (lf 981891934036115520) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299813) (lf 819754093865517108) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003542139091) (lf 14966816828) (lf 138003542139091) (lf 138003542139091)) (node (lf 3260711) (lf 8707809040083765051412) (lf 3260711) (lf 3260711))) (node (node (lf 5838659591) (lf 79172353589264) (lf 5838659591) (lf 5838659591)) (node (lf 8389107741) (lf 7527136375461634375738) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 909808493555515400) (lf 1925315) (lf 1925315)) (node (lf 3539291) (lf 972880879511109670) (lf 3539291) (lf 3539291))) (node (node (lf 8117288054694580748428) (lf 927840484519739416) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 50033081294923) (lf 1008919572671791182) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224480056519836713138) (lf 16375513096) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 927848735286345744) (lf 1062952873400696888) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 2617319431) (lf 107214463893556) (lf 129757136912476) (lf 2617319431)) (node (lf 1433647) (lf 8265006121918684200988) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 122610042732580) (lf 64327403610181) (lf 64327403610181)) (node (lf 3187075) (lf 1062930883167944724) (lf 3187075) (lf 3187075))) (node (node (lf 10035172900632860393480) (lf 112161125695564) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93694038668630720082395158) (lf 8265006135112823734324) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605853) (lf 13288333382) (lf 68725718605853) (lf 68725718605853)) (node (lf 3359035) (lf 891806189405683748) (lf 3359035) (lf 3359035))) (node (node (lf 48930482233353) (lf 810727102596153360) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564859) (lf 105561438355520) (lf 1564859) (lf 1564859)) (node (lf 16040960235) (lf 129749620129800) (lf 16040960235) (lf 16040960235)) (node (lf 3309923) (lf 7231925411090868355114) (lf 3309923) (lf 3309923))) (node (node (lf 1564833) (lf 102262098051096) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 981902374833176662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880279) (lf 801717702841630732) (lf 16577880279) (lf 16577880279)) (node (lf 100066497314840) (lf 15838576696) (lf 100066497314840) (lf 100066497314840)))) (node (node (node (lf 5033271307) (lf 107214598111286) (lf 5033271307) (lf 5033271307)) (node (lf 92487031319406406334308386) (lf 1008892084881096732) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804250415315) (lf 1099000916034355242) (lf 135804250415315) (lf 135804250415315)) (node (lf 3440913) (lf 7231925398996240449556) (lf 3440913) (lf 3440913))) (node (node (lf 14161207443) (lf 7516880963) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 927840487606960180) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890863261) (lf 14764728412) (lf 123709890863261) (lf 123709890863261)) (node (lf 3342661) (lf 134148203675684) (lf 3342661) (lf 3342661))) (node (node (lf 12550643867) (lf 1008885487811231760) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 927853678659469384) (lf 680003) (lf 680003)) (node (lf 1941738) (lf 1062947375842476040) (lf 1941738) (lf 1941738)) (node (lf 3187075) (lf 107763548586026) (lf 3187075) (lf 3187075))) (node (node (lf 6509830173) (lf 8322088984) (lf 6509830173) (lf 6509830173)) (node (lf 130306960629963) (lf 860268902083624972) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846315707) (lf 6936741460621285212172) (lf 16846315707) (lf 16846315707)) (node (lf 878297595318222876) (lf 129754989428796) (lf 878297595318222876) (lf 878297595318222876))))) (node (node (node (node (lf 1204357) (lf 89620667662364) (lf 9002956971651933814852) (lf 1204357)) (node (lf 10846928735012479320070) (lf 119854284357656) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1071978770998050958) (lf 860285395295158292) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1007735) (lf 103363488743436) (lf 1007735) (lf 1007735))) (node (node (lf 86321394720907) (lf 1008908582051905594) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538661834789) (lf 95665028399150) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332287234073) (lf 118760074313784) (lf 53332287234073) (lf 53332287234073)) (node (lf 3359007) (lf 108861583835156) (lf 3359007) (lf 3359007))) (node (node (lf 99516339626117) (lf 783705503086870544) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094124061) (lf 918834385179476022) (lf 4094124061) (lf 4094124061)) (node (lf 123709890961569) (lf 76968364179464) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277139) (lf 1098993765584617508) (lf 3277139) (lf 3277139))) (node (node (lf 103914386186381) (lf 810743593928343576) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217785703672605851654) (lf 8322416712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986913395) (lf 1098986069003108360) (lf 7986913395) (lf 7986913395)) (node (lf 878297594512916496) (lf 8707709977384637136946) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 1409392645) (lf 963877534318641198) (lf 129755928952906) (lf 1409392645)) (node (lf 2885984269) (lf 8043591149838238384156) (lf 2885984269) (lf 2885984269)) (node (lf 48933972369477) (lf 122606955348004) (lf 48933972369477) (lf 48933972369477)) (node (lf 1958079) (lf 129751768203276) (lf 1958079) (lf 1958079))) (node (node (lf 9731956875) (lf 107215269527616) (lf 9731956875) (lf 9731956875)) (node (lf 134702859460787) (lf 837768491569725492) (lf 134702859460787) (lf 134702859460787)) (node (lf 9224371956933029675162) (lf 13154902084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359023) (lf 9002983966861419020308) (lf 3359023) (lf 3359023))) (node (node (lf 12282159239) (lf 702640711539064848) (lf 12282159239) (lf 12282159239)) (node (lf 106115557138589) (lf 102262098165818) (lf 106115557138589) (lf 106115557138589)) (node (lf 133056612024482) (lf 990873288056143880) (lf 133056612024482) (lf 133056612024482)) (node (lf 3277149) (lf 945863679390810150) (lf 3277149) (lf 3277149))) (node (node (lf 8117414157133615890572) (lf 1008905279020367896) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99739700883462732043010058) (lf 981897976786665550) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13724936101522781667380) (lf 1098993765584617480) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 981874338628845584) (lf 945863679390810168) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 13355835527) (lf 981883685752750132) (lf 8707836095766389784658) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 85767544700956) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995510293) (lf 122608700391462) (lf 51132995510293) (lf 51132995510293)) (node (lf 3285391) (lf 945837291111497748) (lf 3285391) (lf 3285391))) (node (node (lf 1224996691971768328) (lf 981897979403911246) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1107989974220161174) (lf 98961684234292) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725987057741) (lf 13556768842) (lf 68725987057741) (lf 68725987057741)) (node (lf 3350935) (lf 990885382684229668) (lf 3350935) (lf 3350935))) (node (node (lf 84628054252200188107210760) (lf 8264952072126085890064) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11806208975238779568160) (lf 918839885421969472) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943819) (lf 115454224154632) (lf 16040943819) (lf 16040943819)) (node (lf 3408241) (lf 9002812842170206535722) (lf 3408241) (lf 3408241))) (node (node (lf 1564827) (lf 927847081589604376) (lf 1564827) (lf 1564827)) (node (lf 42336231399437) (lf 1008926171620704346) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577896665) (lf 891789696731217932) (lf 16577896665) (lf 16577896665)) (node (lf 13086818328) (lf 1098993765584617528) (lf 13086818328) (lf 13086818328)))) (node (node (node (lf 11476770955) (lf 963877534855512118) (lf 11476770955) (lf 11476770955)) (node (lf 133602945179827) (lf 981870488190664732) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804116164759) (lf 882810542271004722) (lf 135804116164759) (lf 135804116164759)) (node (lf 3178773) (lf 8707664924895688933396) (lf 3178773) (lf 3178773))) (node (node (lf 1220629) (lf 981902379597906006) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 98964368687156) (lf 103916399648923) (lf 103916399648923)) (node (lf 123160135041180) (lf 15838576735) (lf 123160135041180) (lf 123160135041180)) (node (lf 3293511) (lf 990895278289027108) (lf 3293511) (lf 3293511))) (node (node (lf 14698111115) (lf 981863889644453904) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 112158508154952) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 458760) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 9002902914162754109482) (lf 3416479) (lf 3416479))) (node (node (lf 4362346513) (lf 1008918473160097816) (lf 4362346513) (lf 4362346513)) (node (lf 121509793800333) (lf 860285394758287372) (lf 121509793800333) (lf 121509793800333)) (node (lf 1130536563082215610) (lf 7969759128750899150860) (lf 1130536563082215610) (lf 1130536563082215610)) (node (lf 837759151358033948) (lf 9002983988851651575868) (lf 837759151358033948) (lf 837759151358033948))))) (node (node (node (node (lf 1204359) (lf 819750800632234030) (lf 8707854102468317904964) (lf 1204359)) (node (lf 3959808043) (lf 8322416664) (lf 3959808043) (lf 3959808043)) (node (lf 50033618231379) (lf 1004413777510744084) (lf 50033618231379) (lf 50033618231379)) (node (lf 2105595) (lf 7453367388276404027404) (lf 2105595) (lf 2105595))) (node (node (lf 112710479093893) (lf 105564055601216) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987412501) (lf 963865983540953134) (lf 64324987412501) (lf 64324987412501)) (node (lf 15034163414) (lf 129757338239032) (lf 15034163414) (lf 15034163414)) (node (lf 3522847) (lf 7969903248337021779988) (lf 3522847) (lf 3522847))) (node (node (lf 98966046916740) (lf 864770297587499024) (lf 98966046916740) (lf 98966046916740)) (node (lf 35738221977629) (lf 1008906378532257846) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564909216) (lf 882782497342062600) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490135) (lf 846770192460890150) (lf 3490135) (lf 3490135))) (node (node (lf 121506840682645) (lf 927837185984806936) (lf 121506840682645) (lf 121506840682645)) (node (lf 117661100425350) (lf 1008918473160163404) (lf 117661100425350) (lf 117661100425350)) (node (lf 16846332147) (lf 13556596744) (lf 16846332147) (lf 16846332147)) (node (lf 878301992559493136) (lf 129754318340146) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 4630683653) (lf 1008913530592428078) (lf 8707854105766852788298) (lf 4630683653)) (node (lf 7315218445) (lf 819740898920677404) (lf 7315218445) (lf 7315218445)) (node (lf 64327672045651) (lf 122608163455012) (lf 64327672045651) (lf 64327672045651)) (node (lf 8658067521) (lf 9003074034455920082956) (lf 8658067521) (lf 8658067521))) (node (node (lf 11745222795) (lf 13086916680) (lf 11745222795) (lf 11745222795)) (node (lf 134153036538034) (lf 837768494254080052) (lf 134153036538034) (lf 134153036538034)) (node (lf 53332555817045) (lf 972885284470063172) (lf 53332555817045) (lf 53332555817045)) (node (lf 3162419) (lf 93461307244580) (lf 3162419) (lf 3162419))) (node (node (lf 48929945346069) (lf 8264843985735028801552) (lf 48929945346069) (lf 48929945346069)) (node (lf 105565801365660) (lf 1008908577555513402) (lf 105565801365660) (lf 105565801365660)) (node (lf 7852564549) (lf 93461307228168) (lf 7852564549) (lf 7852564549)) (node (lf 3408225) (lf 14496235558) (lf 3408225) (lf 3408225))) (node (node (lf 221199) (lf 100061195714584) (lf 221199) (lf 221199)) (node (lf 120410416455883) (lf 117656066375764) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443662517) (lf 666609713080860684) (lf 16443662517) (lf 16443662517)) (node (lf 89619862257680) (lf 1098986069003108408) (lf 89619862257680) (lf 89619862257680)))) (node (node (node (lf 13745036271621) (lf 98966986162228) (lf 8707854113463434182744) (lf 13745036271621)) (node (lf 1071961176664260750) (lf 85770229055516) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587207) (lf 891806191083634730) (lf 48934106587207) (lf 48934106587207)) (node (lf 3211529) (lf 7231889370199221420052) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 113262784806990) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 98964368588852) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556701) (lf 1099000918181838922) (lf 68725718556701) (lf 68725718556701)) (node (lf 3473729) (lf 11945787428) (lf 3473729) (lf 3473729))) (node (node (lf 1946378251) (lf 819734302656217104) (lf 1946378251) (lf 1946378251)) (node (lf 11806492703664705568800) (lf 105560633147456) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15772246187) (lf 846770192460890120) (lf 15772246187) (lf 15772246187)) (node (lf 3506545) (lf 1098971775351849002) (lf 3506545) (lf 3506545))) (node (node (lf 1826967) (lf 1008911876090232856) (lf 1826967) (lf 1826967)) (node (lf 59929625468997) (lf 105014769303560) (lf 59929625468997) (lf 59929625468997)) (node (lf 2007257) (lf 1098955282677268492) (lf 2007257) (lf 2007257)) (node (lf 117660831105048) (lf 7305793462074738245692) (lf 117660831105048) (lf 117660831105048)))) (node (node (node (lf 13624500363) (lf 107214598438966) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 85770229383196) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061472918) (lf 1004418177570586674) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293461) (lf 9932570644) (lf 3293461) (lf 3293461))) (node (node (lf 29139004497941) (lf 1008926176385433690) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001260109995) (lf 981883683135504436) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 16376389748) (lf 778327) (lf 778327)) (node (lf 3195211) (lf 1062957271447273508) (lf 3195211) (lf 3195211))) (node (node (lf 51129237069837) (lf 8265123208911926280208) (lf 51129237069837) (lf 51129237069837)) (node (lf 46734143692805) (lf 119852807913544) (lf 46734143692805) (lf 46734143692805)) (node (lf 7449731119) (lf 882808885621522440) (lf 7449731119) (lf 7449731119)) (node (lf 3359103) (lf 120957688315946) (lf 3359103) (lf 3359103))) (node (node (lf 12953329821) (lf 981897974504865816) (lf 12953329821) (lf 12953329821)) (node (lf 990904631520952460) (lf 1004410478438940684) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727329366077) (lf 6936777489418304241676) (lf 68727329366077) (lf 68727329366077)) (node (lf 89620667236380) (lf 111063828348996) (lf 89620667236380) (lf 89620667236380)))))) (node (node (node (node (node (lf 286725) (lf 107212853379100) (lf 118760409858116) (lf 286725)) (node (lf 1335331) (lf 123151745450008) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 945860934504169484) (lf 1695823) (lf 1695823)) (node (lf 114852675792889672658288700) (lf 846753699786588172) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944059559941) (lf 107214866546746) (lf 15944059559941) (lf 15944059559941)) (node (lf 8929061900174174208146) (lf 810743597954924590) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106603545) (lf 105015977410616) (lf 48934106603545) (lf 48934106603545)) (node (lf 3490073) (lf 9002857866071852417044) (lf 3490073) (lf 3490073))) (node (node (lf 83417800140907063963435012) (lf 123156241973344) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224227823600260169882) (lf 864791188845625398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 1098993770618060882) (lf 1827023) (lf 1827023)) (node (lf 3440975) (lf 13556596772) (lf 3440975) (lf 3440975))) (node (node (lf 85837127663781805736280084) (lf 864776894657298456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 112163408068740) (lf 117655261069384) (lf 112163408068740) (lf 112163408068740)) (node (lf 1657395039200723052) (lf 891820483057057800) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 13086818339) (lf 846774590507515954) (lf 13086818339) (lf 13086818339)))) (node (node (node (lf 1335443) (lf 878307492130979886) (lf 118760544075846) (lf 1335443)) (node (lf 129204361715851) (lf 783712102706954268) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410953375891) (lf 972882532805312532) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056439) (lf 8707754992490189996044) (lf 2056439) (lf 2056439))) (node (node (lf 918820095555379332) (lf 107215269298240) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64325255864357) (lf 6863008549512073887796) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357961242) (lf 1004413780195098684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326245) (lf 134150351650836) (lf 3326245) (lf 3326245))) (node (node (lf 3691192343) (lf 963849490866044944) (lf 3691192343) (lf 3691192343)) (node (lf 4094074909) (lf 1008906380411404342) (lf 4094074909) (lf 4094074909)) (node (lf 942187) (lf 81367618715656) (lf 942187) (lf 942187)) (node (lf 3391835) (lf 458790) (lf 3391835) (lf 3391835))) (node (node (lf 121508719730837) (lf 864790088797028376) (lf 121508719730837) (lf 121508719730837)) (node (lf 1477229061188665352) (lf 1008918474234003532) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16846315731) (lf 14496235528) (lf 16846315731) (lf 16846315731)) (node (lf 107212047974416) (lf 12616958008) (lf 107212047974416) (lf 107212047974416)))) (node (node (node (lf 107762072780933) (lf 878301994975412276) (lf 120960775323736) (lf 107762072780933)) (node (lf 1351139265865924644) (lf 864776895194464284) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 51133264076869) (lf 778276) (lf 51133264076869) (lf 51133264076869)) (node (lf 2105537) (lf 9932406804) (lf 2105537) (lf 2105537))) (node (node (lf 7600842263877932630150) (lf 13087146056) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 30239992635415) (lf 864790090139303988) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398294557) (lf 1098986074036666436) (lf 51133398294557) (lf 51133398294557)) (node (lf 3211577) (lf 93462246801444) (lf 3211577) (lf 3211577))) (node (node (lf 48929945329673) (lf 6715425569931664982032) (lf 48929945329673) (lf 48929945329673)) (node (lf 516151) (lf 105558754000960) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 294920) (lf 6912794663) (lf 6912794663)) (node (lf 3539297) (lf 1062970465587003430) (lf 3539297) (lf 3539297))) (node (node (lf 1319067) (lf 918836583665713176) (lf 1319067) (lf 1319067)) (node (lf 8043708269824413548682) (lf 123153624596564) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023667) (lf 8707529812508821061644) (lf 2023667) (lf 2023667)) (node (lf 107212852920344) (lf 14093533240) (lf 107212852920344) (lf 107212852920344)))) (node (node (node (lf 9740205143286557491204) (lf 878304194132918326) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466419) (lf 918820093407363100) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 1004418177033715754) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293453) (lf 9002776801278559600660) (lf 3293453) (lf 3293453))) (node (node (lf 12013707411) (lf 123158389325908) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 927840484922605620) (lf 1531963) (lf 1531963)) (node (lf 123709890977997) (lf 14496292952) (lf 123709890977997) (lf 123709890977997)) (node (lf 3195205) (lf 458788) (lf 3195205) (lf 3195205))) (node (node (lf 6107389979) (lf 864770301614358544) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 1008911877164236864) (lf 565315) (lf 565315)) (node (lf 7584194637) (lf 909824986230177800) (lf 7584194637) (lf 7584194637)) (node (lf 3342709) (lf 8117414162626811232298) (lf 3342709) (lf 3342709))) (node (node (lf 2214830105) (lf 117653516124184) (lf 2214830105) (lf 2214830105)) (node (lf 121509793849541) (lf 1826824) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389615675) (lf 1062926485121449996) (lf 8389615675) (lf 8389615675)) (node (lf 10939760664) (lf 7969885255928744820796) (lf 10939760664) (lf 10939760664))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008895937198424092) (lf 7969939303522319876164) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 117655261069336) (lf 1400995) (lf 1400995)) (node (lf 131405532684431) (lf 1098983321835044876) (lf 131405532684431) (lf 131405532684431)) (node (lf 1056891) (lf 972854491232010252) (lf 1056891) (lf 1056891))) (node (node (lf 1946263557) (lf 102265520816186) (lf 1946263557) (lf 1946263557)) (node (lf 31339638579237) (lf 864786791604420654) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287332425) (lf 778296) (lf 53332287332425) (lf 53332287332425)) (node (lf 3473693) (lf 8117450179329202356244) (lf 3473693) (lf 3473693))) (node (node (lf 83418980840616371454885892) (lf 10939760752) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723839311931) (lf 1008906378532159542) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095537184) (lf 1099008066416705644) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3162451) (lf 15838576676) (lf 3162451) (lf 3162451))) (node (node (lf 86322065875085) (lf 1008892084880637976) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 119855089664072) (lf 47834058006599) (lf 47834058006599)) (node (lf 202318730371182) (lf 972885277557686280) (lf 202318730371182) (lf 202318730371182)) (node (lf 734172510832263184) (lf 1098976173398360114) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 1409359877) (lf 927848737299611694) (lf 8707809067571555745862) (lf 1409359877)) (node (lf 1053944578863022218) (lf 7527082315773431414812) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1089990970752647314) (lf 1062972117538930708) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023663) (lf 115458116829196) (lf 2023663) (lf 2023663))) (node (node (lf 5301739535) (lf 1008911880586788928) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299797) (lf 8264961099116549947444) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439131) (lf 945860937725395004) (lf 121510733439131) (lf 121510733439131)) (node (lf 3309863) (lf 9002956945263654748180) (lf 3309863) (lf 3309863))) (node (node (lf 5838921751) (lf 79173158895632) (lf 5838921751) (lf 5838921751)) (node (lf 106115557187765) (lf 864793391358541882) (lf 106115557187765) (lf 106115557187765)) (node (lf 1925283) (lf 9932275720) (lf 1925283) (lf 1925283)) (node (lf 3178845) (lf 990895278289027110) (lf 3178845) (lf 3178845))) (node (node (lf 8117414157133615939732) (lf 98961684070424) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 58829174317131) (lf 113257214541902) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007157) (lf 972892974139195400) (lf 2007157) (lf 2007157)) (node (lf 89619862028304) (lf 1098981670956531768) (lf 89619862028304) (lf 89619862028304)))) (node (node (node (lf 4764803079) (lf 918841538447507508) (lf 134155183489116) (lf 4764803079)) (node (lf 25841409253391) (lf 864776898684125212) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972254741) (lf 122610311200804) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 1098959680723779604) (lf 3195139) (lf 3195139))) (node (node (lf 1224988445433233416) (lf 112161125793868) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407855638) (lf 864790092018352180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767885) (lf 14966898758) (lf 53332555767885) (lf 53332555767885)) (node (lf 3391803) (lf 11408850980) (lf 3391803) (lf 3391803))) (node (node (lf 48932092846089) (lf 7527082309176361648144) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564855) (lf 918839882737614912) (lf 1564855) (lf 1564855)) (node (lf 16846266603) (lf 134148203511816) (lf 16846266603) (lf 16846266603)) (node (lf 3342691) (lf 7305712387385840779306) (lf 3342691) (lf 3342691))) (node (node (lf 1826977) (lf 102262903357464) (lf 1826977) (lf 1826977)) (node (lf 1679437) (lf 1008923971792142422) (lf 1679437) (lf 1679437)) (node (lf 16577880247) (lf 76969572335628) (lf 16577880247) (lf 16577880247)) (node (lf 102265520603160) (lf 16375513144) (lf 102265520603160) (lf 102265520603160)))) (node (node (node (lf 5033517067) (lf 927848737836482614) (lf 5033517067) (lf 5033517067)) (node (lf 92487031301390908245950482) (lf 85769423847452) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748119) (lf 122607492333618) (lf 119311441748119) (lf 119311441748119)) (node (lf 3457297) (lf 97866467393556) (lf 3457297) (lf 3457297))) (node (node (lf 12013756563) (lf 13087146068) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 981883680853753908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123160135155916) (lf 14967079004) (lf 123160135155916) (lf 123160135155916)) (node (lf 3162439) (lf 882808885621522468) (lf 3162439) (lf 3162439))) (node (node (lf 14698127515) (lf 79172353982480) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 112155823800392) (lf 1614019) (lf 1614019)) (node (lf 15906717900) (lf 103358120001544) (lf 15906717900) (lf 15906717900)) (node (lf 3219847) (lf 8707746001783609655338) (lf 3219847) (lf 3219847))) (node (node (lf 2214797329) (lf 112155823800344) (lf 2214797329) (lf 2214797329)) (node (lf 121509793849485) (lf 122604942032908) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846250203) (lf 7231889365801174908940) (lf 16846250203) (lf 16846250203)) (node (lf 810737553593761820) (lf 134153036005436) (lf 810737553593761820) (lf 810737553593761820))))) (node (node (node (node (lf 1335429) (lf 107212853706780) (lf 8117540277710028996676) (lf 1335429)) (node (lf 10847144907794593103878) (lf 119855089664024) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1071978770998018190) (lf 105013293023252) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1007727) (lf 7969840193544191967244) (lf 1007727) (lf 1007727))) (node (node (lf 112710479093899) (lf 102265521045562) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325524299827) (lf 95665833705518) (lf 64325524299827) (lf 64325524299827)) (node (lf 103971162662587912732344344) (lf 122610042732600) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3408159) (lf 8117459186528457113620) (lf 3408159) (lf 3408159))) (node (node (lf 810733704834072708) (lf 810727101253746704) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389107771) (lf 8265060179407863906358) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564942040) (lf 765688905285599240) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359063) (lf 1062968266563715108) (lf 3359063) (lf 3359063))) (node (node (lf 121508719730843) (lf 837765192095219736) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217821732469624815622) (lf 927853679062138956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852679251) (lf 13288128520) (lf 7852679251) (lf 7852679251)) (node (lf 810737552788455440) (lf 9002857882564526833714) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 2483134469) (lf 981880387217866798) (lf 8117540281008563880010) (lf 2483134469)) (node (lf 7315218469) (lf 8264952078723155656732) (lf 7315218469) (lf 7315218469)) (node (lf 64327403610195) (lf 122607492284452) (lf 64327403610195) (lf 64327403610195)) (node (lf 9445859000902036996286) (lf 134149814779916) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 9731956871) (lf 105564056027200) (lf 9731956871) (lf 9731956871)) (node (lf 134702322573461) (lf 7527109350565335220276) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029609626) (lf 13154115652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408175) (lf 8707854076080038838292) (lf 3408175) (lf 3408175))) (node (node (lf 14429642887) (lf 7526974222785304559632) (lf 14429642887) (lf 14429642887)) (node (lf 864795044787683484) (lf 102262903472186) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7852630117) (lf 1062930883167813640) (lf 7852630117) (lf 7852630117)) (node (lf 3293533) (lf 1098986069003108390) (lf 3293533) (lf 3293533))) (node (node (lf 270363) (lf 98963563118616) (lf 270363) (lf 270363)) (node (lf 99740291179273090748661770) (lf 981902372551442516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13724904574675183108148) (lf 1062968266563715080) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 981891930814890000) (lf 972885277557686328) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 13355901063) (lf 981891933230809140) (lf 9002984000946279481426) (lf 13355901063)) (node (lf 11745452175) (lf 981870486714122268) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045589) (lf 1564710) (lf 64327672045589) (lf 64327672045589)) (node (lf 3293443) (lf 1062930883167961108) (lf 3293443) (lf 3293443))) (node (node (lf 9731956877) (lf 1008919577168183374) (lf 9731956877) (lf 9731956877)) (node (lf 135252682399894) (lf 981883680853655604) (lf 135252682399894) (lf 135252682399894)) (node (lf 53332555702301) (lf 14966931530) (lf 53332555702301) (lf 53332555702301)) (node (lf 3375425) (lf 1098971775351734308) (lf 3375425) (lf 3375425))) (node (node (lf 84628054252200188107194376) (lf 810727105280507920) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11806492703664705601592) (lf 963875879145603136) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943787) (lf 129749620146184) (lf 16040943787) (lf 16040943787)) (node (lf 3441009) (lf 846770192461004842) (lf 3441009) (lf 3441009))) (node (node (lf 1826971) (lf 105558753935384) (lf 1826971) (lf 1826971)) (node (lf 59929625469003) (lf 119855089844314) (lf 59929625469003) (lf 59929625469003)) (node (lf 2023641) (lf 9395535884) (lf 2023641) (lf 2023641)) (node (lf 113262784528408) (lf 1062970465587003448) (lf 113262784528408) (lf 113262784528408)))) (node (node (node (lf 13624254603) (lf 981891933365026870) (lf 13624254603) (lf 13624254603)) (node (lf 102816485367955) (lf 981870488995971100) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798002144061571270) (lf 1004413779524010034) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195157) (lf 9002812830075578630164) (lf 3195157) (lf 3195157))) (node (node (lf 15944596496403) (lf 117660831318102) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001394393267) (lf 963869283820683316) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826911) (lf 15839518828) (lf 1826911) (lf 1826911)) (node (lf 3424585) (lf 1062952873400696868) (lf 3424585) (lf 3424585))) (node (node (lf 14698373275) (lf 1008885487811330064) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 113255335444552) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 115454224302088) (lf 7584211023) (lf 7584211023)) (node (lf 3473789) (lf 111062083518506) (lf 3473789) (lf 3473789))) (node (node (lf 6509830161) (lf 112157702848536) (lf 6509830161) (lf 6509830161)) (node (lf 130305886822541) (lf 105012756152332) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727732084829) (lf 8117333081340843999244) (lf 68727732084829) (lf 68727732084829)) (node (lf 878304192388087836) (lf 8707854098070271393852) (lf 878304192388087836) (lf 878304192388087836))))) (node (node (node (node (lf 1335431) (lf 878301994572759086) (lf 9003002007648207601732) (lf 1335431)) (node (lf 3959775243) (lf 6641611578635998052380) (lf 3959775243) (lf 3959775243)) (node (lf 102158438020456222141603906) (lf 12819005460) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2105591) (lf 107761535320076) (lf 2105591) (lf 2105591))) (node (node (lf 702640716170477700) (lf 107215269199936) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286629) (lf 981880382318870574) (lf 33538930286629) (lf 33538930286629)) (node (lf 1794139) (lf 134155384815672) (lf 1794139) (lf 1794139)) (node (lf 3178789) (lf 115458653700116) (lf 3178789) (lf 3178789))) (node (node (lf 810733704834072708) (lf 79169669234704) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723839311925) (lf 100063075008566) (lf 68723839311925) (lf 68723839311925)) (node (lf 843877) (lf 9395339272) (lf 843877) (lf 843877)) (node (lf 3178841) (lf 882798990016725030) (lf 3178841) (lf 3178841))) (node (node (lf 103914654638221) (lf 95663149137944) (lf 103914654638221) (lf 103914654638221)) (node (lf 48933166964805) (lf 112157702914124) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443662547) (lf 945866977925742600) (lf 16443662547) (lf 16443662547)) (node (lf 837759150552727568) (lf 134152364916786) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 4630814725) (lf 95668451278894) (lf 118761349382226) (lf 4630814725)) (node (lf 4093943821) (lf 7527091322972686172188) (lf 4093943821) (lf 4093943821)) (node (lf 51132995624981) (lf 122608700391460) (lf 51132995624981) (lf 51132995624981)) (node (lf 8657969249) (lf 765693303332306964) (lf 8657969249) (lf 8657969249))) (node (node (lf 13892706443) (lf 117660831105096) (lf 13892706443) (lf 13892706443)) (node (lf 134152566751380) (lf 837768495059386420) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332555817037) (lf 972885278027612228) (lf 53332555817037) (lf 53332555817037)) (node (lf 3277107) (lf 103358119854116) (lf 3277107) (lf 3277107))) (node (node (lf 31337759301641) (lf 702640715028725776) (lf 31337759301641) (lf 31337759301641)) (node (lf 103916332548252) (lf 102262098264122) (lf 103916332548252) (lf 103916332548252)) (node (lf 7852564517) (lf 3758391304) (lf 7852564517) (lf 7852564517)) (node (lf 3440993) (lf 14764703782) (lf 3440993) (lf 3440993))) (node (node (lf 188431) (lf 1008906378532012056) (lf 188431) (lf 188431)) (node (lf 129206509478091) (lf 1008926169741606996) (lf 129206509478091) (lf 129206509478091)) (node (lf 16443654324) (lf 6272559594774731063308) (lf 16443654324) (lf 16443654324)) (node (lf 107212048302096) (lf 13288128568) (lf 107212048302096) (lf 107212048302096)))) (node (node (node (lf 40133852209157) (lf 107214464221236) (lf 9003002018643323879512) (lf 40133852209157)) (node (lf 1581231) (lf 7600977378459460927516) (lf 1581231) (lf 1581231)) (node (lf 65426915254355) (lf 1004413778987139114) (lf 65426915254355) (lf 65426915254355)) (node (lf 3260681) (lf 7305676346494193844244) (lf 3260681) (lf 3260681))) (node (node (lf 3422724115) (lf 113260637421646) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542169) (lf 918833285667848244) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718491165) (lf 14094426194) (lf 68725718491165) (lf 68725718491165)) (node (lf 3506497) (lf 1062947375842476068) (lf 3506497) (lf 3506497))) (node (node (lf 3959660571) (lf 7084387473004291375120) (lf 3959660571) (lf 3959660571)) (node (lf 12953559201) (lf 105561438453824) (lf 12953559201) (lf 12953559201)) (node (lf 9224444023324234301610) (lf 882798990016725000) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539313) (lf 7231970447087142141994) (lf 3539313) (lf 3539313))) (node (node (lf 1564815) (lf 105560632983576) (lf 1564815) (lf 1564815)) (node (lf 51132458639373) (lf 105015977410568) (lf 51132458639373) (lf 51132458639373)) (node (lf 2105561) (lf 765688905285812236) (lf 2105561) (lf 2105561)) (node (lf 123156241842200) (lf 107764756545596) (lf 123156241842200) (lf 123156241842200)))) (node (node (node (lf 1155085) (lf 100066497888310) (lf 1155085) (lf 1155085)) (node (lf 133602945163411) (lf 7084360467899201519662) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798001593970114710) (lf 1004421476105519154) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326229) (lf 945837291111645204) (lf 3326229) (lf 3326229))) (node (node (lf 46731190542357) (lf 119857707090010) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010609527555859234970) (lf 1008905280094470196) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 1004421478253002834) (lf 778319) (lf 778319)) (node (lf 3244363) (lf 1098986069003108388) (lf 3244363) (lf 3244363))) (node (node (lf 51129237020685) (lf 981863891926204432) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681079912863791333380) (lf 123151745450056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943823) (lf 891816085010481160) (lf 16040943823) (lf 16040943823)) (node (lf 3383707) (lf 129753781469226) (lf 3383707) (lf 3383707))) (node (node (lf 15100813469) (lf 113257214492696) (lf 15100813469) (lf 15100813469)) (node (lf 1062962225558880396) (lf 1004413776973873164) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727329235005) (lf 7231925394598193938444) (lf 68727329235005) (lf 68727329235005)) (node (lf 107212853280796) (lf 7969903274725300846660) (lf 107212853280796) (lf 107212853280796)))))))
set_option maxRecDepth 524288 in
private def p24764 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a740e246578d2a0712007c657001d194e329800e8c9f193c007464b8c96003a175c34505d50bbe1a282ee85e30d1417844a789f6129a233c4fd08cd119627e846488d313f4234440d89fe1032205c4ff08150ed61b583b487730dac1dc43b386d60eca211c36d0845143e27c850e8a1713e4285450d89f2143288bc20f222d3cd60fc8f3487170dbc1c54c4f86ea313a873c1f721cd42f632190bca1af0dcc86b44318b5610c2852c367214942e61a290b8a18f0dcc863439786d20e5a090c36f024109761a8825c8833141c20c4229841e08a2116c20f045908ae107822aa0cf0dcc83344b18a0612c21c2c36f07090f361b983cc878f0dcc1e343c586e60f12209c507082510462838410882f141c20b42d3869e0b4a16bc34f05ad10a61ba8428860f0d341834301869a0c0217fc34d05fd08be107822e85030844140428584220a12215c37508550e761b8839c88ff141423f447d8a0a11f223dc50508f50b461a782d085ab0d3c16a428984220a22141c21105050a1e10882868463083c118439986e20e621e4c37307910f2e1b983ca885f0dd421744778a0a11da23cc50508f10d8e1a583628a33140428c44b98a0612e225ac503096912ce28184b2896f140c25b45178a02145a28dc5010a35440e1ba91029c43083c71041b5842206d2854c34f2151446e0229084a233069c08d4e5982a61c7639f86858ed61a1234bc69703891b0e36187450e391b063b586c09ca3394472c511784ae01e411647658cfa1d9288ac0c1017a00aa1c0c36707013cd627c86430a1d395672a843708a211347454e559caa11142208e8c9cab3aa422c900e885b0dd42164e519ca2395422c8f349ca311142208e50a2270c842699106a223057c0c3510f888a4042886c747030e1a4e3718692830b061c1228184a20f07e4883510b82ce17a420e84a68a2713e4289510989f207b4269850e9e8b3a4c80d843920293cde75c901f08864162216c5ab0859396672c8f4508863cda216c0f30859441e27c86430a1e42fc8385105808242721c5c04307150c0e1a68302989f03a42174c4d989e312c2198c4ca207140c282842884df0834137510186ea03a4216508786ea10b2330c7390cc10e6e1b8839a8d6b421c35a4e2d815a0952182c34d060938ae0b681b09c43157403e822e9c1f160429a4dc19c1e053c0a38dc09c1f383c0a28dc49c3b38747158e2107a638ea715ce1d1c560f447114e2b87ae38767168e2b07ba387287fc6390c0d40761ec83d5203943f601c90fb8a720e0a375c7390dd519f639c867ca1f31bb433fc6d50cfd43de0828186a1eb0d2c324820506c543ce324851aa1e315e41a480ad04a543be2c690ed8ee61dd43aa435b8c760d0c0fc832306b543ae2bc85650b1943a631e8358a1cf13e431f85108a3b192428e46bd8eda1af2872c5650ace2ea228ec501040a1472871c0bb01b54386870900b0a7a4142870c5370a724032218c0f308610b3e1a382cea1bf197437350bd868642f286ec03306fd436e241848b1415436680383dd208d09fe015907704fe0b5286bc077078d109e2138baaa1ab1dfc35a50d3839a077c06d50d189f214440c290cf8e7a1a2e3ba868aa19b163c053d0870e09028e0518013014d431e03b83c89ffb433480590c71ff9433686683d507a638d2866d03507c238a2865cd8b1b560f4c6ce50c9837a0342863c3db07a6387a20ac507018a1052862d0c520160f7c71a50c587ba0f8c70f50099c6641341f09008a18715442b750c189f207e485e8511217f1b7c3a1c7450e8542f60fc835ca1770104849802aa17317a40b382eea16f140c1a685f30c6d06d62d580f3050906ce0d981c703690e5e2a38053072d42d603290b38d4219763b7865ca163039c02081a3022d42be32686e4a15b17ec22b85b8a1570ab42fe85b88cab19543b185b8a153174409c82d48df71bec3b686e4871300940098388a14f069408c50a58a7a00f422c838287170fd41c550a3888a038408750a183da071428786950efe1cea84fc6a30cf71d4433d43878ba6176431b412180860e1a08dc121002a046a84ec075013d426e280851ca133175c2ef8636a11b0dcc8465097a126045a846c55d00fa0f22003c007000a423284ac1170042424c06c809ea127039407181e2882b160c20a50919d9e08ec778508f8a0e160c20c506d84220adc836508d8b3209ba358c5070829196632c86b0a1171abc37ac7390de9422630d858f0efa421e3bf87528ddf1db437d464d8c9a1bba842c36f07151c5632886fc8de3195438a46bf8caa1afa328c6510de1420e1b78388a10318e42c746ab8ede1aaa83fc031005a375a83ec0e7023d1aa63b686a8a0f71d04337c75b0cdd41e60998137005541de09a8131005541d605680d28387070c0de85e705e21824839c6cd0efe1dc2838c34306b5033604480cca0df0f746d4506d81ce16841424f91839207440d84edb88a610ec7ea4297852e3b6c8374ee1a0da3b84146829f1db93b867c8828f1de13b6e76d8ef9051e3e5a14bc29705460a3414f8ee09db70a4c1538edaa0df41bc14bd071052e0ab476c50719dda0a547c7506f9dc63e1c14d8faea0db3e2477382951f4d419e0219066a0d7010408f4d11a0d2344401680311b7934468348d23006e3442834c02f006a00ec689506787d60e2a832c1f906b1) (q (ReplayFast.packedGroup 6 0x17942608608a3b708b42bf91daa43b160c0628416859f04bc167516d843a45b290dc2f12283486483845e983f2087418585e902ce450417892198d9e1b6290bc1f92281485636682f0a1ef058426390f6a3c317a48f0521383d218e404591c4a36f1d2c8db50c983d219c434890c8a42302bc0f4920fa35a41ee83d80d0a38f18fc0fb91c6a41b1a64068413d83ee13e406986690cde195c3a0813d0a25482e0268218a41301840aa52078ab608ba902c0fd03ce061a901c5e50c1148068f18186a24702b4891877ca3ff1c243a051fd84d242e28fbc4d103e647da140c0e7050147ee09c847ca3f313448a451f78922434628790d10c0d070e10e81c2a1bb18ec86e51f586ea0dcc25951e1843a43c48f082f0859f171416751f382ea12da8f8c5770ce247be3ae858ea3cb0ef48f251ed8b62041475c51eb8c7207a42b28089214147a634a870ca3cf448406951e58c3a188425b81d30d6145c68b88188a3c71a4436951e18d9e1ada8b9c15f0bce45cc0c451498aca45220adc041013d03ee07d815aa3bf0c848e751dd8d0a1b6c1ae51db8aba1ac28bbc22d045215748bb51d9a1d61df28ebc21b060947561f88572a3a7071c1b151d18e4e1cf28e7d0710312473634886dea39702bc06851c9a32a0e028e3c577015e42828e2c5632361470e3a183b6a353057c8d4416b8d6a16320b4c16902d600aa8d4c319235147060938154a37f129c21b86028d3319bc34c51b78ea616328ccd19901a5055e289871d02ad19ce2bc80ad0e1a1c1433986bb0ea646da8dec579015a1cec3a090d50cde1d648dbd0f1236e03428ddc57d081116962d28636a37315f412951b7847a16328dac6df0e86144a8d9c5f1060946c60568579214145861929160a35f02b406851ad89b218ec1db51ab82be46a62f382f0a34f18f48d2d0710c12468e3a886d8a3430874178519f80c2034a8a9c16f22a544fe0fc913ea26344c42c6519d83ee018424a85130e3a05528cdc089231d45ee320917aa3331a1433651978426465635386eca327018424a80d5232341ec289518f815a087406890f121aa19a28c6c3590d0e05528c5d07705ad4626059840aa30f07a404480ad0af218e48c2c5652141460e26c90cea30317cc25c415b82b6061a867c1ed0112439c8678741037a19bc068513d8aee44f28bfc0ad22fb41c48a180d0a2f7452c8bcd1330b1945de0bb84b6a2eb1a2c34b51738c1245c6349877aa2df090c6f9516d82ce17a41784df59bea090c7c1516b877a12ca8b4c22d060d459e31d84d50ad2437686e83b6a19343240c45165a28641c28b1c12902a9458631e9070a2bf07fc276851aa2bb05bc25b515b8aee10228acc4452009455e0e980da8953058426685e50951455636a8778a2a70ef425b51518406146a867c1ed219d453e1de8414a29318e48a490e6a25b179c3be8579043a1d4c86a86cd225a094a0e1c5e70c12070c3b890d504a545361de861382ee17cc25b459181fe061a2c5c5910c26162a8a5c1eb228d452639e87410ea21d648a251478c8241c28a2c6090c2e16328a1c6710dbd45063219070a19f439c8678188a27f190c83890bf076d44f60578408a27719bc06951398eb2163a89bc15f031144d62bb838f081544ce370875ea263449428946878d0e1b7a897c1a90a3544b60de82f0a25705842f29129883a129a893c3b7224b1d0c3ae5123a12a034a890c7050cd1447e2be8254a23b19bc347510b8de21ba287ec5e5094d43ee2bb8586a1e70f5477d50eba1da1822874c50f21bb1824868c7510e79431683d80d2a183026c0d650ad880a0ffc1de84f0a15704a40a9469b801e1a6a850c0d10b1a4256339875ea0eb02bc06950658c761364287501d81e616ac14342478d66091a804c011003a047a7a2c6070a6e1822716c041212909fe1a7827e8f0713e4850478183da43423bfce551e891df631c90ea8eeb14dc85647738a7e42aa3b7c34321811db68629008819b07a4066476b89f6442a3b4c3db20391d8e1f090fc8eb70d2471647458a0243ca39cc34321d11cae1b390fa8dc70d9c86e435d86860d72129c34904a50eee1b583ba8a2307d483a43b789f214421c8c369072108661058218842f082c10b42158416085212ac34904a90bb61b583b6859b0d1c166426d868a0bb2109c20904250836106826c883f0d0c832435986860d621abc34306ad0d561a1835486ff0d9c1bf438386ce0e0a1c9c36907250e561b4839486db0db420f442186da1082254c4fb0951102627f84088d2b1b8c34a46e18dc61b8235dc6e30d7519ce3718672838b1d140e246918e8a1a42381c7450e051c2e3a2870a8dab1d1439546718e8a19c2343c7450d0d1a9e36a86a68cc71b54331400f8e72003a39bc7390e6d1c9639c87248ccf1ce433347598eb61d62384c75b0e111be63ad86f88e331dac38c46f78ed61bda3a8c7750ee51c9e3ba87268d9f1dd436746b38eea1aca3a5c77f0e95195e3bf86568e2f1dfc38b47058efe1c12366c77f0d991d3e3a887628e6b1d4439a47238ea21c8a364c7510d911cce3b487328dff1da437f46658ed21992390c76f0e411b1e3b786c68e931db43a4464b8eda192a387c76d0e1d186e3c0861a8e9b1e0c30d474b8efa186a294c74b0a511d263a485288d3b1d3c294469b8e9a14a20e2c69b03891a6634c81c48d2b) (ReplayFast.packedGroup 6 0x4696021927c85db194c37f82ec8cab1954374519787aa0e0a8bec5010a0629c45e184c3178d455e2818507227301f42ae83cca1f3168414350a78036027a1e3c5030a0e0f1c0099084a07b0bcc19c4e6f81ce04723b2c7650b7134760fb80af22f934362d085be9a1702cc8dc4d0783da330c1db4d038a0a140c26084d1176d2f362828503177a12f45e64d01a1f20422373c4970e421b9a669c6410aee07d4663ccc106b9330e892858e998344e436e4caf8a0a140c6574cbd8b3e440a657c0e9085510c61ba84309943069c2784c9b8562084a1e2c5030a0e15441e24c9994e229ae2608a6a991b17cc0bb8304991718f42f291a49907071c8ab4c818c8a454263ac053042d31ae03683d92561319611a8d6298c3149c2114c5b85e63882618c55d079530b62e4849c98333a941218e468d3b0a6c73742ed80da152417646598cb21a72327c6ab0c9d0bb61ed82ec982b174481e4037806e00c468e4bfb842608645fbc6ab0d412fd62558c4e97db15045edc03f04252c1604d857285d331142d982e9160a31d460c803b0532037c5ed8cbd17da2fd42ee8cc697eb14fc2cc821304de1af434f4bed8b6631d462b82c519152f6e5fd85b318ea2f6c60c834d0696112c60a8cc097b7306462b834f19160b146164b0585d231142d98c57007e15045828bf517da0a6406f8bdb17ed30b60a489bc98574584613c6570dad2f6e16282130d3e1aa435e826f0a4a08640268bda960b2c14615845508a6111c61885dd184d30ae5828c2b089e11649428d0d0bba342a615d2851855305e0f591ce982b06a419e4b05a4f62c146304c138a8200fc8cb4b05982630b460a8c57160a0b1460b4c2d8a8200fc62b834d069630b414c80df160a0b1419e817b0352043c64c867b07a21ba41c14b05869a0d3c1a88b05043a2a2a616c541007e0d341a58339067a0a2c0d48c8107a24a32609ccd3046e47546168c8301be0a642a0803f069a0d2c19e817b145349bc08742e9995231142d981cd03aa0ba45fa81ab052a0aec62b8a29058a2fda174cc450b660ba4119927b18b52a9e0a3806685d30aec1a68aa718ca305414a8ab905d2304a632c34d06960aac55c830b158d2a9e63c8c57069a0d3c1a582950466304c221845918ca0b145534c6598ca090464d4c65a56631ac93b8c64982749ec6094aa987ba1caa553caa706162aa260fc041181f03a408c4a29869a0d3c1a58aa715520c345144c0b8a4a09ba2d9c5b318892fae32586748b67099c2d985410a7e14ec5fd9279198e330c15a92b3253916ce2d9926c97d3006c05045b38b66307c62b8c8d019232d401f9283054a084c35286a30cc21d3c5fc8c0b181e2fac2218be897d7315c01f80c9054a084c352866117f21bac33e8383079e0a9401f9283069a0d3c5f48beb01c21684087828902f6005401080a4981f4a0c22c92b517d1302e62b803f01920a9410986a50cc22fe45ed4c078b2e11149324bf9809a051403145b3869a0d3c94d82810a560acc2d98bfb194232bc1198c5a8b670d3c1a68281051600fc2d98773a5161d9a2d9c03f069e0d3414082b305164a6c295859320da4a0c2d98c07181e2fe422087730426302c35286eb07060f3c2b84caf869a0d4494845b3869e0d3414082b305164a6c295859301ce41b494192b91a0e110422985b3195e34042fe8d0307f215c2683d2b90082341c21d90a71a194ae62db8cf8a56f337c2208cf8a56b165c2db52b3869a0d442a99290a56312841dc52af82920432956c0e102194aae0a7924ea553084c8ca837e99970e8466552a783460292952c2a704254a8e019838121be0192950c7090e354a7e15e81a702314a7662d823319414a6e1a6834f24c3039c14446b5a4c21ad43ad50c78aa2431a94cc4ab08514a5e0278066a52b00ec0a2924ca527004400e811ca39347241095279869a0d3c663927918e94a4603a8230a51f13fc05981c4a51b465c1c1528b8d4e084a944c14f00cd4a1e037854b07714a160d4834d06960cf2941c34d069e4a0607985ab051149fe0229082a4fb0fdc842527b869a0d4493a52798b420a0a93bc59f0b7d49d603a8228a4e70fcc1c2527180760434937d09f042549b61a8834b04c949ae2359100a4d311ac1ce526781d204724d9c9b3098226e2555caab13520b7456052658b6e1d3c35152638b3216da930c5790b19497e1a285e70e954976320925b83ea45f22d2c5a90b4949662f38608a4af39f47e782b11dcd49562bc858ea37702cc8dd5253825211a2928c09b03f606c2927c0310a7e0a9c926c067216742cc109524b82ee17cc25a50d18c764342924c6450bc1055e0f9806102ad491e05a80b700554916322923c82bb450c1ae4085810a05740c4524382be49062f382ee8e8b08143a2523f8c7613041db523d83fe146291dc203213548e63219234a46f07dc8e5523583ee144a8d5c32d043a46aa919c4d9031148c636086d0a45f15041c05173863245ca139d077005609cc16a50bb80ea083c85d50e5899a131c5e34ba7a1ca2f642b48ba6a45b1594306503d827211fa800c5e521b903c670e876920020f8481e40ed81e203b40f1522b8ace287287fc5e5098a43fa914c1f1063e18f416f8358a44f18f42f284c923494896274851aa44705b418243c382de0f0c25b51c180c24702910c4d10922441a90fc63f0aca))) (q (ReplayFast.packedGroup 6 0x144a9d5c0f3085d4ea678082a7274f403481683a11b594e9682582a726394e8e138934306050c7618e831f064a24c218ec93f063a25629d0c1c70a354e7e0ff909aa71b369c9c68fc8a73b09d42d6539b8a5e1612166c12705994e6605d8412a72f135c25f8a74a72b07e40f681f3130d09ce97a8272a7272b7456c84c115ad4e466d390070742409a9c7c4c309a62df29c6c1451d413a6e74d8ea507a63a2213fd2f504fd4d769af935ca71727740f38a4ca71301541cd53878aae08b29c2c07b03c54e0e0c780a4a703010405280210231054e07f84dd0c7612440a951f78bce0c5c8fb5073a0e649623c1c4c302c21e0a9bfc557045540d61d69034a6fb139c925537b8aca159c57252f9866609e497c51ff871e144c8ff9188a6f3007c1cd53778a5616129bac1c908f54dce2968584a6e315342b652a1a54244d29b7c21105a5061e2ab8c7282a7079c287873f0e7a1a14345818702a54db62a6856ea6d702cc89a450d89a603fc286871d8e3a0542756cead086a3a429b4c019004a02929b3c4ed22a10d6616e83588e731a1c39c5365808204629b1c27505a54d8623d8477026e0e6a9afc37506e211da884c70b2269396624881f301fe3964884535da0f211f29adc41d2049142e31d84d50a15443624781ed09a644329acc07904594d5e0f9812726951a5e3678696a6ab179c136535381fe062a9a8c6cd23554d3e179822aa69b19c4369510da21a14329a5ce590a194d269a5934914714d2e07e80ff15e54d260808a6e8d3b1a747888e47053a3b72987c32f05120afa63ad30f18e9119e20e8466a68f18449824f3589b20c9479a534583e64cd21d4c37907514d0e0e882d4a26f07b418a9136a68312dc2588171210d4cfe34387dca67b18fc289533b8c7e142a859c7392346480a031d0b300c54ce601f8382a05740ac6d55337857e09dc19e53358c7e44c2300c0ef03c517f630085fd1fb14cce07e8dc6827304e416b4f7988823de2998c495246940ae80583a1205531d62a38c74a65f3ecc6ba83a11f7d0bd607782f4a62f07ac19287388e4f1c9c36c517182c245c49015233a62e12da0c6c2f3057d062e0c581b703191d3627c874d2465061e0dd8186800300041bf532d897213c2995c2f306794ca65a58b1105ba27aa993c1a9068146360f8918ca64b4b14198909ca6472e7c2b28ba0a64315945aa531f8aca159c5ba531d9e163bec1d28d46a637159478750df82ee0c1a034d0df00d13c066a38f011df54c6684384b4a62f05dc0b7833ea62b015c238839c85eb0bd414350a78022429a989cf1105263b72988c2f325894bfe02092fea61f1abc37a8396a61b0f6c204530b80e606540524f059a9e0e847824f0187423c02984c02f1a854c1e72c8512a60b0e3c234530381ce0a12980c1a901453cd679a90bf083d4bfe0d1811725fb008404f52fb8066019486f86e2a5f305b418152f780ea0282974cbeb021d05ce182922302e602928c9c1ef232509fe298827ea00313048004157892a055a35ac5790d694a561529294a45b18e4916523383da48ca8fbc63b23ed47060f791c0a25b0c5c896512f83fe44ba8bfc1f522fd47b626e91eca597113497452b983ee4b2a8cbc03b2571340e01c9196979b340c5e6528f86924a3a872c4c321c9460e1969182a257131c89552f5826a0b5a979c321229500de01f8036a4870c64921522583fe48921e1c4eb078545860f59160a35b07b48d6515389d6454a3b1c3670ec5107e321841ea5e3084410792ef86720d04976c16d060d1d962228764a5d70e942278380a5d314f41d28380a5cf12ac1e551fb8ba247ea972c2a50552353a212c5eb08494b8e0e881c9035910960b7842509d612d2970c54d0a694b7e02a81e2a5bb4b74247849512494b7648f849112d14b6e96c8b93178e124c50d52d9a5b22e0c24889eca5b3123c24a8a0a816f07ec05b81e2a5af347c6d582431a8d28a606f8a288d3b1a7414c82b11f3d1a7634e8ea6a5ab169414347dd83e2054a361c4670d860b3a3edc7db0fba14d2969c1eb03ea07c448952d1883a131c75552cf8aee3302966c57f0a69479627383bd23ca146c0e381cb096e18a435852cb815a41ec87351df83da190c8ef476f8c861dba964c0af0aee102a963c2050c921462962c075045d4b0e0fd809b21c533760fe83628ecb00ec158876498db33748ab8c6c84df166413752c1861206aa95fc0e124e128a601d8a28a57b068c88252bb85e608a264ccc9914d94ae6152821298d732f46494c618942318463552b380020e0267ec45719f933fe225843f19fd4ac60d1815a993700ec64d52af81c210e4957529d888a16da8e4c1a3023519de32e8676821b00ec0864c89807e4722639c075045931be637828f053e31ca637cc89052a31ba926c031009a493294dc5030a0e01dc1e652918086420a5ffc5030a0e0fac86b4bf397e6455c5ff528d83460d02945c2df06b3054c34383589967336c2508d0494fb32cc53e52858042004c08c5283899a49f626c8bbe8e9b1a4c3a64cb397ae130c5ec4c69848608d46344ca1994232ca93cc5010a06328293bc553045d1a6634c80d2a4df1404282849c99c732bc67151e9a3d210228c8c0af03ee4644069526581ce0a1a8e7c5530ad946e6892858c856f168407382b7050d0e56029854707291d962cb87652145) (q (ReplayFast.packedGroup 6 0x51d62d28288a8e7424c08e40cf819e06e406a547183a20c0a8f3c63d02c2133460b49c983ea02bc8f392c8931b282412f899f04c624944e4898d011207a48d786710eba1df4505546f8aca4eba9d9c639276551b60488569049527264e48a08a8d70ca48a449c99416191c0fe83630662272412f912d133d51a603f91c6a24b449487354678c8e33729c2c22900f24e12a32c4950a25518e2bc8cc38c7e330ca1254618c7e47768de9424a33707a48cd4e7b9b6a39ea879c1f123b93c1e8798f06a83f0ff4a0f8404a8bf09146e750558ace15a45e450138a5e15aa7b7c52d0ad5388e107825c8c030d3c098860105a137b66f68f6f1dfa08d4711464f8c9e085a756c6a9042910e621c8eb32032110c82a44399d5a113c21c9012a8bb07c40fa892a8d37082c34d4fa38a0a141c1cc47738a7e1dcc9f6442381c211142cb84229ce33e8c73b84411ce13e8e22c84431f45516e0b781ff09d206ba3b5c4c50ed505d6274924482e305d40b85459a10a3ff23bdc77b0dc241c2a2bcb2516cd05c60b8802aa8ab07ec8715375a57e17249ba54538822104c31781d908fd460604d83fc8bdf05dc8c045eb8bd617bc29a54518176105aa27c017004e0462a26c46b09564b9c2958428800713fc27d8002a8971cd427145178c8a145a1ddc03928821bec1bf406f89fe13ec037854b077550e6a21943909c1512600e81188de7069c159811a814b010405240038de6193437f86e5076a000c1bf544189fe13eca2044e189f613e4270544789f613f42cb836ca88b0074843510b89f613f4220859722161caa270c5fb09c1442e885836c80ef01c403b86b0a88713fc27d85490765510603683b4a87f05fc271543d89f613f40708420a8770ed4a1cc6ef0e5d02960d180a4a86f15241dc5207869e172c31b4c3180fa30c2900c017004602822d3c2fb240d168e0af9201235116762d385a30c6d166e2ce859b0c6d50d60f4832d01120622301c5e5098a180aa19c1f528630c8c838542f8226045488a426da43209b288fc1f5061641c264bc0b3223d325664b8c9503c550b6321942ca46b1b7c3a19234a85b07e485e45c78b8e14d2a15c6410a22425492a51c183ea0b748ee91c0a853191ca13415d83ea05740695427866a3372904c1ef24111a1e34393c4a84b18fc91a54238b9211f2a10c3332445507e2a883cca83b13b43a28264a83707d4838541983ea505e32092cf20e150560ae80d0a13f00ec109909f020d504e1b9836f0a5a15b41fd541189da4912a07d40f15820c8c56e540f86360ca45a6540d8aee4eea8b2d16501a9502e057925ca813179c3675407873a015435853af83d20cb4044917097f70b7c16e8bfaa437153c2b646cf8616087432085790d9e094c0dc81bd24351b3e35b90d50d9e1b5c17881b7228d4afe322909aa2f319048bc83568223150422192be82170444002810a9a0f18fc6834bd997a62f642668a78a5d700bc97547658a7e1d925fcc02f17f1307e0d28c1ea6c707bc9d752f98b9e4d8a8c4c57d23114b2e01992ca8ba317b497c41398ba204e21e1c5ef078547a627f91e8a7bb4f7499e540584863b1a38ec1f30e394fee7058f59046a3b9a6f7d16f27f638d411a8f0e9bdb37b4121823d1d9537b66f782371ba5374647b8901083a23ba6e5cdd1048a08ec1208dca9ba34fd46e882371bd94fd612193f4a8073c2c71882351ef550063bf8e55089e10d475753ff846a3d8a954c541007e4aa29fecb4f064229829f9c17f021e003404940a580ee0fc40524df59bea4fca9f4d3e927f14fee8b78f7ea677080c87151b98c7e46e499d51278c7e449c2c653efa7de4f129f4cec7047a373a8b7d3e9046e45ba9f4d3e91bad4fe67758e11046a3d6a9fac23d048a3b2268bd3f51a2d37d66fa8ed3047a37629fbc23d04863b3a9fac23d048634f29f9cf831c7208d478b534b83e64d2a05cc0b901b54fc62298382a7df44cc70e4fd58872112c82c4e7f88a2112421b8eaa8d37014c34d4e7b9cf63a042208e7e9b6b36d422c84431fa936d67de84451f6934e66da8d2b1a62110469c4db5a7de11642218db4a7df36542228d8ca7db165c2dc53eb86424f6a5c2cb85090e27a29cac30d272937066e08d1e9a2f345c11b8d12a7d308f47674c659a4231946a653e7809a42d26fac2371be94f9672481451dd142d601890b504254f8e77e8f6f04663f8a034c6e3006601a29f0c2331fe5416e82d9019204210dc809505ba7c210d4226905aa7c341842209054a75716ac9d553df807634aa9ecc53b04253ce6027804d1e714e2e9ec8a47062a2caa3b4c76927154f7631f8cc2a7b71904660914aa7b30c841858a40a72b057c60b538ba72a4e2a9ebd3d31c2a090c77853d594c212444c553d39c6a3fb411c8f7e965b0c5459653d1883a410a9e7c0ed08554f3600b802301494f2e10e8d0aa793080c06d53c79d56110474753c58c820d729e1c05f02a94f0699d9125a24a162a9dfc1f102a12c9659282dd143142f68da90bca77b07e485fc6430a2642fc90b4e79828e39e29ddc6410b124ee68999146a00707240ec80da9c3b19042c64769a72a07c40f5898e894f17940b084cd094d03c670e80f10ed20f8c1ef9002a76f259c195894aa76b014c10c459189ba16429d9c56324b141ce83991a8a7630aac75353af83e2079c49953ad83f2) (ReplayFast.packedGroup 6 0x1eca453c37106ea04a409388a6906b0dc41ba881f182a20d27d0c1c706093dbe17f8301038e18741b14ee9864a479a471c63d02b92366054908e8b1f19042c7483d91b23ee441e47d991c63ba43ea84850fb13ba6243848d1179238e24094a111c614c429687db092622fa75ac48115613a762bc88dc9d2f172c2f04e8d9dda3d7411a8e129ce7179431e86069b6f0d0c1a48fd9103536c690c92429b5f15b41ff4d318112305a279c3ff09e5275e1218ef289630dbc1ba84b11a6210fc22a900e89630dbc1b983751d1a3a747548eb1094210ec25848f38b960b4a473c6a9115923967ec88328a3305b417f44b186e60dd447291f5293612c447981c70c3a146447342958c761e0a025c36f06e24e441b8804b05160a546d38f0b204e150495483cf004a00641b9804f216a03244eb4d6b84e20b4c168862728e1275e05089d6852b14b41b788cb0ada231c2b2901880972134025829506de36c47db404b809621347748db1052b3f642868263052a1e9a08fc1a3013d012e42688c700963ee47ec826111760c6c3d38db1281615dc12191788097231c6b5837106ea047c60a88bf109a15044148579052a1e9c131850d0faa0c6c32081f102520b7c1aa928b0dae040486a92a3009a012c12a42959052231c06482650faa07bca30851d1185047e298802900320a1408f811d06ea3e8473984431179047e2988029050a213414c811f0b7e521a08fc86d109a09a4a568295053600a400c837306ea36bc7fa903b20ae128408f905e9b5f14c42df4d6b9a9635e41ba8daf109a14c40148371051e35ac1428287182a0b9c45f94ad083a22f26d8c2df0fa936862208c889173363c6d083d31b6d22d685783809163189c30e85e0915b151c9da48a99d6a110c82b48a79102305447c48a1a0ea2382435c3470692207a413c2630a191fee1b883732731143628688b88fa71204a0047a583ee0342286c7a50fa622c428687fb09761304a4f47a58fa622c431d8fd9104e22843d280ad03ee0edc3a0866f10d601fc06848a1914e21ae435856106de0dcc1ff88a0914f21ac28687fb013622862b488a090d721ac45a48a583ee227e83d83b6910b0c5c0e1486b8fa622c47ec882706e20dcc1ba88a90976227c9cc88a510d622847b79035115a17bc896888490d71f4c45888a909763f6441385790c7614343fd886b09d622b4453858d224e46e43ae8755036e1b543a891be91531f4c458850d0ff6526c45684c1113e0dbc1b9904d23023dba44fcfd9104e15e4a5787a48fa714343fd87d309da504a3e9c7d30a1a1feca4e88ad114222d47b78563113e22d431c8fd9104e0dbc1b883731ffa4e6403f91c50f49227e7b788a106e640d445247d38a1a1fec3e988a711425274456837106e60dd445a8f6f0ac640d4452945327a222a23e9c36f06e613b43e981ef23021e92435c37306ea179c7e8450d9b6222c41b98375114e14342f7888506320dd41b985ef110a057c3e980ff221a227a286c8a71b6222c426c81ed02f600a41b7801906e20dd445684f123a222a460a85c910d64d7c3e98119024e120407f8e971d1e227c1d0850ca3a313640f6863b090644ac8e8850e9b634da47ec882706e20dcc45a93a11152229c6d888ad294644ac3d287290e12227c9cc936b114936c632284e71b61528e0b081e922560cb4a5153699ede22840bd836f06e64da47fe54a5a94a52a440b4c2d893a30b423f4fd984c23f6234dc5490d3552be0fb9126a95b0dcc1ba88870bde2302a37c86310ae18e42b2832d22e12436484890d11fa18e4a3752598aca49623d9c79d182a1ecaa55c56527f13f6612f8fd8a95324342618904a94f15dc99a54a5a94a133426c88fca94b2044260880c91cf529426e84d911cd529640384d110211e4640387910ffd528e39686930b221f4aa50c5c926bd527ea4d88aca93b13a4a4d4fd98f4a3f6444f80610fa53f667dc88a5116a15dc3d280af1fb222e29d0c5c909364d7a7eccfd901a619c43ae90809fb307bc3e94fb98b063ee27e8c8850bca17bc4564fb986e20dcc06284189b230dbc1ba8fb91fa211047ec4d35a0a6405c220905e9a630dbc1ba9053202e110c75847918f8e0dbc3c880611a624e846c884431a694e8621f843b1a5536c69d091f49a630dbc1ba8d311b6211546c6549b82de47d2847c37106e602b4057908ea92f0dc41ba81270252525aa4cc27105a1525e4388c1511c5423e468908f106552562b19126a927063416054919f9e3c4414f8fee84db179c136548fa00e412c22c8ea0a08b3a9c2219044a91b13640f690dca917080c95f54898a9a153c31b54879d6a392414d8e72a90b4d244c88105136d3cd65378b5d178a3cd45e45483834a49129cfc3d31f892ac6322939e9383270455882dd05b62b3a586c13329012ac64db82d913bd270655889c105be2c3275dd4831d66113475d5483889e1164830411f834e047aa40c5c908f5431e1f890c693af40cc1ea8e30931b26344eb547f87da430a644c541191148c6322849b24750b3e189826923fa48c4167547d829e4a5a944c04d2511459603e855d04593e5e2cf8e87895610ba735c29b055a0ac473542ab9d0e0a641558f969d0f3a1c14a8e76a29707d4190808922c90c36186914a8313057c18c8188a2e313348b8547b8a5616faa3ccabf06162b42a3bc4d521b9)))) (q (q (ReplayFast.packedGroup 6 0x1d843b386a90d4e2f6c69d88ad1a891b1e68b8c6488cb1b1c350405f82ce057c46087ff293a1272007c13f029610641b88375182a0b0c01282950a5a08c488687d9009614c401488f3050e0a2c02f806100b201744438829117e13f42ee800f117a0874170c36f06e20dd47b88f6b08823dd20b2c64704c9003e05687870fb20d942ee88c70af2518c4618465115a1abc35686c905c2163c3ae81c502c605940074465917a00a41b7801906ea095472886b902320714a4e81671181017e14a841911e6051416180250a5a08c43d087a70f2a017c2988029050e0a2c1b7837106ea087423287831cbe3dc47b582b705663dd47668f6108820c5c3b9478385160dbc45683a10d5a397436482b305c20c2c7af446586de0dc43d84419804a0a5429682310a6200a41b783710512119420c87a10f4e1e5410e87830f320b143d8cf1f07423c823ccc36f06e23d3c1d08f4c88330a5420c850d08ca0b6c01485310512006401287b1103620a4a1480610fda027c3cc47b1852a1064286846505b600a42988289004a14b411880190f620184443884d28521ffc04f821d011237a41628dde8f63191c012852d04621e0c3d89427043a212a3d8c0250032027c10e87f70f33022468a82c51a311e0e6ad82c51aa11196012852d0462219c8c0881f0a5a22042b6887d043a15946b14419852a443416e886723021e7440f84b10a220dee0f887d90cd219bc3a0923910f24e8443a84fd0252195c0b3815f10ee52743f94295852a0b743c1837b10f20dd41b985ef10ee1f6443884bd220e0c8c440437b852a0b743c193a110ea10648c0837506e617bc43b836f06e221b4438841d1aaa36646c680530a8e0df41bd8bfb1a91106614a82dd0f060dd41b985ef10ee1064130881f10fa1fec43781f10fb21e6443c93a110ea21b4094838f226a1c1c38c87b108c91e66320857d22624cf439d874721aa1b84685823b228d1e0e20c829505be1e0c2c887990ff61e64130885106e20dd460a885303e21f6440d87bb10b6190c813884c8f7721441b88375182a214c09483730bde215c3cc88f503e2213443187bb0e5a1fc23ddc38f0c8a215c1b8837326ce213c1d690228f071e0c20c829505be16443dd837506e2305442988630f861b74a1947c38e12213489a885e8f070a5416f859110a21e0c0ec86928f77190442f478386e60dc4209472d868605846154419852a0b7c16e84191f721e0c057872d10dd1e0e14a82dd05be10643c182610f391ec620e88708f230ccc0fd809b1c551e0e2c8829505ba0b7c20c82610f311066258878301520094296837106e602b4057881b105e526413884188f0712c405480250a5a0dc41b987910f2a1e64a4c82710f0610660e884190c5245a23c8c4b106ea0dcc2f783710ff61e0c4178839106a20a4419838f26b51e0e059872d90a2164613888f289630dc41b9881f015a02cc3ce939910dd0a561ba83730bde0b9c3ec8fd90a1a191c27984b10b2243d41b194a503ca0804403872d052a1e0c3e1935f0f76143c39e87bf0ea20cb490f4783a1ea02b441e884523062102396c64706c6072434942959fb2143432384f3096216441ba83730bde43d4a52880706c608044358871024e0a5448687ba852b191c1b1820106ea0dcc2f782e70fb21cb414a89050f0618fc48842958fb20a548c189008e5b1f643e1829526bd1a4e2e582d68b23143432384f30962201c1ba83730bde0dc47ec850d0c8e13cc258832f0b22305447a8019004a00a408b830903ce1a4c07e8263013e1e440b0872d114e21143e18349015a022432b868903051e46012852d045a1edc0448dbd1b7e08dc2b68dc68e5b079c0b084cd240a1a24a4b88e50f62236432b450f8c76143a349c1e706ea0dcc2f78371182a23d4286832f1fb2218c42b881b1b6e214c266816102521a4c13187988d2702b48ba94348b23164443881e705b6098c3cc885f011251ba2c8c7f105b61fca279c33119b912c6286837506e617bc3ec802906de006408c84f3065e43d440884f10962164407f8eab1d1e11042ee8f368b230dd41b985ef0a1a0cbc87a84f10c8e0d8c100879089e700a400c81190a1a0dd41b985ef0a620dc42df8847182a164408084f3102e203440485b1083a3aba279c0290032046429885bf004a14b41b7837306ea1a4c48288f904c64b4404f856d09e51a4e1b783750b6246fc757459190c61fc442b885303ce058489591d10e5a216c34990f506121642423c5310b7e00a400c811906de0dd41428e51108e0b6c16287f11ce203fc73648478a6200a414285bf0032046444087f3108e16c407f8e77051e393a47ec20106c5204640884bd09a62032408c811098e23f23c8c029003204643c8535f86e60dd43db85ef0f4123961a1834911c94c1e45f841d29594a8e1b883751122305443351f5861243d274ed1f51d3a20ba91ac1f10fd136be04f8daea3ff07c49e251b59c3e46d471751f58aee15f442051bf9d12110475351b5888238da8c0c86d00c21e72888c1f3260d44361a283491045200e05780ad10063ee43f650b59f721f5a857c88700c21e82733ce3f1cb60a6c733508f8662146283dc1f7218940ee31d9235286540d60fc863b236a0d6a813c57d23fd23d627e84fb11e920f605780ad10793fd618c91109fa30dc41ba886f182a234a3d9c37106ea) (q (ReplayFast.packedGroup 6 0xbfc42181c703a6075c195837d06fe16fc10882ab1df10dfe1a58017212d0df63f588190656084401380170f92045c07e8e6b1c850dee40c8211041e423c3f58029106e058401380170612210c26685e50f92045c90280fd0d221de442188190a66084410788310b7e16c47338e4f046e182a014c17700510dd62c0825c86cf07cc248851284df05b419c81b284331834307860a841b189c30f832f23a60c0a0b1c38f0e0a1c5c20586192609052e10c8525041904fe2cc83a10a8e14f40198367009a082c14982c5115a1abc35686ab0dea198437586bf0a520e5494b806506fe09bc106857b075e02bc0a5813f02c647a21b9c9b70aca26e21b8c5d50bb618da1b7cb9314b213345c54365807a34041c043579caa1dfc3e988a885c34e441ab82e1073e365a1abcd8b05c30e8c1d28ffa8463113421b901081ab112422384332029012e26384dd09a62f52014c211041e17cc183402589b2182200cc641198d003e012852d04623f64116850d05c200a4025800f0fb200641ba80d50f4e2134414942928c6027c3ff88c301124e847068deb117a087498342318096003c118835703e24f1436d86d90d0a1d4406a804b0c82003c3ec836f06ea230c9d088bf117a04a43ee8db501fe16bc3ff88cb293a159430188c086af0b84025864106a6003c3c681f5278a099496790b485c3098402582630a1a19043fd8e9d1982012c320800f06ae4f141919234852b14f41c04029803200a4145811d01aa1f5417088bc81ab0a54007836f01aa0e847d942e18202003c73e405f83ee46c2025c01905c214c402f8029050a012c42f85dd023a1a72170c8ef06de003c1ba82e11f6a012c2ee8fbd1cf636d421e802900321f9408c836512124e84a4e8dd085c3012c2ee800f00520dbc00c837505c223bc73d8edb253e36421b2c05f10fa003c3ec935685c323bc02585d70bba003c3ec836f06e20dd46da8edb05c24e8423f89090fca048c9a542e186ea0dcc02f80290a620a242f7826710fa003c3ec88f71ba2171409786c2852b003c6ba4231801e1f64a1640d5801e0dc47df405f81aa1f940f8800f0fb2017c48486432179017e14a87bf06e20dd460a88f7001e00a41b780190ff6231c47788dd00be0e3c6e882311f610a563f2837106ea3054007802906de006446388ef00be01846e88d710463527422181191cf903567ec850d04c60dc41ba8c15001e1f643f288f710821efc463812903de02b490480612331012e3ec804a80bf003c1b7837106ea3f047da83a11aed003e02f80d5001e1f643f090350fd1017e02f80d506a6003c3c687e90fca07d41918565281a08c43eb405fa742035402f800f0a6214b43fd87d70fb61fa419187e50aee159484093bb0eba06e488442319f72099206ac00f0fca3f643e580d50fa244b43f440d5801e1f9428682630f1a3f643e580ad0af2191c27987e923d61f1a02fc7d5001f003c02f829501aa1f6402587fb2742009429682610462231c44c88ef11ee2374420838f043a177417040d5801e098c28682dd00be1fec3228501052a0354443886d04c24dcc41492070bc61b3a06ac00f04c2003c131850d05ba017c3fd93a10c8a14043ec937301aa18542f1920710ea21bc258812925424c1206ac00f04c614343fd829501aa003c14a82630a1a07c416e87fb1d3a19041b280b30d9e4a8c89a870d0e0a1aec37087531a16451c11d858c86cb1fec74e882306164eec2b2884481ab2234367882e80bf1f64007829506ca03540f982630a1a0b7402f886686cb1f64025837106ea305424e40d5801e21e416e882680bf0c2c85f40538ada37ba007c295004a14b41b8837306ea003c7ec82dd00a604fc8c08c150d2623cc0e881d904ce08bc12e8629097242bc7ec81f10fb2012c02f87bf0c820c2c3db91412171017e7ec81f106863ee403088bb118e017c27f80af0c82071436f911e80a73f640f883431f720dc41ba80530f6603549518fd1182a0d9206acfd91f72224446988f70c824b3c88f405380a63f647dc80d50f4222341c789c9113103560298fd903e20d0c7dc80d510de1e741b2c0af06f6034a06acfb90d2623cc0e881c904ce03541b887ad071e365a06ac1291fb207c47dc87d906ca1c1438b80d50cde1b741be841920e2451c308930511b9106618788e1226a24421bec0af0832237206ac3650d9a3f640f88fb90fb2034c06a80af11ba0df40a886850db610668a3830f11c10df603f80af037a3f640f88fb901ea0df440180ff11a10df60d5830905de179c45043659fb207c47dc87d90d0219a436b815101a6035407a80af00fe237418691472582200a029cfd903e20d0c7dc87d900960dc41ba888710da1e9c45d8c1509fe02bc45f805f06c9003e3ec804b052a0dc41ba910d083230540078053110e1e9c41488bf00be07bc05684fd06cb04a434c4053801e0dc41ba8419182a0b0c01282950a5a08c43ec804b06ca0dbc1b985dd11e60df46a98d8d1b0e36246af8d431b2a082c02985470432165c2a5853f0cb10df6298829500520a1c145837106fa366c6a78d590f0e22b21bec531052a00a4143828b06e20dd429e878306fa16dc29285971aaa36646a4805304321e1e5fb8bec86fb14f4298829500520a1c3ec804b06de0dc41ba8d3908820df424e82b31aaa36646a490f500a6151c5fd850c8f07) (ReplayFast.packedGroup 6 0xb1c1558feb09da13ac44a889303f2322a164c2c700a6083c15dc21d1ec5056601282ab043e014c0ac87f90fea179c1644159804a0b1c155821f00a60aec0ac8025058e0aac029820f22c21b7c36b86910d9a46ac180837b047a372c11b818b279a3bd427383f5112a223c777844f220d0dee02982ab22c21b5c36691ab03d60aac16391a70c2e00949dd889686030b1c297820f060215b47b44301804a0aac17fc565112d056610f82ab004a056402987f910161fd42f282c98d9e204a0acc025058e0aac10f8053041e056445588930c7a0874839939504863b220acc025058e0aac10f805302b20aee44191ab0d9a1dc41bd88b282b3058416382ab041e18f40f58c1727ea322a012c0250422083c180861d05fe05b401482ab02b212ec8a882518592136415d41598422083c17f816d0a2a01fc12882ab0c7a056418085e300520b1c60b854b234e07c43e2402584a20aac31e8211041e0bfc0e383010c3a178c0b68029058e008c00b809f0d32372c36c87510c1212ec28d80250593202c260880e804b182401282bb899a23ea128c21f0422083c17f816d0ff20aac01488ab099a13ec28688690602178c163851505920aec16382ab043e083c1288f690aca22ca128c21f00a60b1c15583490422094445986390aca18247ca86110ee10b26108820f05fe05b49e6807f043e1fe41558029115613342868869038e0564180861d0bc60b1c029834907f2146c7c98f671e5e22bc16482510c761d3228ac2c70a5e083c2b693d6858f0aac10f8211041e0c8c19685150a321fe2155c21f0422083c45b82ab06160c8444d851910290aae029821f116e084410786bb043a226c01482ff0a1a05b4481815910fe205427d81eb0556218416c82c70dbe0d52155c211041e014c35d821d11360bfc0b682aa8d7708441078f1d1e963d5c162841910fd1abe26692048d5b106443242c780a60d24108820f05b23e1c7928f57058e093c0e246ab8dae435436f8349015a07d43ad82cb03891a6631e941b22c21e3a32cc1ff09da189e322851a8c230b243a543cd8c720f32305c4dd111d181626288048a1b0844107830105fe189c9a142bb9e3a3afc11b8f30843f098c15d8211004614bc10780170c8e33741b181c705fe15b404f821f27ad10de0e48362879b43bc90142bba8520844155d44f0575087e10f8849062e218210fc3290622226a029c3cd043e014c130825f0f461ef4155879f005214343da8309227e13043e042ab85561eac2bb81f906164eec2b287c080a7014c1e6821f0556097c45188b30a5e083c2b688b71bde1594a344053879a087c30284370c16190c1559217259e1b743ac80530152388c2ba908111bd014e297820f00a64972305c30b0c0910de17383530c1610dc308405380fe014a30fc027002e0472302c3cd043e181430f83090a1a225a30fc21f079a18143058611815e190c92d860f80fe1836297820f00a5182e15588da8c0b190c1558605227e485c967888b0052235426088de8c0b0aac184850d1116083c30291c7047609047674605841e08e411f8ece879b0f3410f82ab11ae241c12f8261115e1ee430283090616143444a460583ea15dc107940b27ee4eea301d04d1e1a08dc7be45db89a21eba2eac63d2865160603f925a8af744fc26888ea8adf084410792ec879b087c13083cc8a97152c409890f23ce23fa2a5c6410aca20544818161182d14c60fa93c48a2b22dc18b8882886f22cc1858896879b191410f83cd086d1436108820f05fe0c040e986291c450f368af82ab004614bc00b825f2106145428d850d09ce0f3228ac0170046027c15593790422083c0e381cb1c4615d431483070a2a4e2c2984515838e14cc013802305c2145424d9319283d14c63fe88c527b62272286c0230a5e005c6d743c98a5e008c1e4850c8a5b07d4a064529861e506a286c01728b110de10f8261075f480429442ab818a160c711421f8a5a210c28693cd02f610dc0d481a3002e4c2c15583af107620ac41f85670a5e15bc3c28211040e083c897861d25e20c1c14588211b5641347878f9d1efe3d04752804d09b600c410f80df25d10ebe15588250a1a20ac1d7913f099e20c2296c50d0a53083c292d0131bdd143642183af05562094286883b106248843e4450d9086143429288368a1b210c28684c51061143642182ab104a0ebc2868c8b0aca20fa292c50d075e0aac41291e5107e20b42b2940c8a1b0aac41281f10f9110de21b84b18a5e15b223fd3ff1c2910de1d78ef1075e10dc11b8fec886f083c7b183af855620941918842871f14cc2df42ab883220741c782110046005c32382630f260aac66e87eb013e02246f08e07058a37f2155c2630f2620fc20c881d0f920844011852f002e0aac16d88192852210c2b687eb013e15940448de7058a380a155c263083220741558821042210dc40c8269075e3b6221bc83f04c6008c297820f002e50a4421856d013e52aa20cc21111e5102e31c85650c090ebe41f852f075e0a9420c856d081510662b2884288170844011820f1cea3d4c11a92b11c050ebe108852f041e3d242b682371f190e3e1558821071e2064421831928521faa1c7c2ab10420c4c421437f9f1a0a9c76f437d842239a414d8e4086f718e492c42ab8422083c155832f1edd0aae108820f211e1fac299881906f6))) (q (q (ReplayFast.packedGroup 6 0x1f34134821d02f20a9c76241038206034c012830900a608740be90f102f2158435b82a7048d09ae2e485e084ab014c126802504ca0d8412a84f30f9d0956011852f002e093e04f856d02fb0844107817d054e0a4c6e682219d8a08f476f417d81a605e40be8235040f08f478d417d81a6084470280d305220a3c727811f1bb905e6108820f1eaa0a3c76b414d82524a2a08fc0250046005c08f411781a6045c01282110046005c11a829b056237ec08f837c822f08441078f491d8e0a6c7ae410388321e6c08180290f3e09a40298211041e1e2c16d814c82071e2c3da8103022e10643cd85df02fa05e43cf417d80a60934279826482f30b6c0298211041e09a40a6c21d1e91045e27d84190f36034c012830900a60d24108820f116215bc3cf826923fa059c36886d30d821e2c16d8127059a35947a48f8b049e05340e2410382061e3c069828b004e005c3c5811701fa0df4740410388321e6c16d878a81f7058435740d385160e3a043c6450d6210440e5909b09360e72040c2111c9e39dc1478e80803f014c00f808101f6021c0fb863f0ce5021e00f808701f6237c89e92c901a6127c04080fb03ee007c31f84f900a614cc013820f28c646f41db84a3094a12840818179048608f415d417989020e3402985790692084435a858d236e1d742e08461251e048c16582d508fa21ca081c63f23e248da069c0fb003e021c04080530c7e15e48f7805311be07dc056867101a2034c31f8743076e509427c8349227a4b2403683d90746040c2318483038a05f4272872f0dde50dc9438158820702b42bc92550ea643548788255250e1c541cb40fb8f82021e00f8081004a0c2407d80870bb644fa043c0530f46021c3c791ad0e821d643be40fb810207dc00f863f00a6159430791b0810305ac040801f01f60094029890b101e0cc43e440fb803e0204012852f01f60cc42b687c524020f2402988cf225a222207dc8150c7200941848053225a15943be87f50eaa00a43a8880b0c0a480a043c02500a60cc43e54081803e0204043879f00a644b43e040878102007c0f480890f8d020600f80810f8207a402980ad005200941848089235e4974335868b116e240c197886121ee23c2040c01f0052014c2bc8081015a47aa040c639004a0c2402987b50bca13342b291d880a31a2ca1a401f803e0144409805311b6241c0128309121e18ec04088b306620cd444b885d0bce087468586b70ea21c5c4754081920e243c01283090af501463de801f120e236c48780892421007e0118053049a007c06385252736236c48787bd102607a4029857d09fe00941848051010223fc01488970bce057c04491a1269a46ba040c7bd102607a402980ad004a0c241a481610bca133404088b30c7a1a6439686d702461d2c2e086ab05ae21ea040c0250612014c19788970112468486486d280a3243c3de881303d213fc02980ad0f1214041a48533004e008c297885d01020d2c1028649010e225c0af80510116233407d88ff02f217d40f18123038a1b4c189920710f503ee102834b10ba243c2808533002e139c2df88eb28e647b2028c15f03d213fc02980ad004a0c241a4820701a24834334866b21aa1b34382868b1a16325c92191bb0312060c110805104d6133426f81030ca61bfc943408783d2014c01488ff02c213340449435223a46ba040c85d121e1ef440981e900a615f427f8789004a0c241a4833b116600a431e869911fe45fc36f86d70db217942668081010e1a4436a870b21aa1d443a586070c1203ec7a284a92312325c2a285950d35149610787d3240214923e9c053049a50723e8c56527751f2e896879e8f9344b444a47c780a646bc8c7867111361d743be47c58c92457a3d9c4eb02de1eca3e1c05725bd1efe26693ae8f7705dc2f9924b085a0c0a3dcc08924b51ede7a88ecf051e3d620b4c16903591ece0fd90c08f6315dc2b393ba8f5f030c01547ad837e05523d5c321227d173631e8569064642ca23bc47723f6173414247a780e64e0a3d0c6390ac6480a3cec10105be121c094933f06a91e6626a94948f2b011493345eb805e2a9a007c00f0bd505c6007817082d3003c0b445c7801e171a3c9c00f285d1e36007918a84e7003c1394787801e4b323c2c00f25c11e0e00792468eff003c85d4771801e383a3adc00f20ed1d3600790788057003c0154535801e14d210cc325262e468c10c4313862647f238bc5b109a2181a386c2370486377a37acdc9047a3af2367c4c323bd1b0e79182351bcd1afe10793e88d7712d4a0f45298c724712224c63d0a5108c622482308b1f15e42c7461183e651921ddc3d5077509fe299827e8c170ae488c45e38c864eb22a5c1f928b9146624d93748a2b0fa4861450d80ea169a217c00f049a014c88a437b806a4fca13fc5cf04fd0c062bb934485ff11447ea42c980a6087442442c782ce478215dc42f1da10aae05d86b0843f02342b390a080bf18fc02f416b80a6093413241598af218fc0b590f0804b0aec0ac80250556014c10f821d0c161fd210fc52f0ada0aec01282c70556087c1078f690aca225c40988b3235248648b042bb80a6083c16382bb02b2009415582c91112136c44742c98a5e15b4029821f058e093410793d7013609920acc02505560b2417f82c702b2404c7f64159843e0094164888302b2) (ReplayFast.packedGroup 6 0x122c81d42b786060cd418485010a0a2f1c5af8bbd21b64ef2097c1e1060607740e78631056a0b54199833504a212ec0eb814d035a026c18485010a0a13dc28384c112ee2d6c59e8bad17722c7450381ef068618f4a0d8167015e04bc61341e1a4de0782134c14d19fa308a0a6c3030c4618c40a682b924de17820f0c6230c6217820a6c303029a068c12884bb03c2134425e8bcd090609a493f840484d3141c2818bb50ac22f5c1808a1683c30c0c0a68caf03460c240f084c1062609a43a9875f0d9a1b8490b830903ba18c457a856d16be14ac198926516820b548fe8b2084d30c0c0d18caf03c20c4c2b0814d0982141c5d88bc90c7e43ea08ec013004204720f0c5030a0e2eac2828bb7060605340ee84f70c622f0c31d81e10ac215b42958bc10aee161c3a9875f0dc20d6c5ac83311676499492f82d50b8a2c6a0f0c303029a140c5e1863b15de141c5d58505176e068c0ee84f70c620b5c58d83470b8a2f042bb8565211232746288c0d0bce0a3c6348b3b05e632120a6c50103c22f1c2828bb901ea0c0c18481dd0c620adc1348b5b029a2bc41598a0705aa07c40948b1d05ba1ce43ee414d8a0207845e3826916b618f407a8303056e14145dc8309029a281a134c50103c20c0c1988b3d066a2bc40d18caf0a062efc18981dd0c6215b4295855128f6499416882cd05aa128458e826918ed0ade0f083030a020adc5ad83af066a2bc21d7c50103c20c0c2408503177e068c65783130ada0a2c311863128f6178215bc5010a0607845df8303034632bc5e385e50a0a2ee42838bad061218f415b8bc486b30d0c05785d503ea309a15bc343062613dc2bb82b71812312c11a856d0aa6319a15bc4a108ba117c3a5861b0dae1c2483881b9081907861ac8caf0a0207841d78b0119260adc684845324fe32ea15bccaf0b7e312c2d0828f18f907861ac8caf0606140428184c515f216c41e2833103c232bc15b8d09087649fc66442b7995e12ec15b85dd189a0a3c63e843318fd0f1628183590a02131457c8b63078a0b7c50943c58a0614042628af90b6232bc0f0c1e103ba073c0eb8c93193e10cc2ee8c9486b332bc07a83030612077428085050c62140c19a82b305aa0f142628bcb16c6284c591863d03e2121c0948358878b14041d78b6914362c9c16e8c92829b07c40a6430383ae12ec0e781b1035e094404e83c5179a32b403f92510a06141c1e384d1097a120c5da839703ee02bc18183e30792144a1f1c64328522d92181c62b03ae140c57e831106062d0a1e3c1d7097609441e28bcd195a49441e384c107c625ea181ce6f06050f8e2838bb1015e075c0e781b100fe188c86d8cdd16be178c1e4c7410cde1e921e3c6230a062f0c194832315de509c5ac43c5995a0f1c1d7862b0a020ca419183170792128426283c515e22cf48ab94208793188c280850315f2509c5b143c78976073c0eb8ce3035d0f162808623194e0c5c1918b3d09e62d6a1d7c5010a0a140c5e88bd5083a2f1a1cbc97509a225fa1c7c2dd162d0c4e189838f22ae31a4628823d18690e3e659824305a10df66538c7703460a6460e4313981a2fbc604823709422fca168cc430942312a166cd09053631f2164c6972341094612885010a060b245d18ba9098a2e72164c2c909a212f45d242cb82524442164cba109822e6a12ac52b0ad509461288cd707a232e412a825119ae0f648d28c0484a30f1412842bb803e2c0214ec01117d109561288cf707ae335a128c5030a0e435c1e38251198a0f8c5fe425187ba0f7c606424f89aa1dba123c62f0c4215fc0be85e0841b18ec8ce41c3841a4e8c16a861d086d0626247849313e905f62de853482d7067c84e41598a7a114c1ee85fb0caa1caa099c477026611e200fca37099a2be200bc017003e1f02040c69f27b1007e00b808110c2005c012801f03ea07a445b83351029007e00b8053049a009400f889b065e099200fc017004a007c0af8815066a05aa00fc053043a02b4107815918c6014c1a48211038a048c00f82d110fd0566029821d004a0c2435c86d30053094c30b91a0803f049c3f34017803e014c126826500521ea43de85650c72014c2bc80810f2e0094184832f066a1e7c00b81c280531ef42b2863900a615e40408797004a0c241268265065e0cd43cf878f09be070a00fc3af0102007c012830900a605ac01483350662217442482c90aca0b1c0ac885523ca2162014c3af0102007c0128053002e00a4197817d0c72204c44b81e9011246ac8f1818882fb014c123817d23ca093c4098897120e02248d591e3226d093e012830900a615e42b2914903862252123c053048e1efc0b08565286a225c9a88688848f0094184805310260b1c3fa417d804a0c2402988ff112615e42b281c28053009442e833f0fde18e42b280290f7e215200bc023002e027c00f852f09761d1412883bd0ada10020bcd1c30da5047e2b481f728ed045e044920e8207135489f40d39b9e384c14d8dfa8103040c0698211022e3e3c77681790532047c04041178206084408b811f06fa0a741588ed8822f14bc2b6811682f3083c74641178206045c35f4103842223cc01280230a5e005c0be82db05be21a408186ad0662093a081c17d05b621ec069828b004a014c108820f043a040c0bc92ff05260aa472d417d81a609540298211041e)) (q (ReplayFast.packedGroup 6 0x1c5e2f683068e1301043d34111828a0442369c1451d491b461e890388d831594800462194fa13642608a748be318bc31085e08bdb17b42f846bfa09236ac1d2900a85f30be41f142fb8ab60bea35cc5f321bd181e00d860685f70bec11546b7860e0cf235ad349290a2822357c10907391ab60fd81ac826706d409946ab88aa117a34dc45f08b23cda0a6cacd029a277234cc4d9145d1a5e56e89ed05b62c4a344c94b122e0b744a342cf859e26345ab848b16b50b3e1678491090e2d821cbc397097a13044bd467583e62472339c4d121b917c62f885348cab0ebc076c0ed210d194e2b4922a8c6f2d7450482dd163d18c62e785348c5714ac14445598ab20bba311c71d0c2106362ae8e2102fa0632307cebb2031181e010813a85f30be40f146058b5217d22edc32d13c117162ed814f0b89180620f856c8bd7257c18b89668bc742347fe45db9a5205246c145c5828a3a122d2cd6f1cf23ea22cac5a50b2a291a2d2c323064229721b2c44f028e4bac1b286ed0016198c2f5459d8a8a391a292c5251fdd166e7f28d8107423f7a2cac32d1699161e06c80d703c515f62be8587122e0414489458781fe0404498457d924a254c07e89388af743e414181310d2515be2bb93da8ad70d0499582be8a8b0a941548f108a6714fc64d452f9e16412c14d8f9a8a4b0ac474145039c62073e82482431e15043e281810f1c4e08d47b9410f846e090c6f840e1801e12da01ac0e102fe00d40e78675021d141e1208505847e38e2281cdd51e0608f476645019daa376c11e8f1889ef13642608a5689df360c1d08fe6894b1254a1644a38f06036a0e1c271065e070a250d20322aa43f2241c541267111f63b88479885e097223bc1390859118e0c781e288c332c414d8c7088bf117c2308eaf08a63a2a230c43b087a3a4a22fd3c71d7101ee03d81e288bb4c7c5b9856917290a6629f829924c61d9c3539196886f51ec2b64433886610dc0a781471c8110de69f81491a4510ce9f28d4a821304243e1437182120dc220fc10929111036084909887c704249c243c9821251d21e3c1090c010f1608493ce8763042496a43af821216721c3c1090b350df60849206816f042405b4359821216921a3c1090efd03b608480ec862704241c343038212424a180c1091c590bbe084863683c704240f142cf93ba120c4ec427f8b8e1782134c1090f860e6a0f0c5470e9104265f3810903c10776005909e821304242ee8ce8821309a413f8c49192204246778cbd00620774280850309de0f3c95482cf07163e8c1f982ef251251f45f8824319a10bbe6488c490062077432f865d0cf61a849ec8c2f255e3412167c1dd19760b3c60d865f0cf64aba134c27f189232440a781dd021233bc280850324f213bc27883cf034a4aa41348bfd047e328a167d28918a909a6134810919de140c28084f1022a420a166cb85056f120c24889e6851b2dfc5bd848b13c909fe1d18fa3199d09a60ee85010a0a26bc4da848313610946010822e83bb0774648420992320b6448e41dd83ba08241458c23054a0a446868c368413082462982a91821082615282a71865077631881dd05ae042467785010a06082412882a7053e3282128c209021233bc62982a324f230f2104c10919de41b493c8c6f186e0a3461e41d7856642c20e7c6ef0e1e318200fc01f09b2130451a412f8a820a94097414d85b62c2a097cc13267104b649f893b098224f2095cbed0a82465499c4109821204b4095917c825b1404281804b025a12f42628a7a825b140c280804b14ee1344539412b82121404281812b14d629b2095c5010a064a0a053c5770c7e44f4053858c8213042466b812b04d2042415b82510976075c0e7814d035a05ec1e7850722ae431c94d8bff0a56440c0968c49025e038463382371a0904be01e854126721bb433f810f056231b411b8d0e825b332465d8cc5187e17ec3b2412b82120adc25d81d7039e05340d68cbd025610fc22a8cd917fe32ea095c4bb03ae073c0a681ad0212094409583f119ad04ae25d81d7039e05340d6830302120adc09782510136027403f8507025a0824624812b19ee08dca3d8b5f25364c9462f42098a022f1a096c4bb03ae073c0a681ad0606042409783090a0251ec94d8c4319b60c0411b8af118be4c441be410998920adc09785010a06042409684d1098a2be40808a12825b0adc084812f0a0204b45808101143504b608484bd056e04bc2818afd0202140c50b410982120b3408482b7025e094425d81d7039e05340d6809b00fe0c0c18485010a0e128425184a5178e04ac096833115ea2ec44bd8b4105320bbc3698671246d04b656382b1054a31ac64f412b8612190c0958ae71a3a254a095c309054a107c36f8671176248dc4bd4109856e00ec104836b025e094425d81d7039e05340d6809b013a025c181817b0a02141427b85030a0e0c044bb8af1175a2efc5dc82a509420ec4252827f16b60d64094812d02562fac084427f8a0a14045dc8503177e0cc459e82cf163a09fc8818c928603094425d81d7039e05340d6809b00fe140c28384c10c762eac4ba81f717820b46057857723090b362818bc2856f0534611412f829a078465e926f025e33fc6148433184904be18181cf066a094425d81d7029a06b404d85010a0a140c15b812f177e2edc5ac8a05072e) (ReplayFast.packedGroup 6 0xabc72342518ab60bf412883c88973003c25c47eb8fd62cb4524411783ee045a212c3c3084a14d2450d2810be64eaa2dcc5690b7109a608481e304d202fc015489d9eda3de47c0407b80f201ea44dccb52552311244cc2371cc1203e8358689802a4bf22edc5db101e261a2edc3210bb508261048688912f2a9410e8b40912b36b42208da491270ffc444d1651bdd13be2778d7911123eda063c01d018e1a6a405caab1016274416d8b0691230c8c910488fa18a18422ffcb5516320b744fc438f871e2d422fec5fd1fb617fc7eb488d969a27b416e8b12901320245b4480f8646264a2fac2fd0be91f0e030886c8d6f1f0c35b45a98b52203a445cd3308b236e2444c3a11f850c7618e93b712651e5e93d87972589221e0468091127a4ef449945eb8bd60c8c4b3830b12c5220e0f4892a90d307dc0f689128f8f3ecc9548ee68f1f1e3c43487c690db21b44f08317138922066bd82b11a4d213e1d78428901f0af493082c089df213c4078d70859b13bc7f0428d859a0a3243fd4070731205640a8fb287b70f6c7e2487d9aea21ee0a38e7c88cb0b94232821290f321e4048808d127121e6530808912e517d62ad85f488eb11d407640b9840602e242bc8571f1121de107879f02fa213243ac36105f60bba113c22704b921ce0d180a290df160c437487187a640da42acf0b209208dc7bd47a590aa1e9412082371ec9215642a8f1690df031412e42cf844a0b3a436c3230616273a435c011289118c631882d2840f37741038ed6869f154c3238363069e3e841e448698476090476348678ba61764300484393ee15944fc479f8aae156c189447788ee4a02072c1a72509038e9b2928501ca038c2c3815a8f1f1e7c775468f8d1e210c3c78eea90cb27ac2b289ec90c74c845a9478b8d360a22347c8430f16517a2ddc32d0c72159404884df03161a3c34887590ef24512242c485140d16d62dd85230b6919de33b810a8f7f159431c87be90c31b743ac884890bf0ab47d3430181ae0c0242ec07510b709649c348599eb23f3411b8ee690af3f3c14d8ee690ab3b4c11d8ef2909b17644264853899a25f2428c31b220d213e1d2839f1ae521361c385be9097122424a89b0909315942c548478652159420590ed0b150c162bc933481df03bc18248458d360a1a421ce071dc6090c7d64841850a06d458642018402191c1b147cb809613443e5483f80da3dda3dec52b0ad9141e25e84d1171d141628287bd0a0d101620283fe907b0ab49d845258a4a3bc2167c42f06e9006600c82ce9077159490147bd848a275a3dac7bd0f6a090c1228ef09073372c9e94837885a117a41ad00d05363e62419c5790aee289218fcb4f17420c7c56f48318c7e18e45e3482f986210520d5c091049106860e881aa832f06840cb81e2905b19141c5851a900b00940d1944e832b067c0ca81e28d570a1c9bb83b08d3703ac402445f8d36117c22b86aa90574b9c2958e86879715541e5482989ce32022acc9e515aa03f452a45558aaa1562413c4ab08550ff627683fc904b0cb41908ad0883f191c135434f869e172c20f48038c2e469a0c4c189100612545ce482382fa17c2317c4d309a229722d6c62f0c5216b43c348218876415a0d5c1c903551886284862086cb0e941b2481f874651f2165c48b05951ee619087b88b9b13242e647a189921e8240ec32d28d9206e0f69064903300fc917464f8416193a40bc3211a61168e18c85a28bc70f3c2f14815a73e3f32409c59d24ad20467d98e7d08b23f3a3adc12b200d0ade24782b685ab0b549b7875a8d5710fc35590148f1b4dbc3c6480f87463ec2406cfcd1f660f747e5414d829a20344da82d9137d203616e82df155d202e55582d905be26ea404ca1b05ba2c9a1c7c38f13e9201e58789e905ba2d22402c0ef03c5200e0c489ee8fff47340c5474d8e9a11ea3fec1f313a51fee247898c8d373cdc34d910f08bd1fe66d481451d451fde02092a68feb025404c802a8fe7044c08a802a8d0304a40aa81630d011fc6925842d0d711fbe0ca85868f3b07c43ce4035887e00d23f6c74914560c8c51d47eb86160c8452147e5812a02643f247e9885a0d5a3f3cc8718b208cc61c47e5869e1d6c01581e301de0b523f0c4d914a91f6e31d90e88fb3026c356cc830d591f5e2488b6e8fab2d3c9de8b9c8fa73df411a8f0c8f9f3c1c6eb47a99c6e08d47c046b78f523532031c03100c513de0d186b706810dbe1b784f7271e29723e6c2371a491f2e25e8a768f531ea46b147c9a12208dc1208f628f8f3d5c77182371f591b0e3618ec2860f0cf41a08271060d1f0e3e18d3d047635023e1c237048235723e0c30326c91ade15986b68f7b38d4787823f1fd9141e6ec85071c2d1ed66eb82411c291ea61198d848f4f0a9c64447a5a7c23e0a3d1cf7f04663fb23cfcf5b04663eb23cdcd61046e351a115c55b04551e5e2ad82ee8a0b3fcc2828f168f1f08fc708478b8482090c703478984863eea3bfcee71c16090c7e6476f9f5a381c1f08fa48ecf4fe43b3823d28091d9e6e782371bd51d965b8913f16891d2e3a58b4d062e2caa3a5c32306162cda3a4c31b064e0ca452745a98b520af22b8c54f0ae11ce62e4813a8b3b16742a2c545054e3a9a397c1ef12791cb680691591d11101620284e722711cae17982830a564b1238ec0210451))))) (q (q (q (ReplayFast.packedGroup 6 0x9ca011c0230179077e0ef89ba83a7074c17c44d78aae135a31ac0a5139d18ce019880e898f131c39c41ab865a06aa2e7c5cf2739094630e82508c5b080c4164347814a0d1a116c22d22ed143e268850e8a972354284854a8c4b07b4441409f8082027c231c199014a118a180c0a506010d3e2a7834e84ef084413b4525a89e1d321a5c34b10e90946314825081c7029407143958a4a0e52310c74706921a5409182d684e7172c139450f83e6124428745b383ce07a40f5891c89ef18e444244bd9a3e358411a8d46896f23dc828447b806200ec697435189a22d1a1a6c2ff11650aae1478f9e83b71ea478841d583a6072c0d641cd8c422f620cec4d910a5029662280a50c4a07340ce81a50a35067693f8cb503b60104607938102360f3c14592b7025502960ed8cf9033a029493f8cb50882307c66f419d988a076c67c807f24fe16cc63c927f196a0a6c09583cf014a069427a40a5a4da49fc316863503aa0d441a5834d0ac2067418481a3014a27243b482ab096e0a2c23d84bd19d511ee23d889a833b076c93f807f0b6618d40ce8573079e026c1f8889b055611ee43188ae869b33cc62281d524f618b41a584f7048232a2188c1a507ea4e020cec34d06960c440ce41db8bba1f9c67281db0c660104933811b252611ec0d2924524fe1f9414647e799ca49ec62b828b057249fc65a8c45007e2fb435286610fce203c5ee823317bd27261a5928c8bfb17f47d78fab0bf63eb218bc31128f20c5c1918ab2937701e44dd44118822096c20948338bbe175c30044d784b2161217cc1d103aa0be225fc2b3139112f625f84d710664eec25e44d789ae12fa509ca13048609046f04a139e6208fc6f343db9f9a0f6c70548858af2159444249e789b64eca44ec89d047a46d205ec5350ee202f2303c60700f527963238e9693af165c94e49cf834a038a3edc4d90fb5272607382110946066c83e4111854a04424e2c53f00624a92407c3a525110c06180880e937f0fe42b9487190e241724ddc5a704b60bba23ac47503c526c608a80468e73058489443ad86fa1ce2106c1a50f81055e1d6913c827b18ec106813d02ad07063a081bf227504f60df81bb038204f24bec129091a48224b3c39d28a1259631c856321f5258e24d851c92bf02bc83a81630cd1251e9f786df0ce21c2c98680d0927f0d04741493d834a0c020c4c18916dd1e263c48ee49277090c77347898f123822169d36f05a6168429a48c38b4e230a49acdbf1b8e08dc6de49339b62458248cd3b90b1d24462c79133242d1ff63fe8b5103e227d23fec1f90ff9020635480808c1318f4304490fa1b24122164c345015a0b22238c4e9247904ee238813a8cef00bc33b490d94b624d4529852d148d21ae5c08b4716ee14b44b4486390d60e6a33ac8630ad219d2329c653136a07c4566490b8136038a116c55b04590f5e1eb8ffe921315e49dd49079e8236ac9f38f0e920b01d48ed44b18962473c38b413b80ae04ea481d055264524061e8812a8ceb159c5b5465383e607e44d344cb8ca6210a25fc4bf272e132a26bc4d70ce917d61ac85f505dd23fe3f482be91f7013403148f9a61e0b0247bcf81046e3c4247acb4b277a2e42478cb93277a2d32477c2451a8123965488b31170244b45c148d9856a1c5a3f6c3a11d291d263a487ec8fcb0e7417046998d321f9446c469995ca1a6457046d187ba1b42470cad915822b5c3678a2c91bf15e468348dd8d8e37b41d0810e91b721bc1cc462b85e618ac9a748d99476135c58041ab8ad206aa265c4cb17a519d62658b63176607ac3d8454b8a9619d246ac54b11aa07bc4b2488383ce220a46bc2371bf123562a5867513b9144e31d85128bc7178c6f748d3846e3d7a412c3cf09e904ce8fd81328fdb20943f648d19bae38dc1588dc28ceb07dc33a48cf8d124d923edc32d0fb5233696989868fcb135426f8a36899f133c5788b0109b62b82267c4cf15be134457244cf899e135457a42cb8c7e0b2a25fd39714f112f652684bf14950bf617e84bd1602131457c42d18c720b42113c63d286102f605e822684b7155c12d418d841e06322bdc5a10af51a0624686808f9707ec3f24623892a188a23ecc990f9611f217ec2fd15e122fe42d88be919720843ad427784f209da463c089146d231616b81d904b9230e42d82ee86230c6c1888329165d0a0e2a8856c81df0a140778282836713b40d948c1817e1ac245fc25105dd22f60a4814f1a5d21a60f9886888ff22f445f847e84b7096c9ac48bf847e08cc6f948bd9bae3b3c11c8ef0915b22b47fd485f88824fb2151c85f29220a8c1538ef090bf524442f8ee691770e7420948b79c8e3c242228f1091673ac482f844520a520d62e4935c8fa720d477d44b98fa638ca0b8c17109711d6e3ad8f0a8e9b4a14607874c915f32d46658be28cef19dc03348ab83964afa454c033007a348a453c8a717051ebe0c9886a88c311ac21640bf817e1eba1e4c69b079106762308c3a832706740c981e29043411c8258453200d0e5e1cb895484630ebc88040d581aa08c217ecaf509822bba06ac0d51042114c17e482181aa208480d44bd897a134457e48a789822df2451cba1169e0c3c59c42319a6a08c480f843520b111f653d84c514e509de13b847c907b022c0674525a11622b217ec43d201d0abe292883d1e22) (q (ReplayFast.packedGroup 6 0x13f437e86ef0ca21b949598392889b300c65b8ce70a7a113437d48d985063352461c871050601bc4618cfa91ab13ec27c83d9287d234e0a4872309312336374817f2895230e6018cd5196e14f422c86fa90e30a0c0378cfb18063354438927319d921c627d84f907b25104380873524fe308422b943e8df70f54a2086fb1a0521866018ced07be32da139c53f04e5211e24d864504d501be67d91cf00dd20fe60f8c2080df15cc1e783f107f20fdc6318cd5196e33b403784530dde1b9441ec483188d20ee27f84fd009e0e841c946d187a6510a0a5c2c5051e052a1ebc6d107ae40623c5c871202d1a0e2ad840c8d0319149b34513974e4ef433a406b80d620fa245c4950912280a20bd37b15c615a4581440b9e0a3bfa0d7c16d066206ba1bfc1f528290d560d390f481172a9455180bb128a022c547815590c21752045c6470116267c05d8945154a2a8c0aa942919ba13cc5418309151a179c1aa8aa1152201841bf808d22be2a621bfc565019e19ac359875104960a9c2054355954a2a8c0aa864719ba15942798a8d0bce0c240fe9429017625144cf81ef229240048b384bb153e2a640b78355203a45ac063435581162a94551815528522a0c3238cdd061213cc54685e706aa02ec4a2899f03de15948008a9f22ce2a641e1837e86ab267c16d8a8b017625140f78267052642a42058a9d0ef2122c3a1851282ab289c5528aa30c7202ec4a2899f03de055455080890aca1efc1688a9f1536479420b80a30ae62a0c08d933282ab02ec8c189448117022c55080bb128a267c548849502aa5094551415580c207bc39f87410d0a19bc0aa81bf0b9d068607a81a08117022c5478355133e02ec4a281ef015e2a44030868112c62a721aac08b151e0814323899f0176251454d8a9106aa2a648f28aa52136457c3a28a9f0936289c25d8161153a25f4028868286ab2a4455183551549129641e867109490d562b18355094b1d742c54355817625144cf80610ce20234067408b817625144cf81ef11860d5436d86df0db21a1433886d50ea212943228a9100c225f454e849b20ea033c54d883b1532022c51384710f162a9241dc49b282247945138519154a2a7c20d84a68f172a7c3d08aa2894b267c55084a515210dfe2b2856d06fe211a30cc1090735105e32480bb128a509c87a8a27065e07a45528a8d01121efc2b28a9f22e6479426f8a988177098405d42d9882e26f416c89ae882f0b7c16e8aac81771e2c5518641133e07c446688d3228e2a8436c875101762a64640882909762a7c41d8aa481771e2c4cf81f11546451c36e87590db61c6432285670f62387454d86190aea02ec91d8417246212041c692531539234e4cf878b277a125454848cd8f16230e1918aa4917f0c8c9dd48bd8aca449a3c5c26304c22a3a17fc78b05fe39fc75348bb926a08f41218e3e91673acc6e282431c9122be4628264913725345698ac119a62b6a3c5c2ff11663a9c21e8ea8814b02943c54607814a181a419c0a510652266052893c841b02941064475814a11d203dc0a500f52216052890a9107029446147c1814a1f022fac0a50be921f605288be8463029411847af814a1eba0c9c0a503250f2605283c8909f02944274269814a09a2128c0a504a12136052884c908b0294422434f814a0d3a357c0a50d5d21de05288768f3f02943cf43cb814a0f2a34dc0a50d35065e05281968c03029430040ed814a03b20cac0a50329155605285548fdf02943f74587814a161a084c0a502110dc60528370881b029420643e3814a0f8a1e2c0a507890ec605283b0875f02941d74387814a0e1a05bc0a5016d0d660528358862702941894303814a0c0a177c0a505dd078e05281e2890b0a342428493091a2ee2242c4851419195605286548d9f05843674827814a063c3f9819902111f769c688bd10f91e1e052820f0f3e176429a838704b231ca23ecbc117922d747748a6e809711f4872804b24fa2f0a383c4550fb91aae84380a526ee0eba063c0a50d560084063458d8112296a0b1c577226a058c38387530e324d1c2c645cf83de467a1e3d2310b96191410192f50176259c45d83c722a218a42bf882702fa173c3c3487583ea15dc05789470a61219e45e938c90c707cc0f38a6490a7086c9aa482d82363a0a16ac1eb13a509ee00a827b05a920ae226844f1d4d203e05288668fdb236419e42cd859a1fb41d1839f1af91fb67ee83a51afd104690e916508211f762298ea68d0f1a1c3ee8ef904863fe23eec23f048a3c6a343cddd1c7a090470d460993720c944c245e5899a179436c87510aca18221b5c1ef0d0e4822174d0f30fb9029605282e885db0dac03682ec814b4a4405245b38b664d8c466469587ce1a523f3c3cf0ae51ea606f8106814b0294174d0d324d9029603f80a505d105a6013801d022605a23d1c29324c508ee11d93e2869b11ac1a6443f895630c21a6c8270042513217fc34d05fe115c21f905686d31fb469741e186d2078211dc23b0482234a11dcecb04763bba3b0c7a31e1d11ee75288991c8d00be23d8e47005e351a1a5d37f06951d3684085650c7243aa39ccd1311de35320e1cb1103862cd234ad0850026005441545b98a761c3c3b0856927d9155e938800b00c50be615885370b2e1114211870f0ec216e2139c6a30e9e0ac44eb40bd8832) (ReplayFast.packedGroup 6 0xbd442280150262161c0b5442389be1ffc8b043c5895e0f1201cc039006600fc68943e187c2151444043e19a7e4b94691410587c204144c4442188fe473c3da43f1a07e412c2228ea087d704a423343c782c6400a16ac84b2781058e3f781310fe9048e26889ee8053057c10e80288187159405982d513a60cb406191a70c2e45ea061c4dd13dd02ce09180c31492262c0598163147e0b74a1640c384c6262c0598937018602cc1f58a6682c702cc284898b10c6048c0b180b314ce18fc131825f126e477451141638246262c0598a49285a4ef416f83090fd635ac5174123a7aa02ca061c49114c1021e35880c3010d02ce532812314a2262c53383f11492108416e8a3f2462298c246812905be28bc1308a23100229a41e38a5f016615940b1442194ce262c1f88a4923fe1b743ac858f04c2288a091ca67126e2944534898b07e2292432084231446048c51f91c109262982091ca490272172c16b842114c6048c517848d05be0daa211c98b00c20fc4a158a4888432924479826704e2290c3f5844928321b5c52f86cd10a621ba1f8c3f114d10faea3183ea87e3097c1318a23126e02b42bc90810eba19c44c585cf14a10fae12f8a2287cf10b409c81b4820b03fc08289a887c303fc0808a2c87b31a0c29a43d795ae23840b08a2c87a711bc24e43bfa7ba4ef45a943bb95ba159456d43b39a42344c1208d1a873f14fc299821300621f3469b43938a7e018a1c8c03127bd0e2e6f7856b0f690e1e01d8386833b36b42fd8daa825b04b40ce897f098626021c3c5330d4a19f434f870f05621dcc21184cd21450c5e3a49223062d0e0e29e93f087030db41d8802106e21a6a088d0431e1e3f34752900b022236aa1b8c2570451014e12680530ee10db612c937e8003000431042c980020b22156c0012419071600081c48303000432b41378002186a04fc571081901ce99b834080e32e4c4b68a59169218f4021c7b9037a205a013c0271726296426e8b7e804f18bc3f08b8280130f5c3c54003870e14d2000c383188e2f940008003089e0e940a3800880070dc465b400198420ab40018c21004e010400080730332303a000c0270086167c8808181002e03a4020800100e200ac02a8ccc80e7009c021859f2202060409b81d100e6027a09bc0270086167c8808041090200040f18475026e11cc29283471882068c62e8233194906060748041181e20140c781990fea1e0c09b81e280072f94001814f191d000e0c08c47007e000c670400989fa13e43738818800713f427c8435092e13ec27e871f0e461c3c374836d0a460e02000c3bb0006000467a4003879e0e2c1b8802709fe13ec27e83f907e232dc6738ced19aa0e7c22380030a42147c1d987150721000e27f84fb09fa000c37e839300120ed21ddc0010ae633d2037d013000b1e14037853480030eec1c58371000a010c65b8ce719c22f9429c80010b3e20ec66a864d0dca1b8c97583dd18422fd467643bb87160dc44778cbf07462f82000c4ff09fa14e41e986d100061bbc1c986e500010e2e2ee804286e34a440134005804e4a4465b84ff09f613f41c18435073e0e2c210836d000a0dc21c5c4ff09fa1c4437886510dd20e441c9851f25650e0e1c5804286e3002c29188b5072506061d28be4804f009c0c083830086182c6104181804e30841b88377008613ec27e8861077e060465582b90776311c67084830dca1c3c1b685930b7d06061df8ced06e20ddc4308c0309f613e40c083eb09c50eee2cf83ba877f33b40138c2106e2010c21d8ce10b3e0e0c1ddc2b90b7d0e0e6558c47047e300a013cc0306e200e427d84f9070633d41f0802719da11544668aa8804f010c1b88027089e0e2e2ee8ce6804f010c1c58ce118060dc41c18cf507c214e42cf84ff09f61bec66a8f97253212ac013842717360efc29a438380860e2c6708371180613f427c8383077633542ee83d52882339c6478701089e234a1c1cc0306e20ddc430838287770fb42a892e700423e5a1c5cc0306e2110ca1e87130de21bfc39986e90ec633d41c5883d07aa430c66a438b89f613e41e7944119aa0fb4a1f8cec86e332dc6018371070a49fc1e783e718420e0e676817f008613ec27e84f90bba339c647844b0292138c24c87210e610dc665b8c0306e2010c93f8c2119aa33d493985dd19da339c22583ba86e311346014311a6e20dc217cc4e902de07fc0d642ada4fe32da037c54f0625010e2568cfb1806010c03782ad19c20be465b8459107d0be62568c030716010a156c441088a32dc1888c2080df010c2568c0300de0e2c65b406f808633ec0378cf50a6e12b460184fb188e00fc1568ce105f20e0c37286ef0da233541f783d885f30ab467083cf07a6335421f823718c50ab601f84fb288e442c17c85b918420a6c1568c7b03ae32aa021ccfb00de33d467688c3008632dc1ee84e107d71cd4374883c808733b4461806f19ea33ec2568c03008642141e783eb28723352461c06f19ea33ec2568c0308ae30846238241195621c60d180e2895b01bc67a844d8486311a1ecc4ab17350eee03684ff09f60f64a1d88d4875f0ebc1188c4f08da12b4177406f90e232dc4618c2111b201bc67d853d0df611041dd844d19c223dc4778ccc91ef1ef493548ef87422f92037c06f1805113646c887100de113467d46fd89fe))) (q (q (ReplayFast.packedGroup 6 0x207410c821b0c961a7c1cf40bf817e098c5ae40bf86a609c2058c11b0d6a39f2047c263016207ec04d808f02de13ac0d887b3017628245ae81f111d62f2411386d721aa049459f8339279605a408a8baf017e0ef429141258dbe1c2c27580bb229a184c5d783ab237502c60478a0916ba07c405d824d14de2f2411386df0dae1d0c36691ab167e04948b2861309ce2f14058881a824b023c05d8a6f17922d7450481f1044e1b5c36691ab167e05dc2f98c8d060e18dc4148f3501632f1450484951701023e2058bc114de05845ae8321017628240f8834911d22f2423e822707d6133404786df0dae322c34890d5047a061468580f705da049405881c488172f045ae8a0908162e042218b3f0f222f245798681178a12542608850888702ec2f486811789102e5ae84bb09da2f142fa8bc8861708b43f842718c6e282405d826316ba0b7c579830b04e229ba185ca0905be2bcc0f8854d167e2f24185821d044e1b5c366935504ce23ca138c26316ba23cc1338271179224cc59f426d83ea03241a9863714120b7c57982650b964be416b88f303b2099c1388b3f0616014c12e8bc9043609b4113431f83e612549ee431388ee117a178d0a7073509be415948e834312c419e419d8c4a21a439741898b86151c234412396de030c0ce8b4f034225cc0308b9f0c82048c8a580b2824706844b98061173e06745a786411742048c0c491c1162a172c2a68b39114611242f394190dbe1b5c5cb86710d9a173c28881bd01160bc42c1821b1189062675a8188824706245d081a112e601845cf819d169e2b7c18f82df2832238c0918b97015a1204246808b1732160c423851f062506860ce8b4f018607c45cf80bb0af22e8448188be833b06741318972833b030c12f808b015a2e7c2e786710eba1df45d04189973e2e7431f80c30c221d043378189033a25cc2e780ad095106761318189973e2e7406181f3031206744b980bb12060c120cecb9f173a030c5a7819d05ba2c542e581890faa0c2431f86110e8219bc39f868503e601848c985cf00fe06fc0a893fd03420b5a0cecb9d031250b2033c19d1b5100f68d283f304de06b2005c6a717da00f433f81070016042c221844f08b21ea433183770816352c98e806688170ddc2ee8f9f1e2a353c2d585ad0816019a002c5bd0009027e9b6809e8c5f1374044935280a3136402846298b6247da30ac8831bdd17162b582c08b5b11aca229268840f4144103824311ad16962e285a48a9b0ccc6b5453783fe189a280c1ff09364afa263c3cf0ae61db201bc857006e4c4a00fc2bb003e518c54444a984be022a21ec92d125e246c27b8914884f06f492043eba2c21c9c254420b898e1854105429385160a3c2df85a11f3508ee4da898509b226e2110d2a90475034e15580d3040e0a4c11043ad8a0214dc11b82431bed0e469d4932e85ff037c162842681ab035493f82fe81f70cac07d4387887a0e1a105c48707d505a600a816883c3082c0f04371802616b203cc07906e100fe01f839084f7008413d41d3838e074a177c3ad05dd0d3e2a6834e83db07b43ed45a9887616a4206462186820cf417b82be8a471ac4314915c81a7034c15585231bb9185e2b184db022f200c9dd4051822e46b40de80510e790dae044913d224248da091c06111c606fc1b540c3818627d44fc81230c42210c06186170ffa27d44fb91270af209844cd46218c2e274c06189f513f227dc490832323f227ba30bc0c313ea27e409180c313ea27e44fb82631242460c059946b285226aa28dc32d03da13642b288bd0c2e5232061c9f913ee030c131825f124243d44cd8579015a44b48f589c7066202ca061c9f913ee274c06181ff13f20c8c4fb856513de18e4322851b2136489425d849b13e627c420e861b991606dc2504029805219a2307c04f249d182e3638767028a11ca2fac323227d16e6977847e87670ecc39c8243047e36121c4c3890b4d16b6010807508f1168e3e487608b2714fc29d90508b1f0a9414f8e8285530aa41538e4c8ae322b4799455989a244fa2a7c1ff09da38aa29cc1f503de277a29bce3b046a3e12292c4dd0b45148e1498dcc8a43192410291190a3509fe322831304fd129e5658ad1094e28aa01cc60f1d763a442289020806f0aac42b402d807200dc6a1802d1ba5147e42688b080534354366802889ff20d414644fd80ea4af444287f689f721dc2f040938b961e32035c0c900d6024a023c09d008d13e62ef843b0bae1e5a270c63d0ef639ca257cc070a6512b625692ca856b0ad46864007829e0b1417186c50d961af433080072511015698a926900aa1eba256c6ed0cc618ca12ac5ad1181041608d8e7d020a1562037c25500dd066e0c8819b03c512ae24d9410892f00fc454403b807a00ec98443b1a69220b21bec26104be255c09c8af7136e04a456781f11606172c47986930c7a089c07586df15b61d0c030848d2662257c57f8aeb0c8a160c437837d0bea17cc1d84483a12a173a23ad13f1342246450c4473917624d472682351cc911be03d887c88cf1fcc0d6445585de0bdc1d8444d81fe26e2155c2a70555112e0e5844786ea099221fce631c9608dc75b443b8bda103221ac689213a11e2213c6a90d7a302c90542f589aa136c50342878e1a1b0a0d7c1fd035d05ae17992c500ea1cac2958371050e) (ReplayFast.packedGroup 6 0xc31d892d101e277c043816913fe02bc19185811bdd021e04382648133146c4c140878ba617642ee886f0b0613ea001c003010e27a450c87df101e177404c817d14361e7c2b28def25221afa04cc003010e286450d809904c6097c49589a1033a44b44c78331139502662e98003010e0c2404c8a1904c226842bc89dd0fbe0c2450d83410aca45e40a692f5078e1a4a04cca1913ba1904495941b0dba1d644248a1a810f0c2440785d30bb21774a45851d15624afc28b8017038e0704092808706760ad438b40878a2e12ec558948b0a3a16cc00b85af02fa1554043820909ce04f44ef89d50aee026209ec13d143a264c2b78a008413030c1c28ffc810f522c00b8086824b005c2e985d90bba13ec26b82470249070699387870fd906c631e90710dba1d6448c90810aee26720b9ca1d1232269209ec63d09c241c450a92cf13f902664ef89e1131a276c84090ed21fd000e04c8025000605f43cf8173019243d42ee813c800705cc06490f50bba000c3cf813d88964afa001c13d004a17642ee8535000616842ba90f515623b844d389850c124f6a0b9c17321ea174c2ee81b103820b4c10441c1836205cc87a85dd03820826a45820883831e7c34988f303a246cc2bd41b1804a203c0be879f0b4504f62ec85dd027a48ec49641ab8ba6270434988f305a607442bd879f236504f606490f5004a05cc2ee92bf0392072c349813d1381021e123808682e7177440785d30bb204c204cc80f0ba617642ee809902631e3c347885d09f502662e985d90bba026416192f502721a4c47982d3073a07440e481310f3e46cc1b190f91396277414582e314361214362830f1e5a239c7f34099943206aca338a1b13ba053404c815512550266012817d0f3e519c4ee8a1b101e09844d094091072272c04c809b0bda05ca0d5ca190356098c13089dd0ed226842bc85db0fa2286a0d5c98f143224ac50d819d02aa27720cec25f230e26820c2c2b7090905a62e985d90bba135c27d413d82fa1e7c2234125802e099419b8259044a000a07dc577219a456a01dc03b1c8903368378daa814f1b4c6d54081a016362c77d8f331f3200c4162828f010215c2047c45906d1022e254805b0116029c536808f01f600a2053c02900b6022c1a9898d033a023c066863f06a626340538a548197032c0c140fb8af202b48f58bc6819b18fc8c1808923262e0a053d331237a12a2047c08b1272016c4bb897b0a3600a2045c08f0052191c12f84f301162584896897a812b0eac053408f80b6191c014808f178e097c279808b225a2cf2047c02900b620c41a9898d03de191c12f84f3011623940568061111d016e014808f00b625ec2548b83015a09341a9898d0c8e173c33490d521e213cc44b405b811e191c8af805b0052048c1a9898d03de023429484a880b7023c323805b09e6258202dc05b0051023e014808f21ea0cbc04a897b12c21d1425d84f7095102fe896808a812b00a41a9898d012a023c87a832f017e2d048cd84a8817f079c31c80890aca46c42544095811e43d4197802914e2016c522408f812a29540148353131a023c05f857d00c207bc12f9123011502560148353131a023c05f857d03de03f404a40bf94e203f457a408f86a6263487a8309011e29c44bd81e704be022c0568089019a2e0a047c353131a00a4047893904be022c0568a5509061df2047c02906a626340f3808f12a6025612f808b24261efc044812315de0b448f28ae6811f0d4c4c690f5023639f401482db04be022c19f808f12ba159404a8573014621e46e3409580520d4c4c6877d0eba1a44479813901f610b49be8974811f00a412f808b015a15e48f5802880b744b4254402980522d74504808f14de016c4bc8b8100c22f2431e914a8053282405f809500b625e4102825f011602b40148061170102fe0478a6f15e60c9c04a805b12f202240f48a090d6a02c405f8b5d04be022c0568b81019b0184066866d0cd61a14345818b030612ec0dd92c70902054205fc2df141102565e48bc5011e29bc02d805112f1023e5048bc9011e2d7431e805b12f207d45c08095178a02fc30840f7893a3f2204ac09515e6016c0478b5d170225e40308bc90c7a14045dd848d025203dc2a68b3f061e09b48c640f79702123402d808f16ba25e45e4863d23822c7a04ac05b011e2d745c08979179218f491482df0db61b7c342874312fa4cc45dd85011789023e0478a0928522bcc3238bc90c762e0402d89790c22018409e873b0e82025414886cd0cde0a8427985cf084e2cfa05fc7470dc2089a05dc33128cd023e5e287c5011d00a602d89790c8e50a41b18a6f06120cbc0668029167d02560fb86110382188a047ca090246097c02d8979011602340f791af0246097c5e4805b12f2023404580ad03de02145e291f50c92240c33586b3049208742798b3e810b18ec26a889e80b7023c0918bc9017e098c5ae824f178a48c405f8a0904c62d745e4863d17022eec246812905d2016c35a80f5011e048c1278bc503e202ec12685cd1782516c17c84e906720254185405b817e28241318b5d179218f45c08bbb091a04a417480f503e20d7436d868522c6016c9e1808f0246093c5e286450db21acc36f869111d223b41458573120617341918fad17820214537912f05f1021619180f503e2137c0d5808501ee)) (q (ReplayFast.packedGroup 6 0xc94293851522e238a43f383b8800b17746eb8e371c3e14fc0028e2f24fe370c46884ae800b387c93f8e371b8614cc34f9083002a2344351874f000a10b423685ab2756347c00892691c4a013c364853f0bbe382c0a2806305c60b9406482c306a60a2485b805304c90016841801124d2389493f8dc30a7e380400285991c6a1dd471986951c5215240f08de4847705247054237871210320e6d1af0cd61a2c014832d0c5e27aa0d7c9d1123e27ac4f188650a59068628891430ba904b615e82bf0fe60cf200fd27f000b001415f921b0ae6473c1fb801f08fe098c977401f8ae60fdc1f991cf2436145400282bf046e16e43a2847f061248cc00f81af09724e4c1cb857307e61d1412f857307ee473c1f984b9025a2bfc57c8abb058e2a12096c9b3092a018401a9402803f15cc1f985152436001415f83f7239e08dc2dc847f24661d1425c825f06de0aec11d81cd025a125400f40058342005c0028436834346948e78385190611fc13181a0846f49fc34e828b086d06861f9927f0fb20682111c0471d46413c7869041043314fc25741c582be0712104d02f1d32111481842038406365469584511b1d023e04793a6840720ac4454201827210b447941dfa04a110481640b9816e4022049cffd01262d1405c8b6d2676030c5b887d7277902e65a280c303e2505c5b940938efe3ff404987fd2006030c13092d70f6a37bc0a782fb0a061a4c206838f0aea0efa049cc8304064cec30c902b265e000c2cd93a91e024e9c1708025025611641b4933b01724f2400192310c8a175c04981df113907e6111888283af4ee42c541d3843609220d8c67505ba06c20e3c56525b507062488028836317fc2b38b288357286c9de89e0830f0afca49871d0c5505f6303888282d7515c2b28808829b44b44e541359e0631d4761413180064382084c5cb00064922074c01b00420bba049c0e90d55022e36182870de902061aa874480eb098c0454047a4fe00960988f6d239e04c47b68fb31df6402c12182411c3e3f7c0238025257a098406b80d90102074c0848346804b011c7cc81311eda3bec80582431c3e21741208fdf0a1a10347d98003201a3a240128298808f04c47b6800320163bec1218e1f04823f7c42e80471f664034153853f05e605ac94082b3200a12bc74440478a1a103403a88f30d2604e404989e505e604d40eb833d0fca011c22e41318262402c7d98efb000640346c589c50d4a198401882a70a7e086c0a69007029e207c2328ffb1e660d4c0268063019215b4132844702e721bc9c4414d826220cc805413d8f7a0a12098c2371df501b690d8310806b36b42b9927f07e600d469784571b5100d62b9927f07c2351c09883f307d201b409e8d2f1b5200d46d2413d9b4634b41c38d9e80db15cc1fb927f07c2351c29f813107e60fa41e7848100da368c696817f1452359c9d5861308ed01b66d48d2f00da34441f0853f04261a9439b86670cfa1a7c377817f06f628a46b493ab093e0ed427284e30bf24642098c57307ee347a043c2c1057e0cbc9404025a91e09bc80684511d11006612f864706c6072ca33820121ea0534001801905820abc04380250b461ed448282f0804b00942d191650822135c09883fb027904c68b284bb02621f7427a84f907fd021e323946721ea053430088330b92021a0b4c357011505360a6942901c6000c0a682bd01ce1ed41a7856c829b519c08d413d8d32105c8264019a4fe0062098c9b7136a265446f8984803343d400182c1055e097ca338647003209ac043c7dd135226dc4da823b06e60b5200cc02510661ed42d1818709f1000e00185dd0fba174c2ec85dd0032083c27d879f10b605f408e40198032203c04381310572168a098c003101e174c2ec85dd029a04f40d1813128ce06aa09ec1730d8d021e407811b057205a200cc80f0bb2021c00b81b1003205f409e82b90382509c089811504ca10bc22341c1919e20e200cc0030bba1f74043884d0aea06c4001880f0ba6046ca3d85bf05a6167c0e0801928ce47246f740198bba099400c886f26c107062ee8ab0829b1e948e48df48033152c00c880b063e053200cc0191f9106c604380170f3e14d42cf87870bba17642e984fb10460964001880f04ca216c0458013023a420c2198dc1048610e20b9c14f0ecd021e407808702e6168c2e985d90bba13ec26b878728a905ce04382630ba6176415a813d0572047430f81910672220c38b413d827a000a043c00304c61774043817305721f720b9c5dd0006098c04385bd101e009429a879f027a05a60718838827b17743ee408786821d2408d85a48007000c043826304c205a409e80998a121da42ed819d122202640b9419d93c2146c4c3413d8bba000c043826304c205a4407819d13c227443fd813c833b07e40ce89a50af24b649ee419d8bea07e40fd84bb09aa030c961809b03620c24715886c82d31f8c4f589df02d2264450e8323227e4ef426a84c10912030c50a8425141d05a63d584d9143904962478028810f000c043812502d2000c0438125101e177496e813c82d315940aa912509a2263209ec5652091049600b80030a12203c2ee812502fa4b6c3cf8854824b000c28485dd13724b6c7e482931e15021e50e8003125a174c043825f134601444c8946706620cd44e6834b0af626dc10e87b6810f) (ReplayFast.packedGroup 6 0x75c4ee406b8036158441981d729162772034c1e50ed2438c01a8833291500d66f785e3080a030a016c00b04c6098400180550036042c08d859c801701246418263000600bc02a81fb28aa036c05a800b0516167415180370672069c17b83e7098e1aec061400b8092015430681fb01b602d48018c83016e05ec017802d001a098c1308003004a1084184806913620ccc11484670fe6128c096803501ba03cc0058107027e1bb433c867b0ec61994351811117da51fc3e7806a80d307ec06d80a928aa0034012801b134e26544d68641123203ec32983ab07aa0ff40614049800600bc064810d0092037c5828f0f1e8236ac09888fa8093000c086804904c6098400d80690215018e0648f2b1b023fbc778804d0a7a018a085c9a7132a26142bc93ea80d3000c07182c0809321c41848003021a036403f8263005e009402a801b092e01242b089bf0b16189c3aa86b30496150423281d7160a1da2024c055006a000c086802f004a006c09880690092351c6d68dab08b2159c097404980060434017810b0d7e3c3c02490508217098400d80df0aca042c4d2801b0af24f6c4c9410b84c62782034c01b01920494127856700d100be0a1927f00aa00bc01ac0030b3a052a017c055028600bc00182a504c2098c948800d24fe006c1218235084208fc2c587530ebe435436686e1006a0afc133810b1332075c97981b713060bac19989968217006c2c5875321aa00342bc8253015206e49e480db03ae27740fd898702fe449a01ac9a7132a24242bc81b904a500be0018055005e3c2c788845124fe16746a38143003603241318ec117f2197c3a7867b0d9216d408582e5064a05ec0f58ef103ae15ac948916e805f050c93f805501921774017859d029600d46a38ec117f2196c32f82ff0cf63b7494890030d26058c0da9281114220cc1308263030e50841c54163916e4ab478440358bba16740a580350bba03240248f43009a018c2c991cf234a076a024c0c90a7e018c2ab8049009a3ce422292691e75052e0648d2f1c8e394c753804d0725050e02a927f10ce050c7239291001a08d473091cf1831050e2ee8145006b00d40a540df8136132a02ac0551aea3b9c0a180df02c60e947e48377265e000c7e780310036035c06c810d04261a8c3a781cf079e070404f8fcd102a158c1a6885f1f8d073e0a18d750062084c35286eb06ee3f3c0958383102208347e541c1879e027c4064163804a4a4402a41438a7614fc7e6880f1f9d037e7938ee71aea03249f380550516000c06f40b38166172c97a81390fca027c1ce802520560de448140b38286058c06b85cb25ea4dbc3e588f302720e7400180c3016607043138635024610b407f83690e5907062e592f5027212743f2416381b2050e8018692821f0e540874125824a098c1bb801b1aea058c2b091cf234a011c6b0800d1a5e09849398da90d5a05fc4c48a21148e08e40a1890882c704940a5cdab1a8e4a44121800c824b098c0928163101635d202ac00d02960152092c12502c7009400d8163079e159c2b98daa82c70a2c9548d46824b00940928263038210646ba85cb25ea473c6b08d47097a08d48e480d9137e47540b18d2f0c4e0cdc152861307ad070600d8dab0ace35d46a392d7255247241528d2e8297473c9fd41259a8e36046ba8025053e4aa41e78573048236aa00dc01b0902522c09284812916098c3ee80470296125424683a516ce2f3c6ba81391649052e0e08b90824b27ac0928a188037052c00d81cf061220cc2d141cf8296177c001801b039e168c6f7826d096e036406b820f225e18b401487c1004a116423d420f9bde21642d1826304c2083c25d8635035211ec3b4814508ea277a107c003096e37bc3019291004a114c01441cf9066052e00d82631f92522c42a8f0b28063dec8d2823311ea00948ea89bf000640cc4109047274a240200dc00304c2006c93a82e7239e073c7e4904b1e16369c8248241138a3cf47f4869f009a0bcc35486bd02963e6a0e7c01b10ba008610784f8803709848e7800d0f6a0bec0e78003081a4594107937f10b6096c26b82f30026006c010825524d2104a136c79b1b55093e0648906848f141c453422d8c2608b411591f2847707d40eb421185863ab20f0c54106c9065e1798380830b12140c2848b0519061e0c382c0827f411422084591d3d043614580df85464724409405592763f32027c197067900367058d1f000a375c2a08377005a000c71b82a704261a8c364874f0d4a1bac006804f2596389471882e300aa379416284611c01013e1d0860e802322247fe400d801a347c70581451b86375c70580050a8238c42ee8e37054e2714351874f0022380402a84611c4a0e843d384531c661bcc02740559c6e00141bb8e2f236a4ad2027ce310422177c2d583af0f0a1ed2008c5dd1c6e2714351874f000a15041bb8c010f46114c8da8e3300aa389409f8de4801b382c0a78d1e800b001471880471b8608ec0088e35008e370c0018e371bae14cc352867d11a200147188451021a037c700810b02f60034351874f0e4a1a7c37782731c5e387c2da85fb1c661a54714842d2756116c24f8499286e14244124011808e370c0028e31000638dc6eb85330d4a19f44688451021a003408586a30e9e1a7c377853f1c3e41a42b08e0b08ca16d42db81eb0c7a)))) (q (q (ReplayFast.packedGroup 6 0x3ac00e803d036a000c03983570266048c00884ef020a50440244011807a06d4073800306ae05a40084073a9020e7201ec109000615b48e7803d0d2627940ec81ea807b1ef48e7856d116204f442081b501de4c0c00a803d210605a201ec573079e07ac03981cb007a061440983f10eb502a654b8a930152460c510423f8ae60fb49964239a0f6509211acaf5005228cc5789183021508b6260914883bf1e040de88a4811f023c01241af83be0e8444a41a58bfa0abc3c7868f034a049209fd165045900fe09f80248077125c01f803a8017002c0d74169801605a202dc00b00b508ce005843c802f005c2d4421d801621ca10cc01709fd083e00b827e841b005c21d41fb801610d20f5c00b088d079e00b83d883cb002c44d4071801601c20edc00b115d031e00580c6839f002c2d941cd802e209a0e2c00b1219070e00b85ec8383002c43541b98016152a0d8c0170c6105c600b8170830f002c344417f8016221a0b5c01704d10596005829c82c7002c18e415b8016429a070c01701c10566005857c82a7002c2f5414b80164bda0a1c00b02c9003e00b800e8277005c2e34131802e1e4a097c00b260104b6005815a824b002c88240a180160282051c00b0145047600582648233002c492410d801624b2085c00b12a5041e005894881ef002c4ac40f38016252a06fc00b12990376005895481b7002c48b402b802e00aa06cc00b1235035e00b8534819b002c4a040c98016248a05cc00b125d02de0058968816b002c4b840b38016256a058c00b12d502a60058942814f002c4a8409f8016255a04dc00b12290266005894e8127002c4984081801624aa037c00b124d01ae005891280d3002c48e4065801624a200bc00b002d018e158821880ab000c2f04049830a03da021c345038900d600188468067159400d402f9fb60a6c7c6402d848e2e2c5bf84c51725006e01489eb172a00bc019801b14b650a45a5932903e20c8c2a68b350bce00b45b9845d09b6469a016c01b14b61964016401b805e2e544f5802d005205ec07f81e700362d2c87a832f166a149410e825f152900ce0178b9513d600b4014803314b603fc0f384dd1cfa006c5a590f5065e2cd47fa868d0d0a00d415c8847170d00d624390aa80372e540148a5b09ba18f400d804312dd00ce0178b9513d600b4a148b4b03e200d427684e9006500d629b802c805f2e544f5802d0c8a00a456d8101065200bc5a582df0f3a02c473e8b87023a126c2e484ab04d601bc922847116e60f2c0d283da805f00a44f58adb020200b40178035010239f201acb95005a191401784f3166a179c56d832913d60b6c588826304be04244b78a95093607bc5c381290592059c9128b8c805f2e544f58a5b03ce098c12f896f152a16340e6402d972a00b45c889eb005e00d40588a5b005218ec0a98e590632049c0e140358c8e00a4a1484f315b601245ca402f805a00a45c889eb092200ba016cb91005227ac248803514b600b48898b4a805b2e445ca864713d600a401a8a5b01fe134c0f9850f0e7a1a2c7fa8b35005a2b6c19788fd12de0cb4317402d94b627ac014832b005a098c2c6896e806b27ac0148b95006a191ca1484f315b601263148b34806b00a45ca84d113d612445a5932905be441c56d830f0a9a2cd2019cb730b9a2e32017d42d169500b626e935280230b644c68b0905b62b1a005c02f004a002c016800d0066004401a91cf009208d409592a9092620cc7bd404980aa002c6a3814f1e1620cc01ac02d04c200bc449802f005a098413184211bde0c248b28092802300b4130802f0fce0042019c0550066000c2ce403380aa00cc01a802d19060a2c80180b9001a00bc01280c900060a8c7888ec1223214f40268f0d07be4bec9d4839b28aa046a01ac055005a098400682a7000600dc15184bf002608d495d8f80806701546a382a7009100b602a8033005a351c01a828b054a22646974035806a00b46a380d901ae00cc017802517da1a94375820d1a5e4294024c0031b5900d60168033137e36ac2b3801a805b00cc4df8261001601540a28635005a459423d402d80aa002c0a280330c6a391c4df8263005e3a6c016809b006a0a2c1a0858e806b01540058145006600d431a8e4701b2035c017802502564aa41b48003262a04fc2c3846b078900b602a800b028a00cc31a89bf014e00bc74d8e4704c6002c017802500aa00b405992a905be19d201ac033001618d43ee4033801600bc01280550006043401a81450066219c3fc8e470e0e04ac1e783dd013e029a01ac02f004a351c6d48dad08a604ac1e780cd07a2430c6ce403381ae036418180410006043401a802f004a0e941d08033208e012481440338006043401a802f004a0e9406b80d906060104019904b274e012698a81e3031e0462019c003021a00bc01280d701b200d4019804917da1a9437583a50606114c1c18aa9079e0f4405987090b0e018c04f90c32065018e487813b20550126020802f004a4c747808f11262a078c0c78c0f1e12165c0ac88331e1d00d60178025019204940198035009a0194331865d0dda1a845f68f0d1e22114c14a40359d823cfc7a18453191100b60058055003615940d8400b800600bc01280550036098413180492006002c016828b0bb60264031833d293201a403580a9267600d2054c01b02d6) (q (ReplayFast.packedGroup 6 0x20e6fa847308a2081a039c5732099017605c8565021900ce019804280b3231c06e404393da00045c980b500360164021805d0c9243d4279832f14ba1a5c04480bb16f2172c13d90f5065e23cc039827d0afe035a02ec04300b22d3444682df0b222b72021c059016a07bc00d8b3700ba29740418b4d111a4e2c18686db0dbe1a145c1813901fe2e24094848700864efa041c05d00022e4c87a833f04be020c54b405d966e02d40008b930036017432490f50612097c54b82c7244a2e3a02ec00117262cdc02c80b500362d34446864105be19142e58add0e96047488f80ab05ae4be436c81d900a61acc12e915f00b902ae03f85cb00022e4c05a808d16ea0b5c47984ed1f220acc971405d88ba074a02cc059090200045c9851d01562d3402c8481016a006c02e8a5d0b2a0224a058e07023a2de40518415078204b42d2405d815602d400d8b4d0a621b743ac864100b212040f78001172605cc0628b79015e21d487d837f16ea1584122807f0366017406540c580022e4c08e81ff015602d400d8b4d0a621b7c338805909020314a088b750ae611740468e11019e05940a38e7d068e1e3a055c0b500362d3429886df0ce201642408001172602aca088b750ae611740468e11019e087443d40cb966e02d400d85310dae0d0c0008b930302059c0ba8b8e8157297405a801b169a14c436f869100b207bc04480ab037a03f40c140ab803619043dc80b480bb00045c9805d0a9e446c3b78b7480bb0004a418b9280b335d40008b93016a006c02c805d169a02ac5c780cb166e43d418482c68197016402e8b4d010600045c98649019502ae02c805d169a020c0008b930c9202ac59b80cb89e60412055c05900ba2d3404182e700022e4c32490f5244a0cfa041c001172602d405690f5065e0cd40bb405d80b20d4c126811c80b302d400d8185169a14c436d87190c82016402e8001172623240b98fc905d2126c5c48b8301f23c9c0c4864f010602ac1bf4001820227b405a801b02a22a5c000814f28c500060af80b502a22a5c056801b020227b40fb8509036a032c2e481bb024e050458980012679057e0a88a97020227b405a801b028e518a065c0cb0c8e27b400d863f0a1206d488885c9090201520a8c25f0195040606589ed003602d40fb92d9267a08e439f81bf0d0a05445c180ff02022974a148adc81974b6400d863f016a2d340af914b14ba27b4284815d11e22234065940e82bf2d340af81ca830729742ca818282bf2d344f68509111a0b7c0a78add11e21654065c54d0e95010e348815f0196010a0e5d2d9285906d65c48b930596006a0aec1f106ba1b6c34287ad02b906c682884531b75062e0f0817b014505862a282a91e3503f60a38d74817702bc2bb81ef01a20b44334866b15ba1c143458409075602ec52e832701fa05dc0c1818b02c212ec3098b8e817707bc16881b101762cda0d8c1ef231e061612f8a9682ef07bc52e8b3701120d140af82ad02e704a40938b8902722c4a0b8d38904b900f600388330079055e1588e7c8287000c1c2803e827b081c1d684531bd9042627487ba81e704f4515810901e62b3c56880af0aee47aa09ecac701e6269c0f78109159e15dc057813d15a218e410f8659158504f64d380f303de2b3c0848577159a2b4426888bc82130424562413386821d242b28fec82132b044d38acf15a218e408486f90eb2495453f80f300c248741c68ac709260e9a084c0f3158201845678ad10c721d0438d872926622b340998ac302122b3c0798ad10ac61914252858b14561d5c23886f7158e12041d441338c8a47948af8acb094e28ac563841b04161464564412181ae09f40d8410982122b0c5678ad1024229fc417886e824303cc046852903de269a084cac301e62b3c5658ac502ae1c143a9896515a1030604683cf01810356014898d283227ea060c0a3001900460088dec807b000c01e404b864a179200fc007215900761928422802311cc22c8206800b00140908024800f20cc003801103b2473c2b68003083e07aa008c0072846001c2e480030bc2473c2b6814302e60dd2003c0370f7a00442148003093a001c008942900ea13c406a4007823a0a2c00885730006473c003837724fe0fdc1f9801f086215b411181eb03aa012a003c57300220304141810909e200748e7839900060a2c1e787bd0ada4dc4419802303d603bc003821902621fa43ad410980060a2c2b983cf1066061446540c18506105200ec09d13610046008800f0f7a0a0c9a040118f7a004400e9101085a000c15f80368023127400880c10f7a421c0018108818312742b984eb0f7a0304942927707f20614a0141098ae60fb42f784eb07e60b0419e883302d100762b983ed003a00540b840c18be605dc843823f096901ce1b08454806f20cc0084007806e00943e392a91dba3c2c7888d47000e3b02008c011003e10dc060864704d61ef406b855100e617c4077c87f05c1030621b87bd01ae154403988b1239e00440f5811d25de0c5c20a80c1003e0e6c16640738f7a10dc00880ef04be00dc00d8073239e00442b080df15ba2b64540912d224a2ad435c939281df10dc06b85511162473c00888f3023a4bbc20a829710160792039c437007b147408e88b10be2083c2a988ab06e9004601e813d0fce0042024c86f0239004600a908301ce) (ReplayFast.packedGroup 6 0x1e2b383cf0096160c2848007001a105490e807720ce02846d5802500823c3c752818b209211ac088404b879e003490e816507390076060800580b202e40868069000a0074032806b0096458202cc0b900ba043431c800500d60cb400e8065099a480c3bb875900c1007602c801d09ce1d140868059003a47940648577000a01ac05c832d00ba01a40e793ba803b016400880b9000a01ac06184df00ba024408c832d021a01a408e81cf044e1ec400e86df0db203243818751082a48b41d5845907c90166002806b0102043428d80b8800b016412f80590c8e02e4002808109e601b41194059817201640008329000a016c034406d89a20462030c77d04be026a002c01100090166a14806901720c8c02c805b80b6046202cc65900b2018487a800500b1018602c8335000b046405c8035000901660618081017200dca148068806f0c8c081400580ba01bc00280d900b21914086915f0186136c4f387790daa1dac03284e900e5001602c8069021a159402d81ff000a12ec26d84c5018601941e1924b00c204243f88333222e000401b80ed0b62167c8284061800a136c061806900b212ac02d400580d2016402d803500d2016408e805b0c8a07fc037800500ca13a430987f12496157488b82590ca900160868565083a001202dc559010101661918068800b043431c861b00d1000600280f300220002002c005000219641a9803700b604cc002808f00b6190402c89b900c201b48a58a3a800b023c02c807f15ca2bd41bc808d0009023e56e807f80b6055402c405b80b2006c4db806116060d4c02d89c106fa0684543405b803626dc014849300b20184581863d02b9016602d80590131016e02d806d8cb2000202dc0010022058c0ac811b127d016604f800101ee042c00880f301b607c4191861680ab000c458400180b2000402a80f300b62c0c448802880b700044db4055800201543238b03136e337451c832d07610006036805b00b20eec07b81f70c7e26e40009193092a46f412293bd018a2a22036c05900b603dc0fb806d00fe518ca538a8915da133c8a782fc80ff016c4dc805909222bd2036c05b00b2449407b405b80b2159402d806d099e4492036c0db00b2016c04c807f09aa159428591b90e8e15e4036407f8922042a02dc05900b6037c06d85650c7e07cc30884950e8e0c14036c6e1019a0d6c062405b8aca016c02a80071fda0c8ca3380f280b7016402d8a3b00da134411a406d947618fc0fb90e7229246f405d874880b70164044918300b62bf436784c301e64ae4036405b80fe01648c180890c7e0ef402d8abf0c2612ec0ef844d0469016e02c9183062a016c867407f80b2460c044863f15da02bc452805b89a62bd202ac059061201540bd805b0a3603dc19f90cf09761a642618afd229a184c57683ab06d5016e02a8059013e0144581405580fe027c02c808f14722c0c1848331157a179c08f8ae30c76016c02a825f150e024c57d84c102f245b2049c00f22a501fe04980f70126016431f805b00aa023c1af8309000e02541988abf04be2a242bc80ad058e463c8de821f15fa01fc1db8ae502de12ec1de80dd0359025651d809380b6015418480590aca400404991490976025451a833f229a1a6204ac08f06620164184809323f2025405f8ab8812b097c047409380b601641848565011e024c19881070bce19cc085405b811e01640fb809f01260cc407b805b04be033202ac08f0612016402a809f014e024c2bb833101ee041c2f3874d09a2042a02ac05903ee02d402a8a39146215dc04a84bb117a28ea04ac059147228ec19f8565012a184a02ac0590612032c02a8aed23f22b9a02ac059019618fc047833103ee0d840038577015e087c067807f01f22b9420b8ab721024cd467885e70eb2120409b85c100a903e605780590c7e05bc047835f000e13ac0d680dd075603ea06ec4b30f2a100a067c0cb011e0cc402c81f705a22afc8c7806c8197023c198805906122af45758b030196134401440cb8c7602bc2f381f7076e229486e873b047a4354685825f150d02d602c81f7011e0c2405a80cb157a2bac57d8b030bce059c057863b247e1304800873b114a08f490a40cb80b2032c576822d15d1032e06580590c7e07dc3a182fd076d032e2bb80590c7e47ba05dc25f143d02d61848331147228d43608a3a811f0c24079808f00b2485c36f8743160626dc2878028811f0c2402c80f3242e1b743ac86df0e86190c89f808f10922bd2000c0010c2226e2047c4d106ce26e202cc0bb011e01645808aff01ba15e4056877d225a47ac3a98abb146e435466e816d21e218748eb405995fe2c042b2863901ba02d455d8331146e01640f491b1011d02d657f80b51601031612f80f2817703cc57f80dd02aa2c0205ad12d011f097c542406d84be2a2202dd12d020d004632490f50e8a147405a801107e60fd42eb908300261852008c745016a13b4273805b006a02ec00889bf030e056c1ce842b00da00cc088406d8006023a008c0b50a3a097c008806d1125004605d80b50a3a016c12f883307fe459400840bb8e8a147412f90f50a4221c4072832f106608a46f740b58a3a19243a290f50ae604bc2eb80b501ca185205ac05b016a08040a140b5840a15cc28e85dd070a016c324874521ea04bc2eb803502fa0042055c2b5106d))) (q (q (ReplayFast.packedGroup 6 0x6400d80030b3600a400b93150082038c0cc818f01ce05aa00dc00b007a0474001801b0052005c35b80411cde09dc3e181528037000c00c85df023a005c12c835903cd005e15e8297000100560cc846300ae0d1a006c03d1bdd002e00b8011002e007c0018033007a002c000834100c2017c017802c8017191401a830900060474019803d001a016c00d8ab1002a09642c181c10016182c0d49291015500562eb801b0666000c02d8309023a00cc01e835903ce076c43782890382002c00a860b210606a4055401b8006016c184811d006600f42e2833d0c4221bc13c81c100a6035c106855f11fe419c041400d856623cc07a828b0006010c019801b007a49fc0068d751aae35346c98d6d2552322416285bb0362069c51e400da4fe0acc1458645006a000c0218033003600f400685f10462416c5a38155016d003601e800324fe43844798645006a010c01985d710e2009c045800d1bd9009e08e81f902fa07fc19e400d803600f40068eeb1dba0b140598155160d00369f392a9011a003200fc003002e00cc01e8029003e3bdc7d68d811e623fe402682a7255600047f982bd24fe126c2168fe31b423fc200fc11d0b2a1d2ca0785d1022a044c16780d6802f007c013811d049a00cc0bd803d0006005c030805b00520004199805d006235d47948e7d1fb6013403185331fa61a7c1089280806300cc001803d20a2007c0bd80330006005c01e8061000200a4199805d00b6009c0188d3700c611dc6d940318a7e0474126803d138a1a7c35286a90cc200c472b814503ba4a52018c031003601349f3924d042a4a2410b82dd0a86330c5a4405d80b600f40308d4d1d863bac7268f1b009a051433b844508ee3c4a00bc003004e04741268043006600f400b8d4d1d863bac78d805f022a04c48418efd095a3c5c24e845b027204d440393150326066c02e405f807a00cc775940f10163bdc4798693067240f40ec81eb0241005e0018027008600cc01e80170002503c016802f034a0a9c7fc402f800200f40d1903d0ece0a9c103402d855600ba00bc003004e0474019803d022a044c84180170612069c0c883330346017c23c8e2101e20384201802d0ec9017e08e803d04b2160c09e81c0802f0454841828b004e06e4001811d0086006c01e82bd0046005c12c8065100e1e3a00bc027023a045400182bd004600f400b805f0d1d008e05e82750045017e00182bd004e047400b805e80cb00f42ba82590f32088200bc1152106044c1458003004e0474019803d08f2005c1b8814b039a0f3c10c92a92031017e01e8a13000600f41d988390d0e013412c825125561034282405d807a3bdc78c832306a1009e32384f328520004a33825f03fa00cc01e800300c2068c013805f26fe08ac11480e907c5009ea33803d28520004019864709e6000c03081a304be07f41408197018e0b0c09c85cb25ea022c1ce8407021d007e013801f04be0064019805c80bf034c3b3405d861212ec00d8043015218e42bc85890eaa1d44916805f065e0174000405f80be010a02ec5b100e9007e0018027097600f400f80290066165402e927f1f5a3bdc7988ff91b0201247f182a7095a0494954817f1c31007e01383410066019493f83090976017402484fd003e13d202ec043003601740e2406586121da408e80030976006c02d8033067a09e4029820d03ae01c43ee819c80c3058477581571fb5009e01e80030066018400c8595004e3fda030c03300360c24030825f015215e4032813f004e00f478c8dbb1e8e3f5c83183ad009a14fc0289295087d0196021803300360dbc1e68b8b14ae460c05840618612010c0198769003600f4033904d1e8241447e68f0f03ae01342fb8b49148e4aac0f6405f803644b4599851b1481017628d80708057027404b802a80b70afc34e800080b3001c061405180a24724a33830080a350a4071404b88be01d201bc813000100a615782c1000100760028a1d005226440448037003a2854774801113bd007601b8a1d0052264419680050112007400380c309ce432436f85d50e8a277a01bca1d005226440028051143100a600e8a1d006e286401485f513bd00a601b8a1d0c8e50a400080290bce13cc4e64029805228742d88329143200140fb801d21a2123c00d4037800e1964061401d943a00a400380c309ba13444c886591431001e0038a1d000a001c00e8a1903ee023401b808513be02b412f89a2803b001c50e8569000a0234008811d0a72277c11383230dbe1b6433886b3239609244ff821b10dd001e00280c1000e012c002801d00b20c242b3823b13c1012e003801d00b2012c31c83090ace0014046803500b601744ed898d13b213243d0841d0ef2128433881bd036e034202dc6452449012e003801d00b20c242b3804a80b3097c1988011143605344d0401da8ce159c1e7801d0002016c194805880bb159c00281f5244e185c502405b8002159c1e7857313c20c6c7f6401d8ace001c1e7801d143615cc01a8a111416016443685d1021210a49e88a1680b315cc7f6401d879e15cc2b3801d1fd9012e0dc89dd05ea045a00ec3cf0ae604742b38007064621b44ee85d10c8a00d4029898d13b2042442793d113b5001e002808d000a159c02f8007003a04744d2800509aa51aca148000800f001c2b38005238e097c4ea80371401) (ReplayFast.packedGroup 5 0x47401e8ab103fe19642eb8627025e0e140d389b11bde016c0118026800b000401a80110c8a047400a800b007a0d0419c816d156207fc32c85d70d5e189c097838503f22372000c0070902004408e800b000617c40008049001a05c494882e08003001c24080110006047400a8309001600f412b800f074a0e8c000800905660bcc62d8013252210543ee8059000a0074200804f03a2072430c847701aa071c1044013800e002c00783a50049002600180070016003c1d2800105160054184803d11e6016c27e907f002643843c4814f000a007400484650476055412189c31bc60b146ff4009803a001c01e81c71df9000600080090d3a49fc3e94013800649fc02d400f807a4b5c6ba80070902000c00a800b007a21c41f0805b18b64a44870803b21964c742408203007a084c351874f025636546c98d2b0b6a05242b2801c800f005401e80070006003c43883e100024a440098017004206346a582031b1e22e40954017807a09b2009c011023a00f412c826c801f001c01e92d68013004481e8014800f001c0008011023a005419c81c3001247240068259207a005a004c003006d001e0088015061200f41458003001237bc42c84b7252221c4012847b028a1164003801d035604ac98d40098022047412c800300320054179800f081a3f2462d82b304ae0a2c184803d067a004c295801b252206540cf81a9062603ac0528009024600ac2e592f4803700f4459907f028a001400e81ab0aca055478b90610a7e1192009c011023a0964001801505e6003c2068fc9061200f4962822f1166004c0a28005003a06ac2b28155210600e44c6400f8ab6003c30240198022047412b8003002a0c24005803d00b613f400c81c300aa169c93f8e21067a03940cd8403262a144c8154019802a0044001805b09fa047412c840d007a140a00bc003081a14ba008c011002e014400640118006006400b8051002a0d7c3238011001600f400d85d7110601ec03e83d3262a03940788f01008e0e440d7812a8037191c13585f10032002c12f916501dd006693f8017802e00541af86470032000c02d82f300f20db41e4823713c9006600b92910019005e0018011002e04e424e89e4802f005402d803728520cbc1af8647001600f40438169002e076498a80a507920db412f88dd26ee028c20983ef0095005e12f801500b600dc04381690bae191c1af846f285200f400b88f9030e37ba00bc01506be005c0f1816900b6191c008852b06b216142078c2c802f00dc0e88693010e00fc03a4015803610840058003003200a400b85f1023a010407381fb085e11e400a927f05c1006e210800b2522)) (q (ReplayFast.packedGroup 1 0x47400a800b007a0014003833d0012236c0069083252201141c5400d800600f46f7887105c2016c106827900a500260fc82250275001e01a80030c8a) (ReplayFast.packedGroup 0 0x200d400880030c8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24764 : (runProg 6 (evenMask 217) (s24764,get4 s24764 0) p24764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h76 h82 h84 h86 h88 h92 h104 h106 h116 h124 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2693 84) 116) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24764 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4154,Z7744,(R u1 Z3 1)⟩,⟨(R u79 Z792 79),(R (R Z5035 u76 76) u126 126),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1974 u104 104),(R (R Z6073 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3197,(R (R Z6964 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z249,(R Z4468 u126 126),Z249,Z249⟩,⟨Z1282,(R Z5421 u100 100),Z1282,Z1282⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,⟨Z3432,(R Z7117 u92 92),Z3432,Z3432⟩⟩,⟨⟨Z475,(R Z4700 u120 120),Z475,Z475⟩,⟨Z1495,(R Z5583 u126 126),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6658,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3666,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3666,Z3666⟩⟩,⟨⟨Z691,(R Z4900 u126 126),Z691,Z691⟩,⟨Z1736,(R (R (R Z5771 u100 100) u106 106) u120 120),Z1736,Z1736⟩,⟨(R u127 Z2847 127),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3884,(R (R Z7473 u40 40) u104 104),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4322,Z7768,(R u65 Z28 65)⟩,⟨Z1037,(R Z5092 u100 100),Z1037,Z1037⟩,⟨Z2105,(R (R Z6143 u40 40) u104 104),Z2105,Z2105⟩,⟨(R u127 Z3250 127),Z6997,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z296 u86 86),Z4520,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1300,(R Z5490 u106 106),Z1300,Z1300⟩,⟨Z2300,Z6494,Z2300,Z2300⟩,⟨Z3489,(R (R Z7153 u40 40) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4742 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u22 Z1514 22),(R (R Z5637 u106 106) u126 126),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2510 49),(R Z6729 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3726,(R Z7298 u83 83),Z3726,Z3726⟩⟩,⟨⟨Z713,(R Z4962 u76 76),Z713,Z713⟩,⟨Z1822,(R (R Z5801 u106 106) u126 126),Z1822,Z1822⟩,⟨(R u113 Z2947 113),(R Z6858 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z4004,Z7618,Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4360 u120 120),(R (R Z7819 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u22 Z1094 22),(R Z5128 u100 100),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2144,(R Z6199 u82 82),Z2144,Z2144⟩,⟨(R u63 Z3273 63),(R (R Z7041 u82 82) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4572 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5532 u100 100),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2351,Z6554,Z2351,Z2351⟩,⟨Z3575,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z3575,Z3575⟩⟩,⟨⟨Z574,Z4799,Z574,Z574⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R Z5692 u106 106) u126 126),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u49 Z2551 49),(R (R Z6753 u68 68) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3761,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3761,Z3761⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4988 u76 76) u120 120),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1901,(R (R Z5844 u106 106) u120 120),Z1901,Z1901⟩,⟨Z3018,(R Z6889 u92 92),Z3018,Z3018⟩,⟨(R Z4046 u126 126),(R Z7654 u92 92),(R Z4046 u126 126),(R Z4046 u126 126)⟩⟩⟩,⟨⟨⟨Z159,(R Z4418 u126 126),Z7848,Z159⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5158 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2197,(R (R Z6322 u40 40) u104 104),Z2197,Z2197⟩,⟨Z3357,(R (R Z7075 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z415 1),(R Z4648 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1416 u20 20) u60 60),Z5555,(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,⟨Z2369,(R (R Z6631 u40 40) u104 104),Z2369,Z2369⟩,⟨Z3619,(R Z7226 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z622 15),(R Z4842 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1647 88),Z5739,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2753,(R (R (R Z6786 u40 40) u68 68) u104 104),Z2753,Z2753⟩,⟨Z3842,Z7435,Z3842,Z3842⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5011 u76 76) u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1943,(R Z5991 u68 68),Z1943,Z1943⟩,⟨(R u124 (R Z3120 u92 92) 124),(R Z6921 u83 83),(R u124 (R Z3120 u92 92) 124),(R u124 (R Z3120 u92 92) 124)⟩,⟨(R Z4108 u76 76),Z7692,(R Z4108 u76 76),(R Z4108 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4168,(R (R Z7750 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2001 u40 40),Z6080,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3201,(R Z6972 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u22 Z261 22),Z4478,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1287,(R Z5430 u126 126),Z1287,Z1287⟩,⟨Z2247,(R Z6452 u92 92),Z2247,Z2247⟩,⟨Z3451,(R (R Z7130 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z481,(R Z4712 u120 120),Z481,Z481⟩,⟨Z1500,(R Z5601 u106 106),Z1500,Z1500⟩,⟨Z2454,Z6672,Z2454,Z2454⟩,⟨Z3684,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3684,Z3684⟩⟩,⟨⟨Z695,(R (R Z4911 u76 76) u100 100),Z695,Z695⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R Z5778 u100 100) u126 126),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6840 u68 68),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨(R Z3963 u120 120),(R (R (R Z7571 u40 40) u92 92) u104 104),(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4332 u100 100),(R (R Z7778 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),Z5102,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2130 u106 106),Z6152,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3254 127),(R (R Z7009 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z300,Z4532,Z300,Z300⟩,⟨Z1304,Z5510,Z1304,Z1304⟩,⟨Z2319,(R (R Z6506 u40 40) u104 104),Z2319,Z2319⟩,⟨Z3498,Z7158,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z519 15),(R Z4746 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u22 Z1518 22),(R (R Z5651 u120 120) u126 126),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2524 49),(R Z6737 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3738,(R (R Z7341 u83 83) u92 92),Z3738,Z3738⟩⟩,⟨⟨Z717,(R (R Z4969 u76 76) u100 100),Z717,Z717⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5813 u126 126),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u113 Z2956 113),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z4014,(R Z7638 u92 92),Z4014,Z4014⟩⟩⟩,⟨⟨⟨Z88,Z4374,(R (R Z7825 u40 40) u104 104),Z88⟩,⟨(R (R u22 Z1100 22) u24 24),Z5139,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2148,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2148,Z2148⟩,⟨(R u127 Z3300 127),(R Z7048 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z353,(R (R Z4587 u100 100) u126 126),Z353,Z353⟩,⟨Z1356,Z5536,Z1356,Z1356⟩,⟨Z2356,Z6568,Z2356,Z2356⟩,⟨Z3585,(R Z7191 u82 82),Z3585,Z3585⟩⟩,⟨⟨Z581,Z4814,Z581,Z581⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5713 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2706 49),(R (R Z6758 u68 68) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3765,(R Z7411 u92 92),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4995 u76 76) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1920,(R (R (R Z5851 u106 106) u120 120) u126 126),Z1920,Z1920⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6901 u82 82) u83 83),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,⟨(R Z4062 u76 76),(R (R (R Z7668 u40 40) u92 92) u104 104),(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4426,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1236,(R Z5164 u126 126),Z1236,Z1236⟩,⟨Z2214,Z6344,Z2214,Z2214⟩,⟨Z3392,(R Z7095 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4661 u106 106) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,Z5561,Z1452,Z1452⟩,⟨Z2378,(R (R Z6636 u40 40) u104 104),Z2378,Z2378⟩,⟨Z3637,(R (R Z7233 u82 82) u92 92),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4861 u100 100) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5749 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u22 Z2773 22),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3854,Z7442,Z3854,Z3854⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5017 u76 76) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1956,(R Z6006 u68 68),Z1956,Z1956⟩,⟨(R u63 Z3140 63),Z6933,(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R (R Z4120 u76 76) u126 126),(R (R Z7713 u40 40) u104 104),(R (R Z4120 u76 76) u126 126),(R (R Z4120 u76 76) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4176,Z7755,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5046 u76 76) u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2024 u104 104),(R Z6104 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3233 63),(R Z6980 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u22 Z267 22),Z4492,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1291,(R (R Z5466 u100 100) u106 106),Z1291,Z1291⟩,⟨Z2255,(R (R (R Z6468 u40 40) u92 92) u104 104),Z2255,Z2255⟩,⟨Z3456,Z7135,Z3456,Z3456⟩⟩,⟨⟨Z485,(R (R Z4728 u120 120) u126 126),Z485,Z485⟩,⟨(R u22 Z1505 22),(R (R Z5614 u100 100) u120 120),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2478 u40 40),(R Z6713 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3699,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3699,Z3699⟩⟩,⟨⟨Z703,(R (R Z4918 u76 76) u120 120),Z703,Z703⟩,⟨Z1786,(R (R Z5783 u100 100) u120 120),Z1786,Z1786⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z6844 u68 68),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3980,(R (R Z7581 u40 40) u104 104),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4342 u106 106),Z7796,(R u1 Z38 1)⟩,⟨Z1075,Z5107,Z1075,Z1075⟩,⟨Z2135,Z6166,Z2135,Z2135⟩,⟨(R u127 Z3258 127),(R (R Z7017 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4540,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1308,(R Z5518 u120 120),Z1308,Z1308⟩,⟨Z2342,Z6530,Z2342,Z2342⟩,⟨Z3506,Z7163,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z550 79),Z4754,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1529,(R (R Z5665 u100 100) u106 106),Z1529,Z1529⟩,⟨(R u113 Z2537 113),(R Z6742 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3743,(R Z7351 u83 83),Z3743,Z3743⟩⟩,⟨⟨Z721,(R Z4973 u76 76),Z721,Z721⟩,⟨Z1886,(R (R Z5822 u106 106) u126 126),Z1886,Z1886⟩,⟨Z2984,(R Z6870 u68 68),Z2984,Z2984⟩,⟨(R Z4024 u106 106),(R Z7643 u92 92),(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4392,(R (R Z7832 u40 40) u104 104),(R u1 Z102 1)⟩,⟨Z1142,(R Z5148 u100 100),Z1142,Z1142⟩,⟨Z2152,(R Z6228 u82 82),Z2152,Z2152⟩,⟨Z3320,(R Z7058 u83 83),Z3320,Z3320⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4624 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5541 u126 126),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2360,Z6596,Z2360,Z2360⟩,⟨Z3593,(R Z7196 u82 82),Z3593,Z3593⟩⟩,⟨⟨Z587,Z4818,Z587,Z587⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5721,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2732 113),(R (R Z6764 u68 68) u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3823,(R (R Z7416 u40 40) u104 104),Z3823,Z3823⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5002 u76 76) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1929,(R Z5859 u126 126),Z1929,Z1929⟩,⟨(R u127 Z3063 127),(R Z6906 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4076 u76 76),(R Z7674 u92 92),(R Z4076 u76 76),(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4444 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1262,(R (R Z5177 u106 106) u126 126),Z1262,Z1262⟩,⟨Z2224,Z6406,Z2224,Z2224⟩,⟨Z3397,Z7101,Z3397,Z3397⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4670 u106 106) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,(R Z5568 u106 106),Z1471,Z1471⟩,⟨(R (R Z2397 u106 106) u126 126),(R (R Z6645 u40 40) u104 104),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3644,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4867 u100 100) u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5757 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2804 u86 86) u114 114) u126 126),(R (R Z6819 u68 68) u92 92),(R (R (R Z2804 u86 86) u114 114) u126 126),(R (R (R Z2804 u86 86) u114 114) u126 126)⟩,⟨Z3873,Z7455,Z3873,Z3873⟩⟩,⟨⟨(R u15 Z764 15),(R Z5023 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1960,(R Z6040 u83 83),Z1960,Z1960⟩,⟨(R u127 Z3165 127),Z6937,(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨Z4136,Z7721,Z4136,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4314,Z7761,(R u65 Z23 65)⟩,⟨(R Z941 u20 20),(R (R Z5051 u76 76) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2029,Z6130,Z2029,Z2029⟩,⟨(R u63 Z3241 63),Z6990,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z284,(R Z4504 u120 120),Z284,Z284⟩,⟨Z1296,(R Z5474 u106 106),Z1296,Z1296⟩,⟨(R Z2265 u60 60),(R Z6478 u92 92),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3464,Z7143,Z3464,Z3464⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4738 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1510,(R Z5624 u126 126),Z1510,Z1510⟩,⟨Z2503,(R Z6718 u68 68),Z2503,Z2503⟩,⟨Z3719,(R Z7288 u82 82),Z3719,Z3719⟩⟩,⟨⟨Z708,(R Z4955 u76 76),Z708,Z708⟩,⟨(R (R Z1812 u100 100) u115 115),(R Z5796 u106 106),(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨(R u49 Z2921 49),(R Z6850 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3996,(R (R Z7590 u40 40) u104 104),Z3996,Z3996⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4352,Z7810,(R u1 Z42 1)⟩,⟨(R u22 Z1084 22),(R Z5112 u120 120),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2140,(R (R Z6186 u82 82) u92 92),Z2140,Z2140⟩,⟨(R u63 Z3266 63),Z7029,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4552 u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1333,(R Z5525 u106 106),Z1333,Z1333⟩,⟨Z2347,(R (R Z6544 u40 40) u104 104),Z2347,Z2347⟩,⟨Z3542,Z7169,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z557 79),(R Z4761 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z5673 u106 106),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u49 Z2547 49),(R Z6747 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3756,(R (R (R Z7363 u40 40) u83 83) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4978 u76 76) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1896,(R Z5839 u106 106),Z1896,Z1896⟩,⟨Z2990,(R Z6877 u68 68),Z2990,Z2990⟩,⟨Z4034,(R Z7648 u92 92),Z4034,Z4034⟩⟩⟩,⟨⟨⟨Z146,Z4406,Z7839,Z146⟩,⟨(R u88 Z1159 88),(R Z5153 u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2156,(R Z6302 u92 92),Z2156,Z2156⟩,⟨Z3328,(R Z7067 u83 83),Z3328,Z3328⟩⟩,⟨⟨(R u88 Z393 88),Z4636,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1395,(R Z5547 u100 100),Z1395,Z1395⟩,⟨Z2364,Z6608,Z2364,Z2364⟩,⟨Z3615,(R (R Z7215 u82 82) u92 92),Z3615,Z3615⟩⟩,⟨⟨Z618,(R Z4825 u126 126),Z618,Z618⟩,⟨Z1629,(R Z5733 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2743 113),(R (R Z6778 u68 68) u83 83),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3829,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3829,Z3829⟩⟩,⟨⟨(R u79 Z751 79),(R Z5006 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1933,(R (R Z5870 u120 120) u126 126),Z1933,Z1933⟩,⟨(R u124 (R u116 Z3108 116) 124),(R Z6912 u82 82),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩,⟨(R (R Z4096 u76 76) u106 106),(R Z7684 u92 92),(R (R Z4096 u76 76) u106 106),(R (R Z4096 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4456,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1268,(R Z5187 u120 120),Z1268,Z1268⟩,⟨Z2237,(R (R Z6422 u40 40) u104 104),Z2237,Z2237⟩,⟨Z3415,(R Z7107 u92 92),Z3415,Z3415⟩⟩,⟨⟨Z463,(R Z4692 u126 126),Z463,Z463⟩,⟨Z1481,Z5577,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6650 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3656,(R Z7247 u82 82),Z3656,Z3656⟩⟩,⟨⟨Z669,(R (R Z4886 u106 106) u120 120),Z669,Z669⟩,⟨Z1723,(R (R Z5767 u100 100) u126 126),Z1723,Z1723⟩,⟨(R u63 Z2815 63),(R (R Z6824 u68 68) u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3878,(R (R Z7468 u40 40) u104 104),Z3878,Z3878⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5028 u76 76) u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1970,Z6058,Z1970,Z1970⟩,⟨Z3189,Z6945,Z3189,Z3189⟩,⟨Z4146,Z7732,Z4146,Z4146⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4160,Z7746,(R u1 Z4 1)⟩,⟨(R u79 Z793 79),(R (R Z5036 u76 76) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1975,(R (R Z6075 u40 40) u104 104),Z1975,Z1975⟩,⟨Z3198,Z6969,Z3198,Z3198⟩⟩,⟨⟨(R u22 Z250 22),Z4470,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1283,(R Z5424 u106 106),Z1283,Z1283⟩,⟨Z2243,Z6442,Z2243,Z2243⟩,⟨Z3433,(R (R Z7121 u40 40) u104 104),Z3433,Z3433⟩⟩,⟨⟨Z476,(R Z4706 u126 126),Z476,Z476⟩,⟨Z1496,(R (R Z5585 u120 120) u126 126),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6666,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3677,(R Z7263 u82 82),Z3677,Z3677⟩⟩,⟨⟨Z692,(R Z4906 u76 76),Z692,Z692⟩,⟨Z1737,(R (R (R Z5773 u100 100) u106 106) u126 126),Z1737,Z1737⟩,⟨(R u127 Z2852 127),(R Z6834 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3886,Z7481,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4324,(R (R Z7769 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z1063,Z5093,Z1063,Z1063⟩,⟨Z2108,(R (R Z6144 u40 40) u104 104),Z2108,Z2108⟩,⟨(R u127 Z3251 127),Z6999,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4522,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1301,(R (R Z5491 u106 106) u120 120),Z1301,Z1301⟩,⟨Z2303,Z6496,Z2303,Z2303⟩,⟨Z3493,(R (R Z7154 u40 40) u104 104),Z3493,Z3493⟩⟩,⟨⟨Z512,(R Z4743 u76 76),Z512,Z512⟩,⟨(R u22 Z1515 22),Z5643,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2511 49),(R (R Z6731 u68 68) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3729,(R Z7305 u83 83),Z3729,Z3729⟩⟩,⟨⟨Z714,(R (R Z4963 u76 76) u120 120),Z714,Z714⟩,⟨Z1827,Z5807,Z1827,Z1827⟩,⟨(R u113 Z2952 113),(R Z6859 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z4006,Z7622,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4366 u126 126),(R (R Z7821 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u22 Z1095 22),Z5129,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2145,(R Z6204 u82 82),Z2145,Z2145⟩,⟨(R u63 Z3274 63),(R Z7042 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4576 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,Z5533,Z1341,Z1341⟩,⟨Z2352,Z6562,Z2352,Z2352⟩,⟨Z3578,(R (R Z7186 u82 82) u83 83),Z3578,Z3578⟩⟩,⟨⟨Z577,(R Z4803 u100 100),Z577,Z577⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5701 u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2607 49),(R (R Z6754 u68 68) u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3762,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3762,Z3762⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4990 u76 76) u126 126),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1905,(R (R Z5846 u106 106) u126 126),Z1905,Z1905⟩,⟨(R u63 Z3035 63),(R (R Z6894 u40 40) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨(R Z4048 u126 126),(R Z7655 u92 92),(R Z4048 u126 126),(R Z4048 u126 126)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4420 u126 126),Z7851,(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5159,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2198,(R (R Z6323 u40 40) u104 104),Z2198,Z2198⟩,⟨Z3359,Z7078,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z434 65),(R Z4652 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1418 u20 20) u60 60),(R Z5556 u120 120),(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨Z2370,(R (R Z6632 u40 40) u104 104),Z2370,Z2370⟩,⟨Z3620,(R (R Z7227 u82 82) u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z630 15),(R Z4848 u126 126),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1655 u92 92),Z5743,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2767,(R Z6791 u68 68),Z2767,Z2767⟩,⟨Z3847,(R (R Z7437 u40 40) u104 104),Z3847,Z3847⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5013 u76 76) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1944,(R (R (R Z6002 u40 40) u68 68) u104 104),Z1944,Z1944⟩,⟨Z3124,(R Z6922 u83 83),Z3124,Z3124⟩,⟨(R (R Z4110 u76 76) u120 120),Z7695,(R (R Z4110 u76 76) u120 120),(R (R Z4110 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4170,(R (R Z7752 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5041 u76 76) u106 106) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2002 u40 40),Z6094,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3202,(R (R (R Z6975 u40 40) u92 92) u104 104),Z3202,Z3202⟩⟩,⟨⟨Z262,Z4482,Z262,Z262⟩,⟨Z1288,(R Z5436 u106 106),Z1288,Z1288⟩,⟨Z2249,(R Z6454 u92 92),Z2249,Z2249⟩,⟨Z3452,Z7131,Z3452,Z3452⟩⟩,⟨⟨Z482,(R Z4718 u126 126),Z482,Z482⟩,⟨(R u22 Z1502 22),Z5604,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2475 u40 40),Z6674,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3686,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3686,Z3686⟩⟩,⟨⟨Z696,(R Z4912 u76 76),Z696,Z696⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5779 u100 100),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z6841 u40 40) u68 68) u104 104),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨(R Z3974 u76 76),(R Z7573 u92 92),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4334,(R (R Z7780 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R Z1071 u86 86),Z5104,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2131 u106 106),Z6154,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3255 127),Z7012,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4534,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1305,(R Z5511 u100 100),Z1305,Z1305⟩,⟨Z2326,(R (R Z6507 u40 40) u104 104),Z2326,Z2326⟩,⟨Z3500,Z7159,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z525 15),(R Z4747 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1519,(R Z5653 u100 100),Z1519,Z1519⟩,⟨(R u113 Z2534 113),(R Z6738 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3739,(R (R (R Z7346 u40 40) u83 83) u104 104),Z3739,Z3739⟩⟩,⟨⟨Z718,(R Z4970 u76 76),Z718,Z718⟩,⟨Z1871,(R Z5818 u106 106),Z1871,Z1871⟩,⟨(R u113 Z2958 113),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z4018,(R Z7639 u92 92),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4376,(R (R Z7826 u40 40) u104 104),(R u1 Z89 1)⟩,⟨(R (R u22 Z1102 22) u24 24),Z5143,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2149,(R Z6212 u82 82),Z2149,Z2149⟩,⟨Z3317,(R Z7049 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z354,(R (R Z4588 u100 100) u126 126),Z354,Z354⟩,⟨Z1361,Z5537,Z1361,Z1361⟩,⟨Z2357,(R (R Z6574 u40 40) u104 104),Z2357,Z2357⟩,⟨Z3586,(R Z7192 u82 82),Z3586,Z3586⟩⟩,⟨⟨Z582,Z4815,Z582,Z582⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5714 u100 100) u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2719 49),(R (R Z6759 u68 68) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3767,Z7412,Z3767,Z3767⟩⟩,⟨⟨(R u79 Z744 79),(R Z4998 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1922,Z5853,Z1922,Z1922⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6902 u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,⟨(R Z4064 u76 76),(R (R (R Z7669 u40 40) u92 92) u104 104),(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4428,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1241,(R Z5173 u106 106),Z1241,Z1241⟩,⟨Z2217,Z6346,Z2217,Z2217⟩,⟨Z3393,Z7096,Z3393,Z3393⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4662 u106 106) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1468,(R Z5563 u120 120),Z1468,Z1468⟩,⟨Z2383,(R (R Z6638 u40 40) u104 104),Z2383,Z2383⟩,⟨Z3639,(R (R Z7236 u82 82) u92 92),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z646 79),(R Z4863 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5751 u120 120) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2800 u114 114) u120 120) u126 126),(R Z6813 u68 68),(R (R (R Z2800 u114 114) u120 120) u126 126),(R (R (R Z2800 u114 114) u120 120) u126 126)⟩,⟨Z3861,Z7444,Z3861,Z3861⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5018 u76 76) u100 100) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1957,(R Z6026 u68 68),Z1957,Z1957⟩,⟨(R u127 Z3162 127),(R Z6934 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4130,(R (R Z7714 u40 40) u104 104),Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4178 u120 120),Z7757,(R u65 Z20 65)⟩,⟨(R Z888 u20 20),(R Z5047 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2025 u104 104),Z6110,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3234 63),(R Z6981 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z269,Z4494,Z269,Z269⟩,⟨Z1292,(R Z5469 u100 100),Z1292,Z1292⟩,⟨Z2257,(R Z6472 u92 92),Z2257,Z2257⟩,⟨Z3458,Z7136,Z3458,Z3458⟩⟩,⟨⟨Z491,(R Z4733 u76 76),Z491,Z491⟩,⟨Z1507,(R (R Z5616 u100 100) u126 126),Z1507,Z1507⟩,⟨(R Z2479 u40 40),(R (R Z6714 u68 68) u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3701,(R Z7281 u82 82),Z3701,Z3701⟩⟩,⟨⟨Z704,(R (R Z4920 u76 76) u126 126),Z704,Z704⟩,⟨Z1787,(R (R Z5785 u100 100) u126 126),Z1787,Z1787⟩,⟨Z2912,(R Z6846 u68 68),Z2912,Z2912⟩,⟨Z3990,Z7584,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4344 u106 106),(R (R Z7798 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u22 Z1081 22),(R Z5108 u106 106),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2137,Z6168,Z2137,Z2137⟩,⟨(R u127 Z3259 127),(R (R Z7018 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4542 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1320,Z5521,Z1320,Z1320⟩,⟨Z2343,Z6532,Z2343,Z2343⟩,⟨Z3528,Z7165,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z551 79),Z4757,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1532,(R Z5668 u100 100),Z1532,Z1532⟩,⟨(R u113 Z2538 113),(R Z6743 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3745,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3745,Z3745⟩⟩,⟨⟨Z722,(R Z4974 u76 76),Z722,Z722⟩,⟨Z1892,Z5828,Z1892,Z1892⟩,⟨(R Z2987 u60 60),(R Z6872 u68 68),(R Z2987 u60 60),(R Z2987 u60 60)⟩,⟨Z4028,(R (R (R Z7645 u40 40) u92 92) u104 104),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4400,Z7833,(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R Z5149 u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2153,(R Z6232 u82 82),Z2153,Z2153⟩,⟨Z3321,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4628,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5543 u100 100),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2361,(R (R Z6602 u40 40) u104 104),Z2361,Z2361⟩,⟨Z3595,(R Z7197 u82 82),Z3595,Z3595⟩⟩,⟨⟨Z588,(R Z4819 u106 106),Z588,Z588⟩,⟨Z1606,(R Z5722 u120 120),Z1606,Z1606⟩,⟨(R u113 Z2733 113),(R (R Z6769 u68 68) u83 83),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3826,Z7421,Z3826,Z3826⟩⟩,⟨⟨(R u79 Z748 79),(R Z5003 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1930,(R Z5863 u120 120),Z1930,Z1930⟩,⟨(R u124 (R u116 Z3099 116) 124),(R Z6907 u82 82),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩,⟨(R Z4080 u76 76),(R Z7676 u92 92),(R Z4080 u76 76),(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4446,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1264,Z5183,Z1264,Z1264⟩,⟨Z2230,Z6408,Z2230,Z2230⟩,⟨Z3399,Z7102,Z3399,Z3399⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4672 u106 106) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1478,(R (R Z5569 u106 106) u120 120),Z1478,Z1478⟩,⟨(R (R Z2399 u106 106) u126 126),(R (R Z6646 u40 40) u104 104),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3645,(R Z7243 u82 82),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z658 79),(R Z4869 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5758 u100 100) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R (R Z2805 u86 86) u114 114) u120 120) u126 126),(R (R Z6820 u68 68) u92 92),(R (R (R (R Z2805 u86 86) u114 114) u120 120) u126 126),(R (R (R (R Z2805 u86 86) u114 114) u120 120) u126 126)⟩,⟨Z3874,Z7459,Z3874,Z3874⟩⟩,⟨⟨(R u15 Z765 15),(R Z5024 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1967,Z6044,Z1967,Z1967⟩,⟨(R u127 Z3166 127),(R (R Z6939 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨Z4140,Z7725,Z4140,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4316,Z7762,(R u65 Z24 65)⟩,⟨Z1023,(R (R Z5053 u76 76) u126 126),Z1023,Z1023⟩,⟨Z2083,Z6132,Z2083,Z2083⟩,⟨(R u63 Z3247 63),Z6991,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z288,(R Z4510 u126 126),Z288,Z288⟩,⟨Z1297,(R Z5481 u106 106),Z1297,Z1297⟩,⟨(R u124 Z2274 124),(R Z6486 u92 92),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3465,(R (R Z7145 u40 40) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4739 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u22 Z1511 22),(R Z5633 u106 106),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R Z2504 u104 104),(R Z6720 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3721,(R Z7292 u82 82),Z3721,Z3721⟩⟩,⟨⟨Z709,(R Z4957 u76 76),Z709,Z709⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5797 u106 106),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u113 Z2940 113),(R Z6855 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3998,(R (R Z7613 u40 40) u104 104),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4354,Z7811,(R u1 Z43 1)⟩,⟨(R u22 Z1085 22),(R Z5114 u126 126),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2141,(R Z6190 u82 82),Z2141,Z2141⟩,⟨(R u63 Z3267 63),Z7032,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4560 u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5528,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2348,Z6548,Z2348,Z2348⟩,⟨Z3543,Z7172,Z3543,Z3543⟩⟩,⟨⟨(R Z562 u76 76),Z4763,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1549 u126 126),(R Z5688 u106 106),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u49 Z2548 49),(R (R (R Z6748 u68 68) u82 82) u83 83),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3758,(R (R (R Z7377 u40 40) u83 83) u104 104),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4981 u76 76) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1897,(R (R Z5840 u106 106) u120 120),Z1897,Z1897⟩,⟨(R Z2991 u60 60),(R Z6879 u68 68),(R Z2991 u60 60),(R Z2991 u60 60)⟩,⟨Z4036,(R Z7650 u92 92),Z4036,Z4036⟩⟩⟩,⟨⟨⟨Z150,Z4408,Z7842,Z150⟩,⟨Z1171,(R (R Z5154 u100 100) u120 120),Z1171,Z1171⟩,⟨Z2189,Z6310,Z2189,Z2189⟩,⟨Z3351,Z7069,Z3351,Z3351⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4638 u120 120),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1397,(R (R Z5548 u100 100) u120 120),Z1397,Z1397⟩,⟨Z2365,Z6624,Z2365,Z2365⟩,⟨Z3616,(R Z7216 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z619 15),(R Z4828 u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1630 u24 24),(R Z5734 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2744 113),(R Z6780 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3830,(R Z7432 u92 92),Z3830,Z3830⟩⟩,⟨⟨(R u79 Z752 79),(R Z5007 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1934,(R Z5954 u68 68),Z1934,Z1934⟩,⟨(R u124 Z3109 124),(R Z6913 u82 82),(R u124 Z3109 124),(R u124 Z3109 124)⟩,⟨(R Z4098 u76 76),(R Z7687 u92 92),(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4458 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,(R Z5189 u126 126),Z1273,Z1273⟩,⟨Z2238,(R (R Z6423 u40 40) u104 104),Z2238,Z2238⟩,⟨Z3417,(R Z7108 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z465,Z4694,Z465,Z465⟩,⟨Z1482,(R Z5578 u120 120),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6651 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3661,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3661,Z3661⟩⟩,⟨⟨Z671,(R (R Z4888 u106 106) u126 126),Z671,Z671⟩,⟨Z1726,(R (R Z5768 u100 100) u106 106),Z1726,Z1726⟩,⟨(R u63 Z2820 63),(R (R Z6828 u68 68) u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3879,(R (R Z7469 u40 40) u104 104),Z3879,Z3879⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5029 u76 76) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1971 u104 104),Z6062,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3194,(R Z6959 u92 92),Z3194,Z3194⟩,⟨Z4148,(R (R Z7734 u40 40) u104 104),Z4148,Z4148⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4162 u106 106),(R (R Z7748 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z794 79),(R (R Z5037 u76 76) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1976 u104 104),(R (R Z6076 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3199,Z6970,Z3199,Z3199⟩⟩,⟨⟨Z256,Z4472,Z256,Z256⟩,⟨Z1285,Z5427,Z1285,Z1285⟩,⟨Z2244,Z6444,Z2244,Z2244⟩,⟨Z3434,Z7123,Z3434,Z3434⟩⟩,⟨⟨Z478,(R Z4708 u126 126),Z478,Z478⟩,⟨Z1497,(R Z5591 u106 106),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6668,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3680,(R Z7264 u82 82),Z3680,Z3680⟩⟩,⟨⟨Z693,(R Z4907 u76 76),Z693,Z693⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R Z5775 u100 100),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨(R (R Z2855 u115 115) u120 120),(R Z6837 u68 68),(R (R Z2855 u115 115) u120 120),(R (R Z2855 u115 115) u120 120)⟩,⟨Z3915,Z7484,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4326,(R (R Z7776 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z1064,Z5094,Z1064,Z1064⟩,⟨Z2121,Z6148,Z2121,Z2121⟩,⟨(R u127 Z3252 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4524,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1302,(R (R Z5493 u106 106) u126 126),Z1302,Z1302⟩,⟨Z2304,Z6499,Z2304,Z2304⟩,⟨Z3495,(R (R Z7156 u40 40) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4744 u76 76) u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1516,(R Z5647 u120 120),Z1516,Z1516⟩,⟨(R u49 Z2515 49),(R Z6733 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3730,(R (R Z7332 u83 83) u92 92),Z3730,Z3730⟩⟩,⟨⟨Z715,(R (R Z4965 u76 76) u126 126),Z715,Z715⟩,⟨Z1833,(R Z5810 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2953 113),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z4008,(R Z7633 u92 92),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4368 u126 126),(R (R Z7822 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R u22 Z1096 22),(R Z5131 u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2146,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2146,Z2146⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7043 u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4578 u100 100) u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,Z5534,Z1343,Z1343⟩,⟨Z2354,Z6564,Z2354,Z2354⟩,⟨Z3581,(R Z7189 u82 82),Z3581,Z3581⟩⟩,⟨⟨Z579,(R Z4806 u106 106),Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5708 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2609 49),(R (R Z6755 u68 68) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3763,(R Z7387 u83 83),Z3763,Z3763⟩⟩,⟨⟨(R u15 Z741 15),(R Z4991 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1918,(R (R Z5847 u106 106) u120 120),Z1918,Z1918⟩,⟨(R u63 Z3037 63),Z6896,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4050 u76 76),(R (R (R Z7660 u40 40) u92 92) u104 104),(R Z4050 u76 76),(R Z4050 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4422,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),Z5161,(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨Z2211,Z6326,Z2211,Z2211⟩,⟨Z3375,Z7080,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z437 65),(R Z4656 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1420 u20 20) u60 60),(R Z5558 u126 126),(R (R Z1420 u20 20) u60 60),(R (R Z1420 u20 20) u60 60)⟩,⟨Z2373,(R (R Z6634 u40 40) u104 104),Z2373,Z2373⟩,⟨Z3632,(R (R Z7228 u82 82) u92 92),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z632 15),Z4855,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1659,(R Z5746 u126 126),Z1659,Z1659⟩,⟨(R u22 Z2768 22),(R (R Z6806 u68 68) u92 92),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3848,Z7439,Z3848,Z3848⟩⟩,⟨⟨Z758,(R (R (R Z5014 u76 76) u100 100) u106 106),Z758,Z758⟩,⟨Z1949,(R (R (R Z6003 u40 40) u68 68) u104 104),Z1949,Z1949⟩,⟨(R u63 Z3127 63),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R (R Z4112 u76 76) u120 120),(R (R Z7698 u40 40) u104 104),(R (R Z4112 u76 76) u120 120),(R (R Z4112 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4172,(R (R Z7753 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5043 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2003,Z6096,Z2003,Z2003⟩,⟨Z3203,(R Z6976 u92 92),Z3203,Z3203⟩⟩,⟨⟨(R u22 Z263 22),Z4484,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1289,(R Z5447 u106 106),Z1289,Z1289⟩,⟨Z2251,(R (R (R Z6466 u40 40) u92 92) u104 104),Z2251,Z2251⟩,⟨Z3454,Z7132,Z3454,Z3454⟩⟩,⟨⟨Z483,(R Z4720 u126 126),Z483,Z483⟩,⟨Z1503,(R Z5605 u120 120),Z1503,Z1503⟩,⟨(R Z2476 u40 40),Z6698,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3688,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3688,Z3688⟩⟩,⟨⟨Z697,(R (R Z4914 u76 76) u106 106),Z697,Z697⟩,⟨Z1765,(R (R Z5780 u100 100) u120 120),Z1765,Z1765⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6842 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨(R Z3976 u76 76),(R Z7576 u92 92),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4338,(R (R Z7781 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R Z1072 u86 86),(R Z5105 u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2133 u106 106),Z6162,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3256 127),Z7014,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4536,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1306,(R Z5514 u106 106),Z1306,Z1306⟩,⟨Z2327,(R (R Z6508 u40 40) u104 104),Z2327,Z2327⟩,⟨Z3503,Z7161,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4748 u76 76) u120 120),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u22 Z1520 22),Z5654,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2535 113),(R Z6740 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3741,(R Z7348 u83 83),Z3741,Z3741⟩⟩,⟨⟨Z719,(R Z4971 u76 76),Z719,Z719⟩,⟨Z1873,(R Z5819 u106 106),Z1873,Z1873⟩,⟨Z2961,(R (R (R Z6868 u40 40) u68 68) u104 104),Z2961,Z2961⟩,⟨Z4020,(R Z7641 u92 92),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4384 u100 100),(R (R Z7828 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z1129,Z5144,Z1129,Z1129⟩,⟨Z2150,(R Z6216 u82 82),Z2150,Z2150⟩,⟨Z3318,(R Z7051 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R Z374 u24 24),(R Z4610 u120 120),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1362,Z5538,Z1362,Z1362⟩,⟨Z2358,(R (R Z6575 u40 40) u104 104),Z2358,Z2358⟩,⟨Z3589,(R Z7193 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z583,(R Z4816 u100 100),Z583,Z583⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5716 u100 100) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2727 113),(R (R Z6762 u68 68) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3773,Z7413,Z3773,Z3773⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4999 u76 76) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,(R Z5856 u126 126),Z1923,Z1923⟩,⟨(R u127 Z3056 127),(R Z6904 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z4070 u76 76),(R (R (R Z7671 u40 40) u92 92) u104 104),(R Z4070 u76 76),(R Z4070 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4432 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1257,(R Z5174 u106 106),Z1257,Z1257⟩,⟨Z2218,Z6348,Z2218,Z2218⟩,⟨Z3394,Z7097,Z3394,Z3394⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4663 u106 106) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1469,(R Z5565 u126 126),Z1469,Z1469⟩,⟨Z2389,(R (R Z6639 u40 40) u104 104),Z2389,Z2389⟩,⟨Z3641,(R (R Z7237 u82 82) u92 92),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z647 79),(R Z4864 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5753 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R (R Z2801 u86 86) u114 114) u120 120) u126 126),(R Z6816 u68 68),(R (R (R (R Z2801 u86 86) u114 114) u120 120) u126 126),(R (R (R (R Z2801 u86 86) u114 114) u120 120) u126 126)⟩,⟨Z3866,(R (R Z7446 u40 40) u104 104),Z3866,Z3866⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5020 u76 76) u100 100) u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1958,Z6030,Z1958,Z1958⟩,⟨(R u127 Z3163 127),Z6935,(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨Z4132,(R (R Z7716 u40 40) u104 104),Z4132,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4186 u126 126),Z7758,(R u65 Z21 65)⟩,⟨(R Z938 u20 20),(R (R Z5048 u76 76) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2027 u104 104),Z6118,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3237 63),(R (R Z6985 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z275,Z4498,Z275,Z275⟩,⟨Z1293,(R (R Z5470 u100 100) u120 120),Z1293,Z1293⟩,⟨Z2260,(R Z6474 u92 92),Z2260,Z2260⟩,⟨Z3460,(R (R Z7138 u40 40) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z502,(R Z4736 u76 76),Z502,Z502⟩,⟨(R u22 Z1508 22),(R Z5618 u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2493,(R (R Z6715 u68 68) u83 83),Z2493,Z2493⟩,⟨Z3703,(R Z7282 u82 82),Z3703,Z3703⟩⟩,⟨⟨Z705,(R Z4952 u76 76),Z705,Z705⟩,⟨Z1788,(R (R (R Z5787 u100 100) u120 120) u126 126),Z1788,Z1788⟩,⟨(R u49 Z2914 49),(R Z6847 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3992,Z7586,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4348,(R (R Z7801 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u22 Z1082 22),Z5110,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2138,(R Z6176 u82 82),Z2138,Z2138⟩,⟨(R u127 Z3261 127),(R (R Z7020 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4544 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1321,(R Z5522 u100 100),Z1321,Z1321⟩,⟨Z2344,(R (R Z6542 u40 40) u104 104),Z2344,Z2344⟩,⟨Z3536,Z7166,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z555 79),(R Z4758 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1538,(R (R Z5669 u100 100) u120 120),Z1538,Z1538⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),(R Z6744 u68 68),(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,⟨Z3746,(R Z7356 u83 83),Z3746,Z3746⟩⟩,⟨⟨Z723,(R Z4975 u76 76),Z723,Z723⟩,⟨Z1893,(R Z5831 u126 126),Z1893,Z1893⟩,⟨(R Z2988 u60 60),(R Z6873 u68 68),(R Z2988 u60 60),(R Z2988 u60 60)⟩,⟨Z4030,(R Z7646 u92 92),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4402,Z7835,(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),(R (R Z5150 u100 100) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2154,(R Z6256 u83 83),Z2154,Z2154⟩,⟨Z3324,(R Z7062 u83 83),Z3324,Z3324⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4630,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1390 u92 92),(R (R Z5544 u100 100) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2362,(R (R Z6603 u40 40) u104 104),Z2362,Z2362⟩,⟨Z3613,(R Z7198 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z590,Z4822,Z590,Z590⟩,⟨(R Z1627 u24 24),(R Z5724 u126 126),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2738 113),(R (R Z6773 u68 68) u83 83),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3827,Z7422,Z3827,Z3827⟩⟩,⟨⟨(R u79 Z749 79),(R Z5004 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1931,(R Z5865 u126 126),Z1931,Z1931⟩,⟨(R u124 Z3100 124),(R Z6908 u82 82),(R u124 Z3100 124),(R u124 Z3100 124)⟩,⟨(R (R Z4084 u76 76) u100 100),(R Z7677 u92 92),(R (R Z4084 u76 76) u100 100),(R (R Z4084 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4448,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1265,(R Z5184 u120 120),Z1265,Z1265⟩,⟨Z2231,Z6410,Z2231,Z2231⟩,⟨Z3412,Z7105,Z3412,Z3412⟩⟩,⟨⟨Z459,Z4676,Z459,Z459⟩,⟨Z1479,(R (R Z5571 u106 106) u126 126),Z1479,Z1479⟩,⟨(R (R Z2400 u106 106) u126 126),(R (R Z6647 u40 40) u104 104),(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨Z3649,(R Z7244 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z659 79),(R Z4884 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5760 u100 100) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2806,(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),Z2806,Z2806⟩,⟨Z3875,Z7460,Z3875,Z3875⟩⟩,⟨⟨(R u15 Z766 15),(R Z5025 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1968,Z6050,Z1968,Z1968⟩,⟨(R Z3175 u126 126),Z6941,(R Z3175 u126 126),(R Z3175 u126 126)⟩,⟨Z4142,Z7726,Z4142,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4318,Z7764,(R u65 Z25 65)⟩,⟨(R u22 Z1025 22),(R (R (R Z5055 u76 76) u120 120) u126 126),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2084,Z6140,Z2084,Z2084⟩,⟨(R u127 Z3248 127),Z6993,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z291,(R Z4514 u100 100),Z291,Z291⟩,⟨Z1298,(R Z5488 u106 106),Z1298,Z1298⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z6488 u92 92),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3467,Z7147,Z3467,Z3467⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4740 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1512,(R Z5634 u106 106),Z1512,Z1512⟩,⟨(R Z2505 u104 104),(R Z6721 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3722,(R Z7296 u83 83),Z3722,Z3722⟩⟩,⟨⟨Z710,(R Z4958 u76 76),Z710,Z710⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5798 u106 106),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u113 Z2943 113),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z4000,(R (R Z7616 u40 40) u104 104),Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4356,Z7813,(R u1 Z44 1)⟩,⟨(R u22 Z1086 22),(R Z5117 u100 100),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2142,(R Z6192 u82 82),Z2142,Z2142⟩,⟨(R u63 Z3268 63),Z7036,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4564 u100 100) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5529 u120 120),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2349,Z6550,Z2349,Z2349⟩,⟨Z3553,(R (R Z7173 u82 82) u83 83),Z3553,Z3553⟩⟩,⟨⟨Z569,Z4764,Z569,Z569⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z5689 u106 106),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u49 Z2549 49),(R (R Z6749 u68 68) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3759,(R (R (R Z7378 u40 40) u83 83) u104 104),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4984 u76 76) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1899,(R (R Z5842 u106 106) u126 126),Z1899,Z1899⟩,⟨(R u124 Z2995 124),(R Z6884 u82 82),(R u124 Z2995 124),(R u124 Z2995 124)⟩,⟨(R Z4038 u120 120),(R Z7651 u92 92),(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩⟩,⟨⟨⟨Z152,(R Z4410 u120 120),Z7844,Z152⟩,⟨(R Z1181 u83 83),(R (R Z5156 u100 100) u126 126),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2191,Z6315,Z2191,Z2191⟩,⟨Z3352,Z7072,Z3352,Z3352⟩⟩,⟨⟨Z406,(R Z4640 u120 120),Z406,Z406⟩,⟨Z1400,(R (R Z5550 u100 100) u126 126),Z1400,Z1400⟩,⟨Z2367,Z6628,Z2367,Z2367⟩,⟨Z3617,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z620 15),(R Z4831 u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1631 u24 24),(R (R Z5735 u106 106) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2745 113),(R Z6782 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3831,(R Z7433 u92 92),Z3831,Z3831⟩⟩,⟨⟨(R u79 Z753 79),(R Z5008 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1941,(R Z5970 u68 68),Z1941,Z1941⟩,⟨(R u124 (R u116 Z3111 116) 124),(R Z6916 u82 82),(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩,⟨(R Z4100 u76 76),Z7688,(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4460 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1274,(R (R Z5191 u120 120) u126 126),Z1274,Z1274⟩,⟨Z2240,Z6428,Z2240,Z2240⟩,⟨Z3418,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3418,Z3418⟩⟩,⟨⟨Z471,Z4696,Z471,Z471⟩,⟨Z1491,(R Z5580 u126 126),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6652 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3663,(R Z7255 u82 82),Z3663,Z3663⟩⟩,⟨⟨Z680,Z4894,Z680,Z680⟩,⟨Z1727,(R (R Z5769 u100 100) u106 106),Z1727,Z1727⟩,⟨(R u63 Z2826 63),(R Z6829 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3880,(R (R Z7470 u40 40) u104 104),Z3880,Z3880⟩⟩,⟨⟨(R u79 Z787 79),(R Z5031 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1972 u104 104),Z6064,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3195,Z6960,Z3195,Z3195⟩,⟨(R Z4150 u100 100),(R (R Z7741 u40 40) u104 104),(R Z4150 u100 100),(R Z4150 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4164 u106 106),(R (R Z7749 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z811,(R (R Z5038 u76 76) u106 106),Z811,Z811⟩,⟨Z1977,Z6078,Z1977,Z1977⟩,⟨Z3200,(R Z6971 u92 92),Z3200,Z3200⟩⟩,⟨⟨Z258,(R Z4476 u100 100),Z258,Z258⟩,⟨Z1286,(R Z5428 u120 120),Z1286,Z1286⟩,⟨Z2246,(R Z6450 u92 92),Z2246,Z2246⟩,⟨Z3437,Z7127,Z3437,Z3437⟩⟩,⟨⟨Z480,(R Z4710 u120 120),Z480,Z480⟩,⟨Z1499,(R Z5598 u100 100),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6670,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3683,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3683,Z3683⟩⟩,⟨⟨Z694,(R Z4910 u76 76),Z694,Z694⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5776 u100 100) u120 120),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z6839 u68 68),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,⟨(R Z3934 u100 100),(R Z7567 u92 92),(R Z3934 u100 100),(R Z3934 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4328,(R (R Z7777 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z1065,(R Z5095 u106 106),Z1065,Z1065⟩,⟨Z2122,Z6150,Z2122,Z2122⟩,⟨(R u127 Z3253 127),Z7007,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4528 u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1303,Z5509,Z1303,Z1303⟩,⟨Z2318,Z6504,Z2318,Z2318⟩,⟨Z3496,(R (R Z7157 u40 40) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z518 15),(R Z4745 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u22 Z1517 22),(R Z5649 u126 126),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2518 49),(R (R Z6736 u68 68) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3735,(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),Z3735,Z3735⟩⟩,⟨⟨Z716,(R Z4968 u76 76),Z716,Z716⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5811 u120 120),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u113 Z2955 113),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4012 u100 100),(R (R (R Z7636 u40 40) u92 92) u104 104),(R Z4012 u100 100),(R Z4012 u100 100)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4372,(R (R Z7823 u40 40) u104 104),(R (R Z87 u68 68) u82 82)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z5138 u100 100),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2147,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2147,Z2147⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z349,(R (R Z4580 u100 100) u120 120),Z349,Z349⟩,⟨Z1355,(R Z5535 u106 106),Z1355,Z1355⟩,⟨Z2355,Z6566,Z2355,Z2355⟩,⟨Z3582,(R (R Z7190 u82 82) u92 92),Z3582,Z3582⟩⟩,⟨⟨Z580,Z4813,Z580,Z580⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5710 u100 100) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3764,(R Z7393 u83 83),Z3764,Z3764⟩⟩,⟨⟨(R u79 Z742 79),(R Z4993 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1919,(R (R Z5849 u106 106) u126 126),Z1919,Z1919⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6899,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,⟨(R Z4052 u76 76),(R (R (R Z7667 u40 40) u92 92) u104 104),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4424,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1235,(R Z5162 u120 120),Z1235,Z1235⟩,⟨Z2212,Z6328,Z2212,Z2212⟩,⟨Z3378,Z7081,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z440 65),(R Z4660 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,(R Z5559 u106 106),Z1447,Z1447⟩,⟨Z2376,(R (R Z6635 u40 40) u104 104),Z2376,Z2376⟩,⟨Z3633,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z634 15),(R Z4858 u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5747 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u22 Z2769 22),(R Z6810 u68 68),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3849,Z7440,Z3849,Z3849⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5015 u76 76) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1955,(R (R (R Z6004 u40 40) u68 68) u104 104),Z1955,Z1955⟩,⟨(R u63 Z3128 63),(R Z6930 u83 83),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R (R Z4118 u76 76) u126 126),Z7700,(R (R Z4118 u76 76) u126 126),(R (R Z4118 u76 76) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4174,Z7754,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5044 u76 76) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2022,Z6098,Z2022,Z2022⟩,⟨(R u63 Z3232 63),(R Z6977 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u22 Z264 22),(R Z4486 u106 106),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1290,(R Z5457 u106 106),Z1290,Z1290⟩,⟨Z2253,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2253,Z2253⟩,⟨Z3455,Z7133,Z3455,Z3455⟩⟩,⟨⟨Z484,(R (R Z4726 u120 120) u126 126),Z484,Z484⟩,⟨Z1504,(R Z5613 u100 100),Z1504,Z1504⟩,⟨Z2477,Z6712,Z2477,Z2477⟩,⟨Z3697,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3697,Z3697⟩⟩,⟨⟨Z702,(R Z4917 u76 76),Z702,Z702⟩,⟨Z1770,(R (R Z5782 u100 100) u126 126),Z1770,Z1770⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z6843 u68 68),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3978,(R Z7577 u92 92),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4340,Z7785,(R u1 Z37 1)⟩,⟨(R Z1074 u86 86),Z5106,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2134 u106 106),Z6164,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3257 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4538,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1307,Z5517,Z1307,Z1307⟩,⟨Z2328,Z6510,Z2328,Z2328⟩,⟨Z3505,Z7162,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4750 u76 76) u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1527,(R Z5662 u126 126),Z1527,Z1527⟩,⟨(R u113 Z2536 113),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3742,(R Z7349 u83 83),Z3742,Z3742⟩⟩,⟨⟨Z720,(R (R Z4972 u76 76) u106 106),Z720,Z720⟩,⟨Z1874,(R (R Z5820 u106 106) u120 120),Z1874,Z1874⟩,⟨Z2965,(R Z6869 u68 68),Z2965,Z2965⟩,⟨(R Z4022 u106 106),(R Z7642 u92 92),(R Z4022 u106 106),(R Z4022 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4388,(R (R Z7829 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z1141,(R Z5147 u126 126),Z1141,Z1141⟩,⟨Z2151,(R Z6220 u82 82),Z2151,Z2151⟩,⟨Z3319,(R Z7052 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4618 u126 126),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1364,(R Z5539 u120 120),Z1364,Z1364⟩,⟨Z2359,(R (R Z6576 u40 40) u104 104),Z2359,Z2359⟩,⟨Z3591,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3591,Z3591⟩⟩,⟨⟨Z585,Z4817,Z585,Z585⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5718 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2731 113),(R (R Z6763 u68 68) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3774,Z7414,Z3774,Z3774⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5001 u76 76) u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1924,(R Z5857 u120 120),Z1924,Z1924⟩,⟨(R u127 Z3057 127),(R (R Z6905 u82 82) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4074 u76 76),(R (R (R Z7672 u40 40) u92 92) u104 104),(R Z4074 u76 76),(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4440,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1259,(R (R Z5175 u106 106) u120 120),Z1259,Z1259⟩,⟨Z2219,(R Z6404 u92 92),Z2219,Z2219⟩,⟨Z3395,(R (R Z7100 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4664 u106 106) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1470,(R Z5567 u106 106),Z1470,Z1470⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z6640 u40 40) u104 104),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3642,(R Z7238 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4865 u100 100) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5754 u100 100) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2802 u86 86) u114 114) u120 120),(R (R Z6818 u68 68) u92 92),(R (R (R Z2802 u86 86) u114 114) u120 120),(R (R (R Z2802 u86 86) u114 114) u120 120)⟩,⟨Z3868,Z7451,Z3868,Z3868⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5022 u76 76) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1959,(R Z6036 u82 82),Z1959,Z1959⟩,⟨(R u127 Z3164 127),Z6936,(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨Z4134,(R (R Z7717 u40 40) u104 104),Z4134,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4188 u126 126),Z7759,(R u65 Z22 65)⟩,⟨(R Z940 u20 20),(R (R Z5050 u76 76) u126 126),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2028 u104 104),(R Z6122 u92 92),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3238 63),Z6987,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z282,(R Z4502 u120 120),Z282,Z282⟩,⟨Z1295,(R (R Z5472 u100 100) u126 126),Z1295,Z1295⟩,⟨Z2264,(R Z6476 u92 92),Z2264,Z2264⟩,⟨Z3462,Z7141,Z3462,Z3462⟩⟩,⟨⟨(R Z506 u76 76),(R Z4737 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u22 Z1509 22),Z5621,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R Z2501 u104 104),(R Z6716 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3716,(R Z7285 u82 82),Z3716,Z3716⟩⟩,⟨⟨Z707,(R Z4954 u76 76),Z707,Z707⟩,⟨Z1789,(R Z5789 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2920 49),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3994,Z7587,Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4350,Z7808,(R u1 Z41 1)⟩,⟨(R u22 Z1083 22),Z5111,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2139,(R Z6184 u82 82),Z2139,Z2139⟩,⟨(R u127 Z3263 127),(R (R Z7021 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4550 u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1324,Z5523,Z1324,Z1324⟩,⟨Z2345,(R (R Z6543 u40 40) u104 104),Z2345,Z2345⟩,⟨Z3538,Z7168,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z556 79),Z4759,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1547 u86 86),(R (R Z5671 u100 100) u126 126),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2546 49),(R Z6746 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3747,(R Z7361 u83 83),Z3747,Z3747⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4976 u76 76) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1894,(R Z5838 u106 106),Z1894,Z1894⟩,⟨(R Z2989 u60 60),(R Z6876 u68 68),(R Z2989 u60 60),(R Z2989 u60 60)⟩,⟨Z4032,(R Z7647 u92 92),Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4404,Z7836,(R u65 Z129 65)⟩,⟨(R u88 Z1158 88),(R Z5152 u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2155,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2155,Z2155⟩,⟨Z3325,(R Z7066 u83 83),Z3325,Z3325⟩⟩,⟨⟨(R u88 Z382 88),Z4634,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5546 u100 100),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2363,(R (R Z6604 u40 40) u104 104),Z2363,Z2363⟩,⟨Z3614,(R Z7201 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z591,(R Z4823 u120 120),Z591,Z591⟩,⟨(R Z1628 u24 24),(R Z5732 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2739 113),(R (R Z6777 u68 68) u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3828,(R Z7423 u92 92),Z3828,Z3828⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5005 u76 76) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1932,(R (R Z5867 u120 120) u126 126),Z1932,Z1932⟩,⟨(R u124 (R u116 Z3105 116) 124),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,⟨(R Z4092 u76 76),(R Z7683 u92 92),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4452,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1267,(R Z5186 u126 126),Z1267,Z1267⟩,⟨Z2236,Z6420,Z2236,Z2236⟩,⟨Z3413,Z7106,Z3413,Z3413⟩⟩,⟨⟨Z460,(R Z4684 u120 120),Z460,Z460⟩,⟨Z1480,(R Z5574 u120 120),Z1480,Z1480⟩,⟨Z2401,(R (R Z6648 u40 40) u104 104),Z2401,Z2401⟩,⟨Z3654,(R Z7246 u82 82),Z3654,Z3654⟩⟩,⟨⟨(R u79 Z660 79),(R Z4885 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R (R Z5761 u100 100) u106 106),Z1712,Z1712⟩,⟨(R u63 Z2814 63),(R (R Z6823 u68 68) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3877,(R (R Z7461 u40 40) u104 104),Z3877,Z3877⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5026 u76 76) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1969,(R Z6054 u92 92),Z1969,Z1969⟩,⟨Z3183,Z6942,Z3183,Z3183⟩,⟨Z4144,Z7728,Z4144,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4320,Z7765,(R u65 Z26 65)⟩,⟨(R u22 Z1031 22),Z5088,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2104,(R (R Z6142 u40 40) u104 104),Z2104,Z2104⟩,⟨(R u127 Z3249 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4516 u100 100),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1299,(R Z5489 u106 106),Z1299,Z1299⟩,⟨Z2295,(R Z6492 u92 92),Z2295,Z2295⟩,⟨Z3488,(R (R Z7152 u40 40) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4741 u76 76) u100 100),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1513,(R (R Z5635 u106 106) u120 120),Z1513,Z1513⟩,⟨(R u49 Z2509 49),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3725,(R Z7297 u83 83),Z3725,Z3725⟩⟩,⟨⟨Z711,(R (R Z4959 u76 76) u106 106),Z711,Z711⟩,⟨Z1820,(R (R Z5799 u106 106) u120 120),Z1820,Z1820⟩,⟨(R u113 Z2946 113),(R Z6857 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z4002,(R (R Z7617 u40 40) u104 104),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4358 u120 120),(R (R Z7818 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u22 Z1093 22),Z5118,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2143,(R Z6196 u82 82),Z2143,Z2143⟩,⟨(R u63 Z3272 63),(R Z7038 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4568 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5531 u126 126),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2350,Z6551,Z2350,Z2350⟩,⟨Z3559,(R (R Z7177 u82 82) u83 83),Z3559,Z3559⟩⟩,⟨⟨Z573,(R Z4767 u126 126),Z573,Z573⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R Z5690 u106 106) u120 120),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u49 Z2550 49),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3760,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u15 Z735 15),(R Z4987 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1900,(R Z5843 u106 106),Z1900,Z1900⟩,⟨(R (R (R Z3016 u106 106) u114 114) u126 126),Z6886,(R (R (R Z3016 u106 106) u114 114) u126 126),(R (R (R Z3016 u106 106) u114 114) u126 126)⟩,⟨(R Z4040 u120 120),(R (R (R Z7653 u40 40) u92 92) u104 104),(R Z4040 u120 120),(R Z4040 u120 120)⟩⟩⟩,⟨⟨⟨Z156,(R Z4412 u120 120),Z7845,Z156⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5157,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2192,Z6320,Z2192,Z2192⟩,⟨Z3355,Z7073,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z414 1),(R Z4646 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1406,(R Z5552 u106 106),Z1406,Z1406⟩,⟨Z2368,(R (R Z6630 u40 40) u104 104),Z2368,Z2368⟩,⟨Z3618,(R Z7225 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z621 15),Z4838,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1646 88),(R (R Z5737 u106 106) u126 126),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2750,(R Z6783 u68 68),Z2750,Z2750⟩,⟨Z3832,Z7434,Z3832,Z3832⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5009 u76 76) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1942,(R Z5986 u68 68),Z1942,Z1942⟩,⟨(R u124 (R u116 Z3114 116) 124),(R Z6917 u83 83),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩,⟨(R Z4106 u76 76),(R (R Z7690 u40 40) u104 104),(R Z4106 u76 76),(R Z4106 u76 76)⟩⟩⟩,⟨⟨⟨Z247,(R Z4466 u126 126),Z247,Z247⟩,⟨Z1277,Z5420,Z1277,Z1277⟩,⟨Z2241,Z6432,Z2241,Z2241⟩,⟨Z3420,(R Z7112 u92 92),Z3420,Z3420⟩⟩,⟨⟨Z472,(R Z4698 u120 120),Z472,Z472⟩,⟨Z1494,(R Z5581 u120 120),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6656,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3665,(R Z7256 u82 82),Z3665,Z3665⟩⟩,⟨⟨Z689,(R Z4897 u126 126),Z689,Z689⟩,⟨Z1735,(R (R Z5770 u100 100) u106 106),Z1735,Z1735⟩,⟨(R u127 Z2846 127),(R Z6830 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3881,(R (R Z7472 u40 40) u104 104),Z3881,Z3881⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5033 u76 76) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1973 u104 104),Z6072,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3196,Z6961,Z3196,Z3196⟩,⟨(R Z4152 u100 100),Z7743,(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24764 ok24764)
