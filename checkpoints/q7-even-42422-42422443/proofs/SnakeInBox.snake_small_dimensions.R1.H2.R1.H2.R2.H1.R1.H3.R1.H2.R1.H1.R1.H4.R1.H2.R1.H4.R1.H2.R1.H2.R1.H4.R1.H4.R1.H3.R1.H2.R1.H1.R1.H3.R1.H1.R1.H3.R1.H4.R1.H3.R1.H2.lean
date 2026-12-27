import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s10517 : Store4 := (node (node (node (node (node (lf 155653) (lf 100949364644900102929432590) (lf 119858042454056) (lf 101162855268408)) (node (lf 1237139) (lf 7449944167) (lf 12818464816) (lf 1237139)) (node (lf 1384489) (lf 17181941948) (lf 111055640756244) (lf 1384489)) (node (lf 102266796662930) (lf 3375457) (lf 103361341259812) (lf 102266796662930))) (node (node (lf 11208302727) (lf 7584096337) (lf 131952938975276) (lf 111056849092682)) (node (lf 14698127515) (lf 13429788193594314407980) (lf 12818743378) (lf 14698127515)) (node (lf 31339370061833) (lf 8658067553) (lf 101162049536020) (lf 31339370061833)) (node (lf 4094124061) (lf 3178869) (lf 7785381924) (lf 4094124061))) (node (node (lf 1400971) (lf 12618104422856248672278) (lf 138553095848026) (lf 7785381970)) (node (lf 10551960966120767406094) (lf 7852679251) (lf 936823494652755976) (lf 10551960966120767406094)) (node (lf 26941055131685) (lf 3391773) (lf 114356994572308) (lf 26941055131685)) (node (lf 1441222253529727008) (lf 11274616848) (lf 93465736970282) (lf 1441222253529727008))) (node (node (lf 13892706439) (lf 6510321693) (lf 12818186260) (lf 13892706439)) (node (lf 303139) (lf 8255135803) (lf 846751502910849032) (lf 303139)) (node (lf 855780147877691534) (lf 3473729) (lf 93465468026916) (lf 855780147877691534)) (node (lf 1477224663142154248) (lf 16912449552) (lf 6980075568) (lf 1477224663142154248)))) (node (node (node (lf 1204359) (lf 113813078204559) (lf 981877084186689576) (lf 936852082760745020)) (node (lf 1515671) (lf 66527500755017) (lf 105015306502194) (lf 1515671)) (node (lf 57727112241189) (lf 2105591) (lf 91265639432212) (lf 57727112241189)) (node (lf 1515577) (lf 3490145) (lf 111056849027108) (lf 1515577))) (node (node (lf 11208417415) (lf 62127843385361) (lf 131953073193006) (lf 111058459787338)) (node (lf 14698373275) (lf 7449731119) (lf 828737101985120264) (lf 14698373275)) (node (lf 12349415590) (lf 1056881) (lf 936852081955274772) (lf 12349415590)) (node (lf 8389107741) (lf 3252619) (lf 91266444820518) (lf 8389107741))) (node (node (lf 11544002698) (lf 104576584825608357357961242) (lf 16107110512) (lf 7785513052)) (node (lf 1269903) (lf 204517216788594) (lf 747672308155727880) (lf 1269903)) (node (lf 33538393350181) (lf 3227941) (lf 7248510996) (lf 33538393350181)) (node (lf 614467) (lf 927836086473162768) (lf 101162049536048) (lf 614467))) (node (node (lf 82209907429036952849072136) (lf 778331) (lf 12818186276) (lf 82209907429036952849072136)) (node (lf 10773096719422698307588) (lf 2072701) (lf 909801899304763400) (lf 10773096719422698307588)) (node (lf 3288719405) (lf 3162439) (lf 6174408740) (lf 3288719405)) (node (lf 119860593516682) (lf 10469965852) (lf 936846584531517490) (lf 119860593516682)))) (node (node (node (lf 2483101701) (lf 1712209) (lf 783720899605282860) (lf 103361341440060)) (node (lf 101165808402568) (lf 13282160193960348811304) (lf 108864469827654) (lf 101165808402568)) (node (lf 57728185999399) (lf 2056439) (lf 114354578391060) (lf 57728185999399)) (node (lf 11585104750433446215706) (lf 3342691) (lf 114355383959588) (lf 11585104750433446215706))) (node (node (lf 40133315338247) (lf 16107839694) (lf 95663954657326) (lf 114356457717840)) (node (lf 12684861595) (lf 62129722695729) (lf 74772964868104) (lf 12684861595)) (node (lf 32438747504683) (lf 3187075) (lf 108857825738772) (lf 32438747504683)) (node (lf 139100905906333) (lf 3391869) (lf 91267250487334) (lf 139100905906333))) (node (node (lf 1409180) (lf 137453853434010) (lf 1135026961187078234) (lf 1409180)) (node (lf 8191210140627507527822) (lf 7986798679) (lf 765686710691774472) (lf 8191210140627507527822)) (node (lf 12684992683) (lf 3162407) (lf 91262686642212) (lf 12684992683)) (node (lf 56630687883271) (lf 11677319184) (lf 111056177938480) (lf 56630687883271))) (node (node (lf 12013756563) (lf 1827023) (lf 12818743332) (lf 12013756563)) (node (lf 88859811120682653817520134) (lf 68726792364093) (lf 936823497069035528) (lf 88859811120682653817520134)) (node (lf 3288703017) (lf 3457359) (lf 909828284765110308) (lf 3288703017)) (node (lf 6241787979) (lf 6420241649148895789096) (lf 97864320385074) (lf 6241787979)))) (node (node (node (lf 4764852231) (lf 53331750412305) (lf 11543314476) (lf 103361878523964)) (node (lf 6107389979) (lf 8389501035) (lf 122609103372362) (lf 6107389979)) (node (lf 57727649128485) (lf 1958111) (lf 909828284765110292) (lf 57727649128485)) (node (lf 9224227824150619963546) (lf 3260781) (lf 6174687268) (lf 9224227824150619963546))) (node (node (lf 11275411590) (lf 63228026216531) (lf 13825409102) (lf 114356994670672)) (node (lf 270351) (lf 17181843694) (lf 74770012209160) (lf 270351)) (node (lf 95669055742090) (lf 3490065) (lf 114354712870932) (lf 95669055742090)) (node (lf 1564859) (lf 11274616867) (lf 801734199945347114) (lf 1564859))) (node (node (lf 5301985295) (lf 8389369947) (lf 891817738707189768) (lf 5301985295)) (node (lf 270353) (lf 13872528070710259417144) (lf 74774038839304) (lf 270353)) (node (lf 11142328842871013457934) (lf 3391803) (lf 91266713174052) (lf 11142328842871013457934)) (node (lf 57729796874311) (lf 14630469648) (lf 114356457701424) (lf 57729796874311))) (node (node (lf 1243008891726479364) (lf 106390194929471084095471648) (lf 105014769713194) (lf 1243008891726479364)) (node (lf 100067236446375) (lf 17181942010) (lf 74774576070664) (lf 100067236446375)) (node (lf 7583703057) (lf 3424599) (lf 909830483788398628) (lf 7583703057)) (node (lf 1495254456089575498) (lf 102265856147496) (lf 936849883737489464) (lf 1495254456089575498))))) (node (node (node (node (lf 155655) (lf 114912858300615) (lf 11275075624) (lf 909830484325384252)) (node (lf 1237127) (lf 7047274567) (lf 12818546736) (lf 1237127)) (node (lf 26940786663461) (lf 1007727) (lf 114354578292756) (lf 26940786663461)) (node (lf 101717107957927) (lf 3408225) (lf 108858899480612) (lf 101717107957927))) (node (node (lf 13355786375) (lf 6510223377) (lf 11543707692) (lf 111057654399050)) (node (lf 14698111123) (lf 1957999) (lf 14966161500) (lf 14698111123)) (node (lf 57728186064937) (lf 1056893) (lf 101162317971476) (lf 57728186064937)) (node (lf 8389107771) (lf 3277173) (lf 7248609316) (lf 8389107771))) (node (node (lf 1663115) (lf 12618104422856248573974) (lf 16107044960) (lf 7248609362)) (node (lf 1319067) (lf 7852679219) (lf 74772964999176) (lf 1319067)) (node (lf 33538393350187) (lf 3359007) (lf 6174687252) (lf 33538393350187)) (node (lf 1441222253529661472) (lf 1080956277062172688) (lf 97864319909936) (lf 1441222253529661472))) (node (node (lf 13892968591) (lf 68725987057693) (lf 12818645012) (lf 13892968591)) (node (lf 319523) (lf 16980599003) (lf 846751503716155400) (lf 319523)) (node (lf 1071961176664260774) (lf 3506497) (lf 93465736462372) (lf 1071961176664260774)) (node (lf 6107553867) (lf 131948912115728) (lf 7248609328) (lf 6107553867)))) (node (node (node (lf 1204363) (lf 8191291231262545068174) (lf 9298140890235679752232) (lf 936852083834486844)) (node (lf 1319049) (lf 66528037642313) (lf 105015306780722) (lf 1319049)) (node (lf 31339370061863) (lf 2105583) (lf 828755793682972692) (lf 31339370061863)) (node (lf 8120639543) (lf 3514795) (lf 111057654333476) (lf 8120639543))) (node (node (lf 13355901063) (lf 62128917192721) (lf 11677925422) (lf 111058459885642)) (node (lf 1286173) (lf 16175194319) (lf 846751500763037704) (lf 1286173)) (node (lf 11342758024) (lf 1056865) (lf 103360267517972) (lf 11342758024)) (node (lf 103916399599773) (lf 3424633) (lf 801732000922091558) (lf 103916399599773))) (node (node (lf 1278090) (lf 104576584825608357357895706) (lf 16912449656) (lf 7785513064)) (node (lf 1564827) (lf 204517485224050) (lf 6936723444023752441864) (lf 1564827)) (node (lf 59926672416805) (lf 3260709) (lf 7785381908) (lf 59926672416805)) (node (lf 680003) (lf 94564442800144) (lf 101162317971504) (lf 680003))) (node (node (lf 10035389090458612408328) (lf 778327) (lf 12818546724) (lf 10035389090458612408328)) (node (lf 1315073083908046852) (lf 68727329366109) (lf 936823494787334152) (lf 1315073083908046852)) (node (lf 3288719401) (lf 3424585) (lf 6979715108) (lf 3288719401)) (node (lf 13826089098) (lf 981870487116922908) (lf 936846586813218866) (lf 13826089098)))) (node (node (node (lf 2483200005) (lf 5436465225) (lf 8855220876281263800364) (lf 103361073086524)) (node (lf 1269787) (lf 7315742795) (lf 1004417079669555274) (lf 1269787)) (node (lf 57727112241161) (lf 2056431) (lf 6174408724) (lf 57727112241161)) (node (lf 103916399648923) (lf 3178857) (lf 114356189265956) (lf 103916399648923))) (node (node (lf 40133315338245) (lf 16107839694) (lf 12483231802) (lf 114356994588752)) (node (lf 12684894365) (lf 62129454063665) (lf 74774038609928) (lf 12684894365)) (node (lf 102816082665643) (lf 3219847) (lf 111056177938452) (lf 102816082665643)) (node (lf 138551150198956) (lf 3416479) (lf 91266713714726) (lf 138551150198956))) (node (node (lf 1171471) (lf 1126021967331803290) (lf 105012487553032) (lf 1171471)) (node (lf 2214830097) (lf 7986667575) (lf 828737101985349640) (lf 2214830097)) (node (lf 12617883818) (lf 3359023) (lf 828753594659684388) (lf 12617883818)) (node (lf 98531217785703672605851654) (lf 95662343831568) (lf 114354712870960) (lf 98531217785703672605851654))) (node (node (lf 97866870866067) (lf 12987084341976450695248) (lf 105014500917286) (lf 97866870866067)) (node (lf 100617059377319) (lf 114852675792889672658419804) (lf 74772965376008) (lf 100617059377319)) (node (lf 3288702993) (lf 3490127) (lf 101161244229668) (lf 3288702993)) (node (lf 7315529803) (lf 94569274638376) (lf 846777891189915704) (lf 7315529803)))) (node (node (node (lf 4765048839) (lf 6510223433) (lf 113261241024556) (lf 108858631225414)) (node (lf 10537361555) (lf 8389533805) (lf 122609505894480) (lf 10537361555)) (node (lf 31338833158153) (lf 1958079) (lf 936849882931986452) (lf 31338833158153)) (node (lf 9224227823600260169882) (lf 3285391) (lf 7248429092) (lf 9224227823600260169882))) (node (node (lf 5033287691) (lf 12470512451469747699730) (lf 786518) (lf 114356994768976)) (node (lf 221207) (lf 16175186128) (lf 828737101985251336) (lf 221207)) (node (lf 102266125508746) (lf 3178773) (lf 114355383959572) (lf 102266125508746)) (node (lf 1564855) (lf 11274838056) (lf 846770195682263082) (lf 1564855))) (node (node (lf 11745222795) (lf 6241869853) (lf 105012488110088) (lf 11745222795)) (node (lf 6509830161) (lf 2056315) (lf 801715508247674888) (lf 6509830161)) (node (lf 131403384971431) (lf 3350935) (lf 846770192460890148) (lf 131403384971431)) (node (lf 57729259986953) (lf 786448) (lf 114356994572336) (lf 57729259986953))) (node (node (lf 151734483853316) (lf 12987084341976450596896) (lf 105014769811498) (lf 151734483853316)) (node (lf 95668787273862) (lf 140754468946108) (lf 74774039298056) (lf 95668787273862)) (node (lf 1466419) (lf 3359067) (lf 936852081955274788) (lf 1466419)) (node (lf 182525104881738) (lf 11274879016) (lf 101161244442680) (lf 182525104881738))))) (node (node (node (node (lf 77978150488493595035746308) (lf 114912858300559) (lf 131952670539816) (lf 909830486607085628)) (node (lf 1499287) (lf 7047274535) (lf 12818645040) (lf 1499287)) (node (lf 31338833174565) (lf 14093889000144529899614) (lf 6174310420) (lf 31338833174565)) (node (lf 9076653869361651925142) (lf 3440993) (lf 936859778536783908) (lf 9076653869361651925142))) (node (node (lf 11208351879) (lf 7583965201) (lf 138550008840236) (lf 111058459705418)) (node (lf 12550627467) (lf 7584211023) (lf 12818677864) (lf 12550627467)) (node (lf 57727649128457) (lf 8658034785) (lf 891816085010481172) (lf 57727649128457)) (node (lf 4094009373) (lf 3309941) (lf 7785512996) (lf 4094009373))) (node (node (lf 11476787339) (lf 1794139) (lf 983136) (lf 7248609372)) (node (lf 1319055) (lf 8255332435) (lf 74773770305544) (lf 1319055)) (node (lf 59926672416811) (lf 3178789) (lf 7248429076) (lf 59926672416811)) (node (lf 1441222253261226016) (lf 783720896249823248) (lf 846777889042399280) (lf 1441222253261226016))) (node (node (lf 10035389081661512728584) (lf 8389369885) (lf 12818743316) (lf 10035389081661512728584)) (node (lf 352291) (lf 16980598971) (lf 846751503984590856) (lf 352291)) (node (lf 1071961176664260750) (lf 3522881) (lf 101158828245028) (lf 1071961176664260750)) (node (lf 7181393995) (lf 113256140750864) (lf 891810590539431986) (lf 7181393995)))) (node (node (node (lf 9799024774) (lf 8781650092566125265038) (lf 1134999473396383784) (lf 936852084371357756)) (node (lf 1515681) (lf 66528037642281) (lf 909835989198389318) (lf 1515681)) (node (lf 26940786663433) (lf 2105567) (lf 846770192460890132) (lf 26940786663433)) (node (lf 12416639145) (lf 3539297) (lf 111058459639844) (lf 12416639145))) (node (node (lf 13356032135) (lf 16107839694) (lf 138550143057966) (lf 114355383976016)) (node (lf 51131384569877) (lf 16175194287) (lf 909801896485748744) (lf 51131384569877)) (node (lf 12349415560) (lf 17249050865) (lf 103361072824340) (lf 12349415560)) (node (lf 139100906021037) (lf 3449251) (lf 828753597881057318) (lf 139100906021037))) (node (node (lf 1409162) (lf 137453853434058) (lf 113256140750920) (lf 1409162)) (node (lf 1237135) (lf 204517485248629) (lf 747672311913824264) (lf 1237135)) (node (lf 59927477755949) (lf 3309861) (lf 7248609300) (lf 59927477755949)) (node (lf 47834058006599) (lf 1080958476085461008) (lf 936852081955274800) (lf 47834058006599))) (node (node (lf 1204243) (lf 778319) (lf 12818645028) (lf 1204243)) (node (lf 1315075282931302404) (lf 68727329366077) (lf 936823495458422792) (lf 1315075282931302404)) (node (lf 3288719377) (lf 3391821) (lf 7248150564) (lf 3288719377)) (node (lf 14631395466) (lf 9298140883638609985564) (lf 97864320254002) (lf 14631395466)))) (node (node (node (lf 1105927) (lf 6510223439) (lf 783720901215895596) (lf 103361341521980)) (node (lf 3959660571) (lf 7315742763) (lf 122609103241290) (lf 3959660571)) (node (lf 31339370061861) (lf 2056383) (lf 97864319909908) (lf 31339370061861)) (node (lf 138001394393259) (lf 3211625) (lf 114356457701412) (lf 138001394393259))) (node (node (lf 9740205152082650513412) (lf 16107839694) (lf 16107044936) (lf 114356189364304)) (node (lf 103364831715482) (lf 111225898279995991998988336) (lf 747672307484622856) (lf 103364831715482)) (node (lf 96218878664843) (lf 3293449) (lf 111057654333460) (lf 96218878664843)) (node (lf 138551150198940) (lf 3359103) (lf 936842186350526506) (lf 138551150198940))) (node (node (lf 3154255887) (lf 6510321755) (lf 860280996443275272) (lf 3154255887)) (node (lf 270365) (lf 66528306077753) (lf 936823494652854280) (lf 270365)) (node (lf 1433647) (lf 3408175) (lf 846767993437601828) (lf 1433647)) (node (lf 13826056326) (lf 1080959575597105168) (lf 114355383959600) (lf 13826056326))) (node (node (lf 151734483853330) (lf 12986944728738600452128) (lf 105014501376038) (lf 151734483853330)) (node (lf 96218610196615) (lf 114852675792889672658288700) (lf 74774039117832) (lf 96218610196615)) (node (lf 7583703085) (lf 3162451) (lf 101162049536036) (lf 7583703085)) (node (lf 7315628107) (lf 95668786282536) (lf 846777892263657528) (lf 7315628107)))) (node (node (node (lf 9597689991) (lf 7583965257) (lf 11543429164) (lf 936859778671050826)) (node (lf 10537361547) (lf 7584194605) (lf 122609506025552) (lf 10537361547)) (node (lf 57728185999397) (lf 9445859000902036996286) (lf 101160573141012) (lf 57728185999397)) (node (lf 1548349) (lf 3457393) (lf 6980075556) (lf 1548349))) (node (node (lf 1171595) (lf 12470512453668770955282) (lf 14630518874) (lf 114356994801744)) (node (lf 221199) (lf 140753663541456) (lf 846751500763168776) (lf 221199)) (node (lf 102266259726474) (lf 3277077) (lf 114356189265940) (lf 102266259726474)) (node (lf 1564847) (lf 774711497837576208) (lf 891806191956049962) (lf 1564847))) (node (node (lf 13892706443) (lf 68725718605853) (lf 105012488142856) (lf 13892706443)) (node (lf 794657) (lf 8389615707) (lf 828737105206640648) (lf 794657)) (node (lf 131403384971407) (lf 3375425) (lf 891806189405683748) (lf 131403384971407)) (node (lf 57729796874249) (lf 16107044880) (lf 6174687280) (lf 57729796874249))) (node (node (lf 1237015) (lf 942187) (lf 105014769844266) (lf 1237015)) (node (lf 100066833784966) (lf 140754468946108) (lf 74774576201736) (lf 100066833784966)) (node (lf 12483739827) (lf 3391835) (lf 103360267517988) (lf 12483739827)) (node (lf 1695823) (lf 113260972589096) (lf 101162318266424) (lf 1695823))))) (node (node (node (node (lf 1138823) (lf 114912858267791) (lf 138549740404776) (lf 936852082089656380)) (node (lf 1237129) (lf 6912794663) (lf 12818743344) (lf 1237129)) (node (lf 22542605918217) (lf 2105595) (lf 7248052244) (lf 22542605918217)) (node (lf 9076653869361651826838) (lf 3473761) (lf 111056177938468) (lf 9076653869361651826838))) (node (node (lf 13355835527) (lf 62128917192777) (lf 11677728814) (lf 111057654480970)) (node (lf 14698111115) (lf 7584210991) (lf 12818743404) (lf 14698111115)) (node (lf 57728185999369) (lf 8657969249) (lf 909830483788398612) (lf 57728185999369)) (node (lf 8389107757) (lf 3342709) (lf 828753594659766310) (lf 8389107757))) (node (node (lf 13624500363) (lf 51133398278219) (lf 16912449632) (lf 7785480284)) (node (lf 1269911) (lf 7718199347) (lf 74774038741000) (lf 1269911)) (node (lf 59926403964965) (lf 3195173) (lf 6980075540) (lf 59926403964965)) (node (lf 581699) (lf 11543085072) (lf 936849882931986480) (lf 581699))) (node (node (lf 10035389090458612408334) (lf 794719) (lf 105014769303588) (lf 10035389090458612408334)) (node (lf 1315075283132653602) (lf 16846119099) (lf 909801897023062024) (lf 1315075283132653602)) (node (lf 1071961176664227982) (lf 3547567) (lf 114354578391076) (lf 1071961176664227982)) (node (lf 6107521035) (lf 1080977167783411728) (lf 909824989048946738) (lf 6107521035)))) (node (node (node (lf 1409359877) (lf 8781650092016033906830) (lf 95669054717996) (lf 103360267698236)) (node (lf 1515657) (lf 66527500509225) (lf 108864469696582) (lf 1515657)) (node (lf 57727649128487) (lf 2105535) (lf 101158828245012) (lf 57727649128487)) (node (lf 11585104750433446281242) (lf 3162467) (lf 114354712870948) (lf 11585104750433446281242))) (node (node (lf 1122313) (lf 1712334) (lf 927837185985019950) (lf 114356189282384)) (node (lf 10478164998020239958042) (lf 16040714415) (lf 936823494652624904) (lf 10478164998020239958042)) (node (lf 1400875) (lf 3162371) (lf 103361341259796) (lf 1400875)) (node (lf 139100906021021) (lf 3187075) (lf 846767996390572070) (lf 139100906021021))) (node (node (lf 11544002698) (lf 122060489179290) (lf 131948912312392) (lf 11544002698)) (node (lf 1564815) (lf 8121147479) (lf 747672312182259720) (lf 1564815)) (node (lf 59927477723173) (lf 3326245) (lf 7785512980) (lf 59927477723173)) (node (lf 56630687899719) (lf 94566053412880) (lf 936859778536783920) (lf 56630687899719))) (node (node (lf 5570207763) (lf 1827035) (lf 12818677796) (lf 5570207763)) (node (lf 88859811084653856798556166) (lf 68727329235005) (lf 936823496263729160) (lf 88859811084653856798556166)) (node (lf 7583703087) (lf 3359055) (lf 97864319909924) (lf 7583703087)) (node (lf 119860593516682) (lf 1134992876326617116) (lf 97864320352306) (lf 119860593516682)))) (node (node (node (lf 4764803079) (lf 7583965263) (lf 100067101294636) (lf 103361341620284)) (node (lf 6107144219) (lf 7181262891) (lf 111063493083210) (lf 6107144219)) (node (lf 26940786647049) (lf 2023663) (lf 891813885987192852) (lf 26940786647049)) (node (lf 9224227824150620029082) (lf 3244397) (lf 114356994572324) (lf 9224227824150620029082))) (node (node (lf 11342520455) (lf 1966289) (lf 983112) (lf 114356457799760)) (node (lf 270363) (lf 111225898279995991730552880) (lf 765686706262540296) (lf 270363)) (node (lf 102266259734699) (lf 3457297) (lf 111058459639828) (lf 102266259734699)) (node (lf 138551150084252) (lf 3383707) (lf 93465468076074) (lf 138551150084252))) (node (node (lf 5301739535) (lf 68725987057755) (lf 860285394489851912) (lf 5301739535)) (node (lf 6509830173) (lf 13872528070710259515448) (lf 74773770403848) (lf 6509830173)) (node (lf 26941189349415) (lf 3359035) (lf 91266444738596) (lf 26941189349415)) (node (lf 1630342) (lf 12482723856) (lf 114356189265968) (lf 1630342))) (node (node (lf 151734014066692) (lf 12987084341976450695200) (lf 105014501408806) (lf 151734014066692)) (node (lf 819750800968704134) (lf 114852675792889672121417788) (lf 74774039199752) (lf 819750800968704134)) (node (lf 3288670225) (lf 3342675) (lf 101162317971492) (lf 3288670225)) (node (lf 7315628113) (lf 783718700582027304) (lf 846777892800528440) (lf 7315628113)))) (node (node (node (lf 10134560903) (lf 5436416017) (lf 11543511084) (lf 936859780952752202)) (node (lf 12550643867) (lf 8389500973) (lf 12818645074) (lf 12550643867)) (node (lf 57727112224777) (lf 2105473) (lf 101161244229652) (lf 57727112224777)) (node (lf 4094124077) (lf 3482023) (lf 7248511012) (lf 4094124077))) (node (node (lf 1269899) (lf 47834326425623) (lf 14630715482) (lf 6980075602)) (node (lf 188431) (lf 17181843664) (lf 909801896485879816) (lf 188431)) (node (lf 1417261) (lf 3293461) (lf 114356457701396) (lf 1417261)) (node (lf 3825606689) (lf 783718697226534928) (lf 936842188229836842) (lf 3825606689))) (node (node (lf 11745222791) (lf 8389402717) (lf 105012488208392) (lf 11745222791)) (node (lf 1319069) (lf 8389615675) (lf 7453331357280361742344) (lf 1319069)) (node (lf 131403384938639) (lf 3408193) (lf 936842186350477348) (lf 131403384938639)) (node (lf 1477237857751474246) (lf 983056) (lf 7248429104) (lf 1477237857751474246))) (node (node (lf 5838921751) (lf 13060808272824844697634) (lf 105014769909802) (lf 5838921751)) (node (lf 100067236438150) (lf 16980590780) (lf 103358119837716) (lf 100067236438150)) (node (lf 12483715218) (lf 3318163) (lf 103361072824356) (lf 12483715218)) (node (lf 100949364644900102929465358) (lf 11274993704) (lf 101162855137336) (lf 100949364644900102929465358))))))
set_option maxRecDepth 524288 in
private def p10517 : Prog := (q (q (ReplayFast.packedGroup 6 0x15aa0d2c1a5034e15d408b85c8834f049408f8564834b134c26e81190975068e16782d68343097c130825507d9063e0c8818f03850666098819f05c202641d68191031f0d641af4185808204e20bdc0dd075904be157812e82c307fc1b88386826b09dc1ca82f48267016c0b3412f80c6059a060c13502c902961ab80c1031e01f40bd8184813b03cc0b18161062e03340c3409580c60e6a02ac445089e0152035c37d070501561ef806b012a015421181730b9a06940d3819f07d2112c219809f05ca010409c809d00d6015421183df02e6112414e85d880ab0f7c035809500aa02940bc816d089210ac04e844b026610cc0d1812f088904ce15681c1057904be0358227012a1822052c44500d6175412f8255089610fc04bc0a1057d015609f83df01b201ac1f4805502f205b4224842b013a112c222820104c6025a04ec32d0cb501561f4806b012a17340d481a1089610cc02a842b02660b9406480a9014a059421f82af03de10e40f185ce80ab0f7c1f480d900aa0cdc1c3844506560984078409381360274006406b80d60f7c115816d08560ab4049844b015f0cb415c4093812a02bc1ef806b02e6108c0b6842b012610cc0cc80c50389024e057822b00d60f7c04a816d0856111419580d9044e03c41c08357055a0b7c0d1822f00c6059409780df016a024c0c8422b80d60f7c0bc8448838b027c05a406b888a0254057823706560f7c06c822701e207141c38189066e01ac017866a844f025412f8255089610fc19682fc835b0ccc1a34199813e06b2069c337070e09d2057c3e9088a09841ef80d3046e0cac0788387066e015421582ad044e05cc04b844b065a19ba04bc42307060d04069809503520bdc05784330126025c099843f05ce0662113c0d3065603c41c3833700aa10ac1d18067034a068402984230cba10ca02ac05502da019a100c263064203c20e0c133060e0c2c0cc80c90cb906b6099865d0626066206bc0dd065609ea06ac0d90761025606a82bb012903561ef844501aa05cc211809502da10ac15680d702a2059206bc063045d03560ce83ae812b112404a819d088a0c9c0e080d5035e06c421180dd02ea0ecc1d1836107220a7412a82b5087e0a8c15282a705c602841f2825281ab112c2228449033a097c06e822b07bd0256028809507bd02460668090812b111411180d7035a10cc1f48261065602541f4405980b2080204ac09501aa06741ce40d781ae06da0e0c227086d035e14d844907d2112c22282630642035c0ce83df036a088c078866507060e1c1c6842b06820cdc1b282ad015e070432e80bd031203140668065005e024203fc2d300fe090a17bc09504c6035c1cf429b87d2112c14d8444845708ac0bc83a28537098c19080d7033a088414d80f107060e1c1c7839105ee0c0c15a817907bd0ade02b820103b60ada332c16d00aa0ec60e183b100cd19760998164889f088c1ef43e58cce10e4215806302c90ede1d683b586c60e2413d43b38652070a1d8c33906c50ebe21b80dd0656070c1b18389043609ea1d6c32b03850e8e19581c30cba03c21cfc383068202ba1cec0af0cca03c21cdc2af02c9092616e8248872b0e3c1c1438b822615aa1b9c0db04460f94078436781c2113a13cc1c7072903b600980ec81e3099c13c40e381c603c2077c0e301dd03ae07080ea81cf0384073426d81c203b211dc1cb0475074e0e381d2849709a412541ff84da07fa1b2c36706c90d6e1c5837286730e2c19c434f86b60d3a1c8c39f07390dc61cf837086f30eb41bc436b875a0daa1c7c3b307610df61d9837c86db0ecc1b6435987660d62182c3b7060903061db80c086f70edc1bd436f876e0dba1abc3b706ad0dd61cd83a284ff0ebc13f4005875e00121a1c3af06e90c161da830484ff0e3c13f432f872209fa060c343018100161978004849309a4124424184d60902121c26b048508061368200847b072c11e427784ce09da139c26704e509d61338274857f09bc15f4163837a058a107c271041d0936137824c841709c4105420d84e208320c3c1bb030d066e0dc819a830b06ec0c2425184de0942127c26f049d094e13782528cdf0ab415c405f86460e9202dc05f00b6003213dc26704f519b604d800c87570eb41d5419786120c4417c40c78372065a061c0c3018e0242335c37f0cd3037c06380b486ff037c048433586fe0cd20ccc1b903310b960dc82e50331199e023813a82cf06f40b3444f80de004c076833f889e01da191c37f067d070619181c08cb3004432c40fd830603f20f4c04303d10d4e1db83528ccb0e0c1a0c3b30681198e02181ea85fb0b8c17e4661808607b232fc1b105fd071613380dd038a09e432ec36307130e2c1c441c581ba071232dc2ad05791966070814f01d9195e08f80e887530bac165439787520e5a32ac0b30091194e17682ca80f301bc03c465183960b04037823c8c9f01e4227c34b067b0e6c19e42bf85c6094215dc2bb06160afa226c04703d505960de8164860309c4157820e85ff0bfc183830086d3020c068433186620da21cac28303a50cce199839482c306f40b04351875e0d421f2c06b070e0cde1cf83368107020c040800c81fb00b407e421d813a02840f640e981c203a210bc217043a113c11183e2843b086c10f821307c9085e10e8221042e1132326c0dd0381) (q (ReplayFast.packedGroup 6 0x4be09781ea831f110c11183dc821f02f42a9810f0ae902f608c80bc830301040a940f183fa074a063c2c100de08aa035c0f100d6092a060c1ad031a125413884a303e608b424d40a781820aaa051c0a7014502a605482e7018d028e051800c82d309ac133843a82b30bbc155413b827e03b2013c209004d04c6021800c822b0bb41504111808e07b2082c195027502e605c8105023a04442a840d98516101205ec103022a16b202bc0d90652015c0e140b98b920a1c2b240b786260c1c15c407b82d2067c0988329054e01ec0ac80b9017a063a03dc35506a60d641ae8191016e0eca03ac07b000201d206ec0dd0301080e0088202820b16a4082856a850f04242d3410d821a0ab2089c4d9023e15b2083c1130b66168c08384fa8227044c2638109099d044e08f8112821b043414383028227156408985a285870b0c16542ad85a6135c15684b885a70b4c1c5855085a7047c08385a8855f135c08e84b8855b047c08484c885570b0416542a5854a138c25e810909950a96152857f02261552152c107023e16ba151c5d9028e16d213dc56b0b6e051c2f1425381ba0cac1db423184220aea0b5c0db02d5089e1c782f282df05bc0bc822682df0f440b783dc84370f6c0b6842681cf0a0c0734215807e00f40684027804e07520b9c2df0282052c2e085bd03b613420a2c1450ab504861528121034901660b482d280930124156805902d205cc1e8405980920ab402c825307950736157830880b3073402c8049055a10540b683ce80b3012415582ad00b208c40b4821480b301640e6c16902e6012415683d080b30c9402482ab055a0a8c06e8419081e106c13d838106de01640e6841c82e30aac0b8421584360852169c17307a508c611182308593011409c42158862085421742af829616fc0a08594850f046408184cc822f01bc14a410d824a043408b855684a705b42084231879208541e54177855608ba0b8c22f057505ae192827a81a7034c03240ff81fe05dc0b8816b078905de07f83bd02d20efa07fc17702e603fa109c213024a046426042138b26045c277417582ea0b4c164417f85e20bb42ff415b8a8e01bc31f4129811e04a2091c2530691012616b8175055e08c409182f505ae0b940ad81750292052c0a0803700920abc17e821302fd056e0a0814b02ea0abc1188175055e0bf4109815a82ff0c6c18c860b0b7e01040ae865506d1056e2df815b0255012601f866d0091006e143801a80e301c40bf4185802603a2091c2d7062a0b8417a8175055e08c40ba812902b60c3401082af030a0bf40ea81d9062d042e091810b0aad05d60ba82f685eb0bd416b43178aba05142c142fd82ea0bf217ac17505e90c5604782e0861b0c542d14303896a043c26242e185ae05d418182e105ed0b7e18682df028a15840ed855c862b05142b0430d898e051425b4185830a0c262ca81450abd0c0e0ba82f705ea0c0c17e421382e6084c1f34303855e04ac07a815b03aa0b7c0a285610abe077425b41938056075a0bfc19302fd0bf60b983e285ef05cc0b483d485eb05cc0b883c285cb05d416b42e1855e08c2027c03f0162013a16fc5a3098e076c2c142b581ba0cac1da82b485a705bc0bc83c481e705d416940ef81e603ba16bc42102f20f1a169c17307b90b261e6816d082508a6020804c830b056c0c24219813601ca02bc22900ad049e09381ee82c308640b042bd802603aa15bc0110cad03be04280ee81db038407642b5865619320cdc1b3036e027c0cd42a5834a045409184c482cb010401e816484a30284128411b804e0342034c121024e046a02bc2a500ae0d8c1b0833906b60e4415b80688567010409d429786160c4c17c41a3864a068a02fc01300bd06a603781a8852b004c32780ea852301bc0f7426f8c9e09b2126c0ad05de017a101c11f01d5030606080ea83d3060c0be419982320662072c0e50579017e160805f00f1006600c800480bf017c16541ad86320c3415c418d84de09c40f44187805a075a077c18d030d039e09280e68037006c077408d85c60932044c1ad01d100d6046808901a1000e001803483a70a0c0ed801703a507fe10181d5000e07aa0dcc375073106a6123823c8017002c025419985660a420c0c169033104f6141829081ff05b41f840f985aa0152073c2b10521032e021813c801307fc15a81bd037603e408080ff004206e4003813d001206040738015052a06a424880cb091e07b40fa848c852b11b4252847b028e127c1b38462835306e40de813d0352119c23f847d00220b2423c80eb01820ea20d4c283038e03940d4847108de0b2414a827f05a611aa0d4c0e503b60a0c0e38011052e122c2538295028e128407482c703510a5e0728283038e0b240758345066209fc13c8297052a07f40f5849685a70e841d442c985860b0424440e788be117422c845b08a6115422b8295038e0a0c0708147058609fc1a280e6857b0a5413f40cb862a032c12842b5837606f414ec02d01fd0a6e003804a84c7008c0eb4253872e0a82115c07700be0b22113c16d08510806021804a83ff11cc23a831b061e06f423b82b9056210a40b683dc83df004c19f80ea81830dd41a5405b801a016c06041c586120c5c15c416181b6015c0b0827a838302a41738250826b0c8409a41a9869e0cba0d3c5e309f6045c2d1411b8236) (ReplayFast.packedGroup 6 0x5ba02ec05d041501ae177854880cf0524165400f80aa140c00784c080bf198c1028201043a022a000c00104d9014605580748007004c15e81ef00060d3200ac04b03020142002c06b01c2017c0fa8293039201f40ad85470c7e191c00980ed00ce0b041a281e704fe0d0c002823b002a07440eb861a80fb01242f04077802601dc0f7833d02020d2c09d81ac80d7017c0fa859c80bf14d42c5862b0c4e188c175806704b6017a033c2c10ca20ddc1a1834f0742060c0764033819e00ca032c081043101560088013095d011e2a7854b08ca07d40fb85370a82010c10086630cc2081404180d103d501160b683e0807702a42fb85f305d617d2019c045020900c612a8259081900661fd8403003202ac0188075067a0d2c1e0821f01b6011c13a8387066e0e141bc805507fe0b3c12080bf00ca05e42cc401980aa0f0410f8047006200ec03780ab00ea0cec1a1801901b208ea00cc3c1043e011c018803b07760ee40198018807702ac03a833b06860f0406d84010ca2070c0f58097058a067409a8406806702ac03a8323074a0cec10f80db047e01f4167832504ea0e141d5836b03c200bc03582ab021e0dfa00cc2cf064a00c403780ab00ea0cec1e0821f01b6011c13a8387066e0e0c1b6838506f20ee4121803b0cbe0fcc024814d03f6019c0198018807702ac018807506760d0c03f8651007501fe20383c1043e036c0238275070a0de41678243039e00c4055807506760e0c1b683bb077208e413f81e5053207e2035c275070a0de41c0837b031608e416e836b017608fc035819f03be0794140827e80630f0410f840300aa05ac1c283ab06f20c9402383ff0a0a152c018851f05aa151a018c2cf0312023c16c84b10512076c101803100fe14c41a2818706a2038c284403b815601d419d806f0782087c02380db080e00ec1628135033a07ac20080d984720ffa01dc321068609d41c2836b07760ee411d823d05ba00ec14c827f05a2073c0ef8281033d02260ce80d8808f097c12a8407080207ac0d881af07e6052c1fc4021823e029a00dc56f004216ac00d85eb0bde0424142808909b600440ee8046811300842f7801b0bd602240ec85e5025207ca044c0890ade004c28a4089804216ac2f782850ade042400d85eb008f170c02480890331006e2e180210b5615bc024810300360d140c28514803706942f380470ade00842d5810306a2006c0ff85e4808f00842d581570b7205540d285e7008e054409c40218bde170c0b085f10ade17bc2e18049030e179409e84db004204c40d085e68263010c0988201010608620d2c5f1034307d42f6413d823e0adc0ed813c82c30ac42f8402b816600ac068415d865a0bd2090c1610802078c1fe40c5818a198a082c10502ba04820c7c1c102f903960e580e482f3004407540bd817a063a066c1c102f101ce066807300b9063e15a841e8237063c08d8255088106560ca81a107de09641f5416d82da10b20d1c4ab0a5a047c27f4003866a000a0cac2610329067e13481b482bb0574164419584ca06520cdc05f0ba503d6010803880b703d402d419584b61142062c20d043a0312088c111041d049609281190985018610985670bae047c26a405d80ba01820c8c30b0345063e08d844681430284127412f825e063a015c2070055060e14f82ca82ff020c1bf40c785aa031a0b8c171057102a60bf860105de17f201dc32100760642027c03d009d011e02380a882c301541fe83f508060f0419281608247048c074405980920162097c22503a9034605980b101a1036615a84028197015406583fb051a10d2065c28f01b102a609781110152032a08ec5e1023a15a200cc1c7003105ce024827a829b01241b9414b8092067a0a4c1b905410506056829481ff009407d40a38146093a079c57d09c2047c309406980d20692063c00f018d01662e28565029e172a027c043041d01260248141027e03cc0a6804f011600f40264049827e03cc0a580f3029a05240a0813f01fe04b402481b70366027c0f64049829204fc079804901fe04ac096805905720c1c0a081730306066a09bc195026d03de01280f683db0b2401a4149827e01240a441d584420f6a0a6c30f06360ae20a5c32d028b012415c4141829a05020a1c0c9018b031405a41418282050c0a2414982ca01320a0c14b029205042dd814d827e08a20a1c143029a158a0e6c00f0499060e0c1829c831b0634026408b8116021c06841bb8126034205ec0bd082d05861548160818302040394091839a07b2042c0c5012100a60dd808501a10096014802501a100d60608034831b030410a412181820c72068c0c101a101a60c4806902420aba015c0c100560752060c18d018104f61a383330279039616080e4835b01340038038831b06340d68271045a07c40fb81f5092507c624c81f10939046e12f8259087900ae015811a8273011c09c419f833e094a030c061001907ce0118038838701bc11e41b585ba095c1828381032102e604780b882f30afc0da405782f2015a020c041038507b6151856683d7028406f80b4828b05142c041d38c660b1c2f541c382a204120d1c31305f5064619082768317090405d8248821f06240d1403b844e0e0a00cc03b0031034e11180db01a502f60c58054817302f405c406380c60c02085c16d07ed02f605e810b021d))) (q (ReplayFast.packedGroup 6 0xa408081530286002415d80b700fa08bc1288110801302ac11b812f0012046c003400b8a2615a408b85dc800b0004002800f0402002c025801302e20aec185803c8027067411b812f00ba018402b83fa801f06240078237025e018404440118062007c205400f816602c40ce8189016e05c415d8251063e0c2c108822f0cc2018c10780cf00a602a41e082b500560352002c0150cd202ac17f81eb01be198404b813f0032046c0208125000a1912004c25101420c4c06240078b2214ec08b862c800714ec2fc862d09da18d406386388003098c0018001000e00240d38119022500260008003000e0aec097806a800f0aec0978594800700040118193000e07fc0048003001e19240238619015a006a007c00f002600840088507015a167a010c4b3015a13da008c2ff00220084053829100750086083811f005a19140518194801302ac004801b0026003e2c0861709ca047c00740138026153428384b30076004401040138026167c0e684c6802701bc0098295049a191408f84f6803713f42d2864b008e047c08b400f8c2a016402f40078002166c321826309ea1514101834d0646014400381d68003098c0368001001e165c2d081ff03ea1632007c06d0002003c03b82930b3a006c160856900920ac4013857d05da019a013c00100da000c2c8400f8002006c0c9806d00aa07fc013800f017e080202ac00100da01540fa858480ab000c000801b03ea12fc28081cd0af1003e0078503049a15ea00dc06d0b32163c0ff81f50b0d0006036819300aa0004001c19300120a6c0eb400180da064c02a81ff01c2000c02d800100f201c427c86290c8e006c1018293058e01d41a2400380da064c02a81ff00f6000c31f864101f217ea03dc07900e2011c27c86470bfe01bc093407983fe020416082eb05960e9c0fa8005069e080c25684df00260932000c06d032601540ff805b00f6020403c805f029e056400083a7095a0d3c32c40798026093403c810101fa0a92040c1ff008e01bc0fa862b09d2181408f814080f701c402384f90102191a03ac1cb04fe0a140c385b080e30b04038805f01e60a42038c14f0ca60e9c1a7865901da12c202dc0030c7e150c32084f30c42183c08f80130526053c17681230562016a001c00303ea1892001c00303ea139a001c00303ea188a001c20306920e5c08f801105d603ac1a5837505960b3413e800303ea180a001c11f029e04540fa828b000614ca02ac0550a7218cc275862d0c5e0bac101811f069a0d2c1918375058617a4038807b015a01d2038c62d00e202440fa861c80ab0154043808b008e18ec278806f023e03ac14a8345015a0d0c306809503a606a40e1861f048a198204ac071012207d430f408b810e0154175808b095e008429e4091804e198405f80cc8117018403c40878c6a13b429d8081823e0a4203bc59103fe1622036c231025d01ae31e86370c6201e429f40598b0201e4308403b80be0bb40354017802e00ec00e80db010e012c006822f017e01b410280770ae615c40fa85768077016417f803b084a020401f80d9080d005e045851b002e1482045c2110121005e29180170952036c025851f03ea14643318205043a022a00bc51d008e005c28b81ff0135005e0ed8283002e025419880e504f2142c0fe844d013714640fa851e812b076c1c980e70a1d0246291851b03ee147a000c2c102b2091c1d083a706860d3c000823c803f097c204401d8536007c00e407b8c121834303857b00f3004c15e834d06460d141a180a70ca2097403c401d803a02fa032c0650019010628985690082177202dc5df0bba07d42e8404180de034201fc66b0cd2050c05c403382d20292014c65f00520a5c057817505d202ac0978237007d00a60148033008100a606f80290362064402d809b0169010602082ff033a01ec04a8235042e024405e407b8566037c04f81af01690106014819701dd00ce1968297057100a606b8029065a02ec17f865f035e0aca014c03301ae0bfc0d780b3016201ec020802501f6057c014404181ae0bfc15c82f9008202ee065817280f702a414b82f905720b6c020816307f2101403d83f480670a5c06b82ff035e197c15c82f905c602ec054803302c6100c1fc840101ba0fd2019c311026e00cc0b340bb8cbe0bfc0d780d7016602c415980bb012a085c119809081af197c06b82f502ba051206bc2ff033a197c1e3841f02f60d8c1c4841f0446035a01fc5670a22066c2ed403d809e08ba01ac03d007e00d2041c0db00990026058800880a30144025402381b6020c0258023045d036e01e803f0115036608080f501510346009826e817300dc05c4023840e008c05c405787fa101402b83c08057042c1e04009801200aa067c00901fd02fe00480d08117002404540bb801203da012c009004900d600480348173002406f81ba80b7016c09940a98172043204bc0090319017e29680970a5214ac27f805f095600440d1852f015203a41a2833103ea149c0ff866301e21492054c4ff015214ba04bc0970a5d02a609f81470452143202fc0090a5e02a429581f500be149a054c52f0a52025e0fb852a81030604025407f8bae171c07c85da80fb05dc11b400980fa121c240800908d212140848461002603ac1a68323068a0d0c16080a7038601e412e848280fb0c6c18781bd0572) (q (ReplayFast.packedGroup 3 0xa400282bb016e0714041821104a21984003801702e201f4117831f041e018c00480530192050c039819d035605f408d821b008a034c13983d907ae0e0416e81bf013200ca004c11b023a002a003c08f0005001600180db000a023c0808083005202ac01b803f025e08dc006809302a2001c03f80c1023605bc04e818e800b000c014800101ea00e4054801d0011000e0028003001e030c127400f808605fc1004003800200140968069001e19840088003057601f41178085041d000e09782370005003e01482970402012c0b2808d009e0482002c035009a012c002812b0002003c05880b3035600940f48064801f) (ReplayFast.packedGroup 0 0x2000c06d804a8003000c01780010156))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10517 : (runProg 5 (evenMask 217) (s10517,get4 s10517 0) p10517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h70 h72 h76 h88 h90 h96 h98 h100 h102 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u106 := (R (R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100) u102 102)
  have u114 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u102 102)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u98 Z2164 98) 106) 108)
  have u110 := (R u108 (R u106 (R u98 Z2173 98) 106) 108)
  have u122 := (R u108 (R u106 (R u98 Z2176 98) 106) 108)
  have u74 := (R u108 (R u106 (R u98 Z2177 98) 106) 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u98 Z2570 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2577 98) 113) 114)
  have good : Claims4 f s10517 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z2002,(R (R Z5230 u26 26) u90 90),(R (R Z7687 u118 118) u122 122)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u49 Z2595 49),(R (R Z6378 u88 88) u105 105),(R u79 (R u76 Z539 76) 79)⟩,⟨Z970,(R (R (R Z3229 u110 110) u118 118) u122 122),(R (R Z7045 u74 74) u82 82),Z970⟩,⟨(R (R Z1287 u81 81) u121 121),Z3758,(R (R Z7246 u82 82) u118 118),(R (R Z1287 u81 81) u121 121)⟩⟩,⟨⟨(R u65 Z117 65),(R u38 Z2044 38),(R (R Z5337 u26 26) u90 90),(R (R Z7804 u105 105) u110 110)⟩,⟨(R u79 Z648 79),(R Z2775 u50 50),(R (R Z6670 u105 105) u122 122),(R u79 Z648 79)⟩,⟨Z987,(R u63 Z3267 63),(R (R Z7115 u74 74) u116 116),Z987⟩,⟨(R u32 Z1503 32),Z3842,(R (R (R Z7289 u82 82) u110 110) u122 122),(R u32 Z1503 32)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z2212 u44 44),(R (R Z5580 u26 26) u90 90),(R (R (R Z7839 u105 105) u110 110) u122 122)⟩,⟨(R (R u15 Z741 15) u31 31),(R u49 Z2920 49),(R Z6757 u82 82),(R (R u15 Z741 15) u31 31)⟩,⟨Z1077,Z3452,(R (R Z7157 u74 74) u122 122),Z1077⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R (R Z4770 u26 26) u72 72) u90 90),(R (R Z7486 u116 116) u118 118),(R u32 (R Z1629 u31 31) 32)⟩⟩,⟨⟨(R u79 Z344 79),(R u38 Z2363 38),(R (R Z6114 u74 74) u88 88),(R u79 Z344 79)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u63 Z3140 63),(R Z6835 u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1176 u88 88),Z3617,(R (R Z7199 u82 82) u116 116),(R Z1176 u88 88)⟩,⟨(R (R Z1840 u34 34) u44 44),(R (R (R Z4825 u26 26) u72 72) u90 90),(R (R (R Z7561 u88 88) u110 110) u116 116),(R (R Z1840 u34 34) u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2016,(R Z5303 u112 112),(R Z7714 u110 110)⟩,⟨(R u108 (R u76 Z601 76) 108),Z2655,(R Z6426 u105 105),(R u108 (R u76 Z601 76) 108)⟩,⟨Z974,(R u127 Z3249 127),(R (R Z7064 u74 74) u110 110),Z974⟩,⟨Z1394,Z3762,(R (R Z7268 u82 82) u110 110),Z1394⟩⟩,⟨⟨(R u65 Z128 65),Z2049,(R (R Z5428 u26 26) u90 90),(R (R Z7814 u110 110) u122 122)⟩,⟨(R u79 Z660 79),(R u63 Z2826 63),(R Z6736 u74 74),(R u79 Z660 79)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R u63 (R u32 Z3273 32) 63),(R Z7121 u74 74),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u32 Z1516 32),Z3854,(R (R Z7317 u88 88) u116 116),(R u32 Z1516 32)⟩⟩,⟨⟨(R (R u70 (R Z294 u66 66) 70) u72 72),Z2318,(R (R (R Z5584 u26 26) u90 90) u124 124),(R (R (R Z7851 u110 110) u118 118) u122 122)⟩,⟨(R u79 Z748 79),(R (R (R Z2989 u26 26) u42 42) u50 50),(R Z6765 u88 88),(R u79 Z748 79)⟩,⟨Z1087,Z3491,(R (R (R Z7168 u74 74) u110 110) u118 118),Z1087⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4791 u72 72),(R (R Z7509 u88 88) u116 116),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨Z378,(R u63 (R u15 Z2417 15) 63),(R (R Z6178 u82 82) u88 88),Z378⟩,⟨(R Z887 u50 50),Z3177,(R Z6862 u122 122),(R Z887 u50 50)⟩,⟨(R u32 Z1184 32),Z3642,(R (R (R Z7211 u82 82) u88 88) u110 110),(R u32 Z1184 32)⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R (R Z5113 u26 26) u90 90) u124 124),(R Z7612 u105 105),(R (R Z1919 u97 97) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2030,(R Z5323 u112 112),(R (R Z7721 u105 105) u118 118)⟩,⟨(R u76 (R Z612 u74 74) 76),(R Z2670 u50 50),(R Z6594 u118 118),(R u76 (R Z612 u74 74) 76)⟩,⟨Z979,(R u127 Z3253 127),(R (R Z7088 u74 74) u88 88),Z979⟩,⟨(R Z1471 u31 31),Z3774,(R (R Z7274 u82 82) u110 110),(R Z1471 u31 31)⟩⟩,⟨⟨Z148,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R Z5469 u100 100) u112 112),(R (R Z7821 u105 105) u118 118)⟩,⟨(R u70 Z705 70),Z2872,(R (R Z6744 u74 74) u110 110),(R u70 Z705 70)⟩,⟨Z1025,Z3318,(R (R Z7141 u74 74) u110 110),Z1025⟩,⟨Z1546,Z3874,(R (R Z7394 u110 110) u122 122),Z1546⟩⟩,⟨⟨(R (R (R u70 (R Z299 u66 66) 70) u72 72) u102 102),(R (R Z2344 u105 105) u110 110),(R Z5865 u112 112),(R (R (R u70 (R Z299 u66 66) 70) u72 72) u102 102)⟩,⟨(R u79 Z757 79),(R u63 Z3035 63),(R Z6791 u118 118),(R u79 Z757 79)⟩,⟨(R u70 Z1110 70),Z3498,(R (R Z7174 u82 82) u88 88),(R u70 Z1110 70)⟩,⟨Z1785,(R (R (R Z4799 u26 26) u72 72) u90 90),(R (R Z7540 u88 88) u105 105),Z1785⟩⟩,⟨⟨(R u65 Z449 65),(R u127 (R u79 Z2447 79) 127),(R (R Z6230 u82 82) u122 122),(R u65 Z449 65)⟩,⟨Z941,Z3197,(R Z6868 u122 122),Z941⟩,⟨(R u32 Z1193 32),Z3684,(R Z7230 u82 82),(R u32 Z1193 32)⟩,⟨(R u38 Z1926 38),Z5193,(R (R Z7632 u118 118) u122 122),(R u38 Z1926 38)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2039,(R (R (R Z5330 u26 26) u90 90) u100 100),(R (R Z7732 u118 118) u122 122)⟩,⟨(R u15 Z634 15),(R u38 Z2761 38),(R Z6624 u118 118),(R u15 Z634 15)⟩,⟨Z983,(R u127 Z3260 127),(R Z7110 u74 74),Z983⟩,⟨Z1497,Z3814,(R (R (R Z7279 u82 82) u105 105) u110 110),Z1497⟩⟩,⟨⟨(R (R (R Z190 u66 66) u72 72) u100 100),Z2095,(R (R (R Z5564 u26 26) u90 90) u124 124),(R (R Z7829 u110 110) u122 122)⟩,⟨(R u15 Z728 15),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z6750 u82 82) u88 88),(R u15 Z728 15)⟩,⟨(R (R Z1072 u81 81) u117 117),Z3397,(R (R Z7152 u74 74) u105 105),(R (R Z1072 u81 81) u117 117)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z4197 u26 26) u90 90),(R Z7422 u122 122),(R u127 (R u79 Z1595 79) 127)⟩⟩,⟨⟨(R u15 Z320 15),(R u38 Z2356 38),Z5994,(R u15 Z320 15)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z3096 u44 44),(R (R Z6804 u88 88) u118 118),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1153 u31 31),Z3591,(R (R Z7186 u82 82) u118 118),(R Z1153 u31 31)⟩,⟨Z1824,(R (R (R Z4821 u26 26) u72 72) u90 90),(R (R Z7550 u88 88) u118 118),Z1824⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z2478,(R Z6334 u110 110),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R Z965 u81 81) u115 115),(R (R (R Z3224 u110 110) u118 118) u122 122),(R (R Z6880 u110 110) u122 122),(R (R Z965 u81 81) u115 115)⟩,⟨(R u32 Z1202 32),Z3719,(R Z7240 u82 82),(R u32 Z1202 32)⟩,⟨(R u38 (R Z1945 u34 34) 38),(R (R Z5223 u26 26) u90 90),(R Z7669 u110 110),(R u38 (R Z1945 u34 34) 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2004,(R (R (R Z5231 u26 26) u90 90) u112 112),(R Z7706 u105 105)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u49 Z2597 49),(R (R Z6386 u88 88) u110 110),(R u79 (R u76 Z543 76) 79)⟩,⟨Z971,(R u63 Z3238 63),(R (R Z7046 u74 74) u82 82),Z971⟩,⟨Z1369,Z3759,(R (R Z7263 u82 82) u118 118),Z1369⟩⟩,⟨⟨(R u65 Z118 65),(R u38 Z2045 38),(R (R (R Z5338 u26 26) u90 90) u124 124),(R (R Z7805 u105 105) u116 116)⟩,⟨(R u79 Z657 79),Z2806,(R (R Z6696 u110 110) u118 118),(R u79 Z657 79)⟩,⟨Z988,(R u63 (R u32 Z3268 32) 63),(R (R Z7116 u74 74) u118 118),Z988⟩,⟨(R u32 Z1504 32),Z3847,(R (R (R Z7290 u82 82) u116 116) u118 118),(R u32 Z1504 32)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z2214 u44 44),(R (R (R Z5581 u26 26) u90 90) u112 112),(R (R (R Z7840 u105 105) u116 116) u118 118)⟩,⟨(R u79 Z742 79),(R u49 Z2921 49),(R (R Z6760 u82 82) u110 110),(R u79 Z742 79)⟩,⟨Z1078,Z3460,(R (R (R Z7159 u74 74) u105 105) u110 110),Z1078⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z4781 u72 72),(R (R Z7500 u88 88) u122 122),(R u32 (R Z1630 u31 31) 32)⟩⟩,⟨⟨(R u79 Z346 79),Z2364,(R (R Z6158 u74 74) u116 116),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u127 Z3153 127),(R Z6836 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1177 u88 88),Z3618,(R (R Z7200 u82 82) u118 118),(R Z1177 u88 88)⟩,⟨(R u38 Z1873 38),(R (R Z4865 u72 72) u100 100),(R (R (R Z7564 u88 88) u116 116) u118 118),(R u38 Z1873 38)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2025,Z5306,(R Z7716 u118 118)⟩,⟨(R u108 (R u76 Z609 76) 108),Z2664,(R Z6446 u122 122),(R u108 (R u76 Z609 76) 108)⟩,⟨Z975,(R u127 Z3250 127),(R Z7070 u74 74),Z975⟩,⟨(R u32 Z1401 32),Z3763,(R (R Z7269 u82 82) u116 116),(R u32 Z1401 32)⟩⟩,⟨⟨(R u65 Z129 65),Z2050,(R (R (R Z5429 u26 26) u90 90) u124 124),(R (R Z7816 u116 116) u122 122)⟩,⟨Z671,(R u127 Z2840 127),(R Z6737 u74 74),Z671⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R u63 (R u32 Z3274 32) 63),(R (R Z7124 u74 74) u110 110),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z1534,Z3860,(R Z7331 u122 122),Z1534⟩⟩,⟨⟨(R (R (R u70 (R Z295 u66 66) 70) u72 72) u102 102),Z2319,(R (R (R Z5586 u26 26) u90 90) u124 124),(R (R (R Z7852 u116 116) u118 118) u122 122)⟩,⟨(R u79 Z749 79),(R (R (R Z2990 u26 26) u42 42) u50 50),Z6768,(R u79 Z749 79)⟩,⟨Z1089,Z3493,(R (R (R Z7169 u74 74) u110 110) u122 122),Z1089⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4795 u72 72) u112 112),(R (R Z7510 u88 88) u118 118),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R Z379 u6 6),(R u63 (R u15 Z2420 15) 63),(R (R Z6218 u82 82) u110 110),(R Z379 u6 6)⟩,⟨(R (R Z888 u26 26) u50 50),Z3194,(R Z6863 u105 105),(R (R Z888 u26 26) u50 50)⟩,⟨(R u32 Z1187 32),Z3654,(R (R (R Z7212 u82 82) u88 88) u116 116),(R u32 Z1187 32)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),(R Z5183 u112 112),(R Z7617 u122 122),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u38 Z2031 38),Z5324,(R (R Z7727 u110 110) u116 116)⟩,⟨Z618,(R u49 Z2706 49),Z6604,Z618⟩,⟨Z980,(R u127 Z3254 127),(R (R (R Z7091 u74 74) u88 88) u110 110),Z980⟩,⟨Z1479,Z3793,(R (R Z7275 u82 82) u116 116),Z1479⟩⟩,⟨⟨Z154,(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z5530 u26 26) u90 90) u124 124),(R (R Z7822 u105 105) u122 122)⟩,⟨(R u70 Z711 70),Z2878,(R (R Z6746 u74 74) u118 118),(R u70 Z711 70)⟩,⟨Z1051,Z3320,(R (R Z7146 u74 74) u105 105),Z1051⟩,⟨(R (R Z1548 u90 90) u96 96),Z3875,(R (R Z7395 u116 116) u118 118),(R (R Z1548 u90 90) u96 96)⟩⟩,⟨⟨Z300,(R Z2345 u110 110),(R Z5962 u82 82),Z300⟩,⟨(R u15 Z760 15),(R u63 Z3037 63),(R Z6794 u88 88),(R u15 Z760 15)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z3536,(R Z7176 u82 82),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z1788,(R (R Z4803 u72 72) u100 100),(R (R Z7546 u88 88) u105 105),Z1788⟩⟩,⟨⟨(R (R Z455 u74 74) u105 105),(R Z2475 u44 44),(R Z6238 u88 88),(R (R Z455 u74 74) u105 105)⟩,⟨Z948,Z3198,(R (R Z6870 u105 105) u110 110),Z948⟩,⟨(R u32 Z1196 32),Z3686,(R (R Z7234 u82 82) u110 110),(R u32 Z1196 32)⟩,⟨(R u38 Z1927 38),(R (R Z5194 u26 26) u90 90),(R Z7639 u110 110),(R u38 Z1927 38)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u38 Z2041 38),(R (R Z5332 u26 26) u90 90),(R (R Z7791 u110 110) u116 116)⟩,⟨(R u79 Z645 79),(R u38 Z2767 38),(R Z6640 u110 110),(R u79 Z645 79)⟩,⟨Z984,(R u127 Z3261 127),(R Z7111 u74 74),Z984⟩,⟨Z1499,Z3823,(R (R (R Z7281 u82 82) u105 105) u118 118),Z1499⟩⟩,⟨⟨(R u1 Z207 1),(R Z2107 u42 42),(R (R (R (R Z5573 u26 26) u90 90) u107 107) u112 112),(R (R Z7831 u116 116) u122 122)⟩,⟨(R u15 Z731 15),(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6752 u82 82),(R u15 Z731 15)⟩,⟨(R (R Z1074 u81 81) u117 117),Z3412,(R (R Z7154 u74 74) u110 110),(R (R Z1074 u81 81) u117 117)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z4199 u26 26) u90 90),(R Z7442 u118 118),(R u127 (R u79 Z1598 79) 127)⟩⟩,⟨⟨(R u79 Z340 79),(R u38 Z2357 38),(R Z6018 u116 116),(R u79 Z340 79)⟩,⟨(R u15 Z767 15),Z3124,(R Z6817 u122 122),(R u15 Z767 15)⟩,⟨Z1168,Z3613,(R Z7191 u82 82),Z1168⟩,⟨Z1828,(R (R (R (R Z4822 u26 26) u72 72) u90 90) u112 112),(R (R Z7551 u88 88) u122 122),Z1828⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),(R Z2479 u44 44),(R Z6338 u116 116),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨(R (R Z966 u81 81) u115 115),(R (R Z3226 u110 110) u122 122),(R (R Z6881 u116 116) u118 118),(R (R Z966 u81 81) u115 115)⟩,⟨Z1235,Z3733,(R Z7241 u82 82),Z1235⟩,⟨(R u38 (R (R Z1946 u6 6) u34 34) 38),(R (R (R Z5225 u26 26) u90 90) u100 100),(R (R Z7674 u105 105) u110 110),(R u38 (R (R Z1946 u6 6) u34 34) 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2007,(R (R Z5232 u26 26) u90 90),(R Z7711 u122 122)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u49 Z2598 49),(R (R Z6390 u88 88) u116 116),(R u79 (R u76 Z544 76) 79)⟩,⟨Z972,(R u63 (R Z3247 u31 31) 63),(R (R (R Z7049 u74 74) u82 82) u110 110),Z972⟩,⟨Z1390,Z3760,(R Z7265 u82 82),Z1390⟩⟩,⟨⟨(R u65 Z126 65),(R u38 Z2046 38),(R (R Z5339 u26 26) u90 90),(R (R Z7807 u105 105) u122 122)⟩,⟨(R u79 Z658 79),(R u63 Z2814 63),(R (R Z6702 u116 116) u118 118),(R u79 Z658 79)⟩,⟨Z989,(R u63 Z3270 63),(R Z7119 u74 74),Z989⟩,⟨(R u32 Z1514 32),Z3848,(R (R (R Z7292 u82 82) u118 118) u122 122),(R u32 Z1514 32)⟩⟩,⟨⟨(R u65 Z232 65),Z2295,(R (R (R (R Z5582 u26 26) u90 90) u112 112) u124 124),(R (R (R Z7849 u110 110) u116 116) u118 118)⟩,⟨(R u79 Z744 79),(R u49 Z2929 49),(R (R Z6761 u82 82) u116 116),(R u79 Z744 79)⟩,⟨Z1080,Z3488,(R (R (R Z7161 u74 74) u105 105) u118 118),Z1080⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z4784 u72 72),(R Z7501 u88 88),(R u32 (R Z1631 u31 31) 32)⟩⟩,⟨⟨(R Z375 u6 6),(R u38 Z2368 38),(R (R Z6166 u74 74) u122 122),(R Z375 u6 6)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u127 Z3154 127),(R Z6837 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1179 u88 88),Z3619,(R (R Z7203 u82 82) u88 88),(R Z1179 u88 88)⟩,⟨(R u38 Z1879 38),(R (R Z4879 u72 72) u112 112),(R Z7604 u122 122),(R u38 Z1879 38)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2028,(R Z5309 u112 112),(R Z7717 u122 122)⟩,⟨(R u108 (R u76 Z610 76) 108),Z2665,Z6570,(R u108 (R u76 Z610 76) 108)⟩,⟨Z976,(R u127 Z3251 127),(R Z7071 u74 74),Z976⟩,⟨(R u76 Z1428 76),Z3764,(R (R Z7271 u82 82) u122 122),(R u76 Z1428 76)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z5430 u26 26) u90 90),(R (R Z7819 u105 105) u110 110)⟩,⟨Z690,(R u127 Z2841 127),(R Z6740 u74 74),Z690⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R u127 Z3292 127),(R (R Z7125 u74 74) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z1535,Z3861,(R Z7340 u116 116),Z1535⟩⟩,⟨⟨(R (R (R u70 (R Z296 u66 66) 70) u72 72) u102 102),(R (R Z2342 u105 105) u110 110),(R (R Z5764 u100 100) u112 112),(R (R (R u70 (R Z296 u66 66) 70) u72 72) u102 102)⟩,⟨(R u79 Z751 79),(R (R (R Z2991 u26 26) u42 42) u50 50),(R Z6776 u116 116),(R u79 Z751 79)⟩,⟨Z1091,Z3495,(R (R (R Z7170 u74 74) u116 116) u118 118),Z1091⟩,⟨Z1770,(R Z4796 u72 72),(R Z7515 u88 88),Z1770⟩⟩,⟨⟨Z406,(R u63 (R u15 Z2421 15) 63),(R (R Z6222 u82 82) u116 116),Z406⟩,⟨(R (R Z889 u26 26) u50 50),Z3195,(R Z6865 u110 110),(R (R Z889 u26 26) u50 50)⟩,⟨(R u32 Z1190 32),Z3672,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u32 Z1190 32)⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),Z5186,(R (R Z7629 u110 110) u122 122),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩⟩⟩,⟨⟨⟨Z88,(R u38 Z2032 38),(R Z5325 u124 124),(R (R Z7728 u110 110) u118 118)⟩,⟨(R u15 Z621 15),(R u49 Z2707 49),(R Z6616 u110 110),(R u15 Z621 15)⟩,⟨Z981,(R u127 Z3256 127),(R (R Z7106 u74 74) u122 122),Z981⟩,⟨Z1482,Z3794,(R (R Z7276 u82 82) u118 118),Z1482⟩⟩,⟨⟨(R Z165 u12 12),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z5548 u26 26) u90 90) u100 100),(R (R Z7827 u110 110) u116 116)⟩,⟨(R (R Z720 u74 74) u110 110),Z2883,(R Z6748 u82 82),(R (R Z720 u74 74) u110 110)⟩,⟨Z1052,Z3357,(R (R Z7149 u74 74) u116 116),Z1052⟩,⟨(R (R Z1549 u90 90) u96 96),Z3880,(R Z7404 u88 88),(R (R Z1549 u90 90) u96 96)⟩⟩,⟨⟨(R u15 Z308 15),(R u38 Z2350 38),Z5970,(R u15 Z308 15)⟩,⟨(R u32 (R u15 Z761 15) 32),Z3086,(R Z6799 u88 88),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1129,Z3538,(R Z7177 u82 82),Z1129⟩,⟨(R (R (R Z1814 u97 97) u100 100) u115 115),(R Z4810 u72 72),(R (R Z7548 u88 88) u110 110),(R (R (R Z1814 u97 97) u100 100) u115 115)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),(R Z2476 u44 44),(R Z6282 u116 116),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨Z949,Z3200,(R (R Z6872 u105 105) u118 118),Z949⟩,⟨(R u32 Z1197 32),Z3697,(R (R Z7235 u82 82) u116 116),(R u32 Z1197 32)⟩,⟨(R u38 Z1932 38),(R (R Z5208 u26 26) u90 90),(R Z7641 u118 118),(R u38 Z1932 38)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u38 Z2042 38),(R (R (R Z5334 u26 26) u90 90) u107 107),(R Z7797 u105 105)⟩,⟨(R u79 Z646 79),(R u38 Z2769 38),(R Z6648 u118 118),(R u79 Z646 79)⟩,⟨Z985,(R u127 Z3263 127),(R (R Z7112 u74 74) u105 105),Z985⟩,⟨Z1500,Z3829,(R (R (R Z7287 u82 82) u110 110) u116 116),Z1500⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z2108 u42 42),(R (R (R Z5577 u26 26) u90 90) u112 112),(R (R Z7832 u118 118) u122 122)⟩,⟨(R u15 Z732 15),(R (R Z2909 u88 88) u118 118),(R Z6753 u82 82),(R u15 Z732 15)⟩,⟨(R (R Z1075 u81 81) u117 117),Z3417,(R (R Z7155 u74 74) u116 116),(R (R Z1075 u81 81) u117 117)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4768 u72 72),(R Z7459 u118 118),(R u127 (R u79 Z1599 79) 127)⟩⟩,⟨⟨(R u79 Z341 79),Z2358,(R Z6022 u118 118),(R u79 Z341 79)⟩,⟨(R u32 (R u15 Z768 15) 32),(R u63 Z3127 63),(R Z6826 u116 116),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1171,Z3614,(R Z7193 u82 82),Z1171⟩,⟨Z1837,(R (R (R Z4823 u26 26) u72 72) u90 90),(R (R (R Z7553 u88 88) u105 105) u110 110),Z1837⟩⟩,⟨⟨Z512,(R u49 Z2518 49),(R Z6342 u118 118),Z512⟩,⟨(R (R Z967 u81 81) u115 115),(R (R Z3227 u110 110) u118 118),(R (R Z6883 u118 118) u122 122),(R (R Z967 u81 81) u115 115)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),Z3735,(R (R Z7244 u82 82) u110 110),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,⟨Z1977,(R (R Z5227 u26 26) u90 90),(R (R Z7683 u110 110) u118 118),Z1977⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2010,(R (R Z5234 u26 26) u90 90),(R Z7712 u105 105)⟩,⟨(R u108 (R u76 Z600 76) 108),(R u49 Z2610 49),(R (R Z6398 u88 88) u122 122),(R u108 (R u76 Z600 76) 108)⟩,⟨Z973,(R u127 Z3248 127),(R (R (R Z7051 u74 74) u82 82) u118 118),Z973⟩,⟨Z1392,Z3761,(R (R Z7266 u82 82) u105 105),Z1392⟩⟩,⟨⟨(R u65 Z127 65),Z2047,(R (R (R Z5427 u26 26) u90 90) u112 112),(R (R Z7812 u110 110) u116 116)⟩,⟨(R u79 Z659 79),(R u63 Z2815 63),(R (R Z6710 u118 118) u122 122),(R u79 Z659 79)⟩,⟨Z990,(R u63 Z3272 63),(R Z7120 u74 74),Z990⟩,⟨(R u32 Z1515 32),Z3849,(R Z7308 u88 88),(R u32 Z1515 32)⟩⟩,⟨⟨(R u65 Z239 65),Z2300,(R (R (R Z5583 u26 26) u90 90) u112 112),(R (R (R Z7850 u110 110) u116 116) u122 122)⟩,⟨(R u79 Z747 79),(R u49 Z2932 49),(R (R Z6762 u82 82) u118 118),(R u79 Z747 79)⟩,⟨Z1083,Z3489,(R (R (R Z7167 u74 74) u110 110) u116 116),Z1083⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z4785 u26 26) u72 72) u90 90),(R Z7505 u88 88),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R Z377 u6 6),(R u63 (R u15 Z2411 15) 63),(R Z6174 u82 82),(R Z377 u6 6)⟩,⟨(R (R Z886 u26 26) u50 50),(R u127 Z3166 127),(R Z6857 u105 105),(R (R Z886 u26 26) u50 50)⟩,⟨(R Z1180 u88 88),Z3620,(R (R Z7208 u82 82) u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z1880 38),(R Z4880 u72 72),(R Z7611 u122 122),(R u38 Z1880 38)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2029,(R (R Z5313 u26 26) u90 90),(R (R Z7719 u105 105) u110 110)⟩,⟨(R u108 (R u76 Z611 76) 108),Z2667,(R Z6586 u110 110),(R u108 (R u76 Z611 76) 108)⟩,⟨Z977,(R u127 Z3252 127),(R (R Z7083 u74 74) u88 88),Z977⟩,⟨(R Z1470 u31 31),Z3765,(R (R Z7272 u82 82) u105 105),(R Z1470 u31 31)⟩⟩,⟨⟨Z141,(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R Z5465 u100 100),(R (R Z7820 u105 105) u116 116)⟩,⟨(R Z695 u6 6),(R u127 Z2852 127),(R Z6741 u74 74),(R Z695 u6 6)⟩,⟨Z1023,Z3317,(R (R Z7126 u74 74) u118 118),Z1023⟩,⟨Z1536,Z3866,(R Z7350 u116 116),Z1536⟩⟩,⟨⟨(R (R u70 (R Z298 u66 66) 70) u102 102),(R (R Z2343 u105 105) u110 110),(R (R Z5783 u100 100) u112 112),(R (R u70 (R Z298 u66 66) 70) u102 102)⟩,⟨(R u79 Z754 79),(R u63 Z3024 63),(R Z6777 u118 118),(R u79 Z754 79)⟩,⟨Z1094,Z3496,(R (R (R Z7172 u74 74) u118 118) u122 122),Z1094⟩,⟨Z1773,(R (R Z4797 u72 72) u124 124),(R Z7539 u88 88),Z1773⟩⟩,⟨⟨(R u1 Z415 1),(R u127 (R u79 Z2443 79) 127),(R (R Z6226 u82 82) u118 118),(R u1 Z415 1)⟩,⟨Z940,Z3196,(R Z6866 u116 116),Z940⟩,⟨(R u32 Z1191 32),Z3680,(R (R Z7226 u82 82) u122 122),(R u32 Z1191 32)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z5189 u112 112),(R (R Z7631 u116 116) u122 122),(R (R Z1923 u97 97) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u38 Z2033 38),(R (R Z5327 u26 26) u90 90),(R (R Z7730 u116 116) u118 118)⟩,⟨(R u15 Z622 15),(R u49 Z2719 49),(R Z6622 u118 118),(R u15 Z622 15)⟩,⟨Z982,(R u127 Z3257 127),(R Z7109 u74 74),Z982⟩,⟨Z1496,Z3813,(R (R Z7277 u82 82) u122 122),Z1496⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z5549 u26 26) u90 90) u100 100) u124 124),(R (R Z7828 u110 110) u118 118)⟩,⟨(R u15 Z726 15),Z2884,(R Z6749 u82 82),(R u15 Z726 15)⟩,⟨(R (R Z1071 u81 81) u117 117),Z3395,(R (R Z7151 u74 74) u122 122),(R (R Z1071 u81 81) u117 117)⟩,⟨(R (R Z1552 u90 90) u96 96),Z3881,(R (R Z7408 u88 88) u116 116),(R (R Z1552 u90 90) u96 96)⟩⟩,⟨⟨(R u15 Z309 15),Z2351,Z5978,(R u15 Z309 15)⟩,⟨(R u15 Z762 15),(R Z3094 u44 44),(R (R Z6803 u88 88) u116 116),(R u15 Z762 15)⟩,⟨Z1130,Z3589,(R (R Z7185 u82 82) u116 116),Z1130⟩,⟨(R (R (R (R Z1815 u97 97) u100 100) u107 107) u115 115),(R (R (R Z4814 u26 26) u72 72) u90 90),(R (R Z7549 u88 88) u116 116),(R (R (R (R Z1815 u97 97) u100 100) u107 107) u115 115)⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R Z2477 u44 44),(R Z6286 u118 118),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨(R Z964 u81 81),Z3201,(R (R Z6879 u110 110) u118 118),(R Z964 u81 81)⟩,⟨(R u32 Z1199 32),Z3706,(R (R Z7236 u82 82) u118 118),(R u32 Z1199 32)⟩,⟨(R u38 Z1938 38),(R Z5218 u112 112),(R Z7642 u122 122),(R u38 Z1938 38)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u38 Z2043 38),(R (R (R Z5336 u26 26) u90 90) u112 112),(R Z7802 u122 122)⟩,⟨(R u79 Z647 79),(R u38 Z2773 38),(R (R Z6662 u105 105) u116 116),(R u79 Z647 79)⟩,⟨Z986,Z3264,(R (R Z7114 u74 74) u110 110),Z986⟩,⟨(R u32 Z1502 32),Z3830,(R (R (R Z7288 u82 82) u110 110) u118 118),(R u32 Z1502 32)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z2204,(R (R (R Z5579 u26 26) u90 90) u124 124),(R (R (R Z7837 u105 105) u110 110) u116 116)⟩,⟨(R u15 Z735 15),(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6756 u82 82),(R u15 Z735 15)⟩,⟨Z1076,Z3418,(R (R Z7156 u74 74) u118 118),Z1076⟩,⟨(R u32 Z1623 32),(R Z4769 u72 72),(R Z7472 u118 118),(R u32 Z1623 32)⟩⟩,⟨⟨(R u79 Z343 79),(R u38 Z2362 38),(R Z6026 u122 122),(R u79 Z343 79)⟩,⟨(R u79 (R u76 Z785 76) 79),(R u63 Z3128 63),Z6831,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1174,Z3615,(R Z7195 u82 82),Z1174⟩,⟨(R (R Z1839 u34 34) u44 44),(R (R (R (R Z4824 u26 26) u72 72) u90 90) u124 124),(R (R (R Z7555 u88 88) u105 105) u118 118),(R (R Z1839 u34 34) u44 44)⟩⟩,⟨⟨(R u15 Z531 15),(R (R u49 Z2524 49) u50 50),(R Z6346 u122 122),(R u15 Z531 15)⟩,⟨(R (R Z969 u81 81) u115 115),(R (R (R Z3228 u110 110) u118 118) u122 122),(R (R Z7042 u74 74) u82 82),(R (R Z969 u81 81) u115 115)⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),Z3756,(R (R Z7245 u82 82) u116 116),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,⟨Z2001,(R (R (R Z5229 u26 26) u90 90) u107 107),(R (R Z7684 u110 110) u122 122),Z2001⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10517 ok10517)
