import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s23649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95668450910254) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 7600959364060951412764) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396716473472877395984) (lf 1044926379995160614) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16577781975) (lf 115461069619256) (lf 16577781975) (lf 16577781975))) (node (node (lf 2885787659) (lf 1135002774548742190) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 1080977167783411752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 93467615510536) (lf 68725987057755) (lf 68725987057755)) (lf 1139548161054572732)) (node (node (lf 14161240211) (lf 113262784675918) (lf 14161240211) (lf 14161240211)) (node (lf 16980091067) (lf 8855355991966666555450) (lf 16980091067) (lf 16980091067)) (node (lf 16443547813) (lf 990883183660941332) (lf 16443547813) (lf 16443547813)) (lf 3277079)) (node (node (lf 270351) (lf 7527172381168909221904) (lf 270351) (lf 270351)) (node (lf 99740291179273090748661770) (lf 1135017065582428232) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960495) (lf 9003056033251550101540) (lf 7449960495) (lf 7449960495)) (lf 3424599))) (node (node (node (lf 1597575) (lf 89619862126608) (lf 1597575) (lf 1597575)) (node (lf 10994736881380318601250) (lf 8855364982673246896156) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16376365266) (lf 13557555274) (lf 16376365266) (lf 16376365266)) (node (lf 136905775554793) (lf 8117477222917199183932) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9887580933094851559428) (lf 927843788759089210) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339772796967) (lf 7600896323561772761134) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832738461) (lf 8560280116893024223240) (lf 14832738461) (lf 14832738461)) (lf 2105535)) (node (node (lf 1761431) (lf 138551552344160) (lf 1761431) (lf 1761431)) (node (lf 96718788228421268288241696) (lf 1117002666804314176) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 120952453791764) (lf 16577781959) (lf 16577781959)) (lf 3424553)) (node (node (lf 1826967) (lf 927820694518611984) (lf 1826967) (lf 1826967)) (node (lf 6241755211) (lf 1117004865827766348) (lf 6241755211) (lf 6241755211)) (node (lf 16175194345) (lf 6936804525309719674918) (lf 16175194345) (lf 16175194345)) (lf 3490145))) (node (node (node (lf 11074117765) (lf 918820090991370268) (lf 11074117765) (lf 11074117765)) (node (lf 103365502861452) (lf 100062001020968) (lf 103365502861452) (lf 103365502861452)) (node (lf 999917328870719638) (lf 1826924) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 14093746258) (lf 8255135803) (lf 8255135803))) (node (node (lf 13758603405) (lf 117660831105088) (lf 13758603405) (lf 13758603405)) (node (lf 66524279136297) (lf 927841584031465526) (lf 66524279136297) (lf 66524279136297)) (node (lf 106390194929471084095537184) (lf 6567788564747913576460) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 8658034753)) (node (node (lf 6107144219) (lf 918813493921382416) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821732469624815622) (lf 1080983764853276736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 93469494558756) (lf 132506789404873) (lf 132506789404873)) (lf 3309875)) (node (node (lf 417827) (lf 819740897712603164) (lf 417827) (lf 417827)) (node (lf 7449731147) (lf 981902372954128470) (lf 7449731147) (lf 7449731147)) (node (lf 16309182643) (lf 1044926380263669798) (lf 16309182643) (lf 16309182643)) (lf 3441009))) (node (node (node (lf 13355901063) (lf 119857706909736) (lf 13355901063) (lf 13355901063)) (node (lf 16107552912) (lf 138546787123240) (lf 16107552912) (lf 16107552912)) (node (lf 104576584825608357357895706) (lf 6567779555349635563528) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68727329366077)) (node (node (lf 1140957193) (lf 981894675969933379) (lf 1140957193) (lf 1140957193)) (node (lf 102816351084699) (lf 1080963973644025910) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 111060070252556) (lf 1892515) (lf 1892515)) (lf 3350935)) (node (node (lf 51131384569877) (lf 9297978747454954586128) (lf 51131384569877) (lf 51131384569877)) (node (lf 5973286983) (lf 8043708267617806041160) (lf 5973286983) (lf 5973286983)) (node (lf 16040943819) (lf 8560136017098110894116) (lf 16040943819) (lf 16040943819)) (lf 3211591)) (node (node (lf 25841275035655) (lf 7379535384781250838556) (lf 25841275035655) (lf 25841275035655)) (node (lf 5302198289) (lf 1564767) (lf 5302198289) (lf 5302198289)) (node (lf 16980549861) (lf 103366038880306) (lf 16980549861) (lf 16980549861)) (lf 3391869)))) (node (node (node (node (lf 155655) (lf 10939531331) (lf 155655) (lf 155655)) (node (lf 31338833158153) (lf 8855337961075482624028) (lf 31338833158153) (lf 31338833158153)) (node (lf 12470512451469747699730) (lf 12819251250) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2039929) (lf 12348915768) (lf 2039929) (lf 2039929))) (node (node (lf 10403029131) (lf 900819991971561526) (lf 10403029131) (lf 10403029131)) (node (lf 12685041829) (lf 1117010363385823272) (lf 12685041829) (lf 12685041829)) (node (lf 68725718605853) (lf 101164197019656) (lf 68725718605853) (lf 68725718605853)) (lf 1056879)) (node (node (lf 1243008891726479364) (lf 117658683703382) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1564735) (lf 8855364999165921312826) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 11945787412) (lf 7047274535) (lf 7047274535)) (lf 3522845)) (node (node (lf 86441664369572614215221262) (lf 8855337954478412857360) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113813212455051) (lf 7896134317226884448332) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194343) (lf 6936741474914936373286) (lf 16175194343) (lf 16175194343)) (lf 3293529))) (node (node (node (lf 1335443) (lf 1116999919636250640) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 981870487116922908) (lf 11745452171) (lf 11745452171)) (node (lf 1761367) (lf 14093639762) (lf 1761367) (lf 1761367)) (node (lf 141303956185273) (lf 8560280145480326545468) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9887797112474236461060) (lf 1080966176089964602) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 93696104730989123407855654) (lf 8043681231726390607918) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826911) (lf 765688905285664780) (lf 1826911) (lf 1826911)) (lf 2023647)) (node (node (lf 14429642887) (lf 702640709391581200) (lf 14429642887) (lf 14429642887)) (node (lf 614467) (lf 1080976068271767616) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 6567788577942053109796) (lf 1908841) (lf 1908841)) (lf 3244331)) (node (node (lf 2214830097) (lf 8043744265628499492880) (lf 2214830097) (lf 2214830097)) (node (lf 7315628109) (lf 8043744299713359953998) (lf 7315628109) (lf 7315628109)) (node (lf 7852679219) (lf 103365233573926) (lf 7852679219) (lf 7852679219)) (lf 3342691))) (node (node (node (lf 2617319431) (lf 89620667432988) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810447) (lf 900822184887795752) (lf 61026049810447) (lf 61026049810447)) (node (lf 53332287348809) (lf 108858027212870) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980598971) (lf 16375513176) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154239499) (lf 13087014976) (lf 3154239499) (lf 3154239499)) (node (lf 1515703) (lf 7527172402059630149686) (lf 1515703) (lf 1515703)) (node (lf 942183) (lf 8560036924712169029644) (lf 942183) (lf 942183)) (lf 17249050873)) (node (node (lf 12550643867) (lf 79171279978512) (lf 12550643867) (lf 12550643867)) (node (lf 113812943986823) (lf 138546787385408) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835899593) (lf 6936777502612443775012) (lf 136904835899593) (lf 136904835899593)) (lf 3277113)) (node (node (lf 1466531) (lf 918820090991149084) (lf 1466531) (lf 1466531)) (node (lf 131405532717199) (lf 1135024762163822678) (lf 131405532717199) (lf 131405532717199)) (node (lf 1675407239156768882) (lf 7453313361573549899818) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3195253))) (node (node (node (lf 22541129293831) (lf 138549404860456) (lf 22541129293831) (lf 22541129293831)) (node (lf 11289668611578869858322) (lf 981894675969933352) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510733439131) (lf 738665111585325064) (lf 121510733439131) (lf 121510733439131)) (lf 114852675792889672658419772)) (node (node (lf 88520417976457) (lf 1117002669690388552) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227824150620029098) (lf 918836583665762362) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 9396125708) (lf 1990819) (lf 1990819)) (lf 3244301)) (node (node (lf 85837127663781805736280084) (lf 7600896307069098344464) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259986953) (lf 9298086864632337252424) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 11006574628) (lf 15772246187) (lf 15772246187)) (lf 3424585)) (node (node (lf 56628003266567) (lf 8855274910680699322396) (lf 56628003266567) (lf 56628003266567)) (node (lf 6510190665) (lf 9396019212) (lf 6510190665) (lf 6510190665)) (node (lf 2023543) (lf 11946098738) (lf 2023543) (lf 2023543)) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 819744752043212816) (lf 1106053) (lf 1106053)) (node (lf 10920724715757726105608) (lf 7896125283639350624284) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14430134419) (lf 12348809272) (lf 14430134419) (lf 14430134419)) (node (lf 66528306077753) (lf 111063291478076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624270987) (lf 100066497658934) (lf 13624270987) (lf 13624270987)) (node (lf 16443220153) (lf 131948912312360) (lf 16443220153) (lf 16443220153)) (node (lf 68725718491165) (lf 8560136001704948105224) (lf 68725718491165) (lf 68725718491165)) (lf 1007711)) (node (node (lf 151734483853316) (lf 1117010368419266646) (lf 151734483853316) (lf 151734483853316)) (node (lf 516143) (lf 1135009369001033786) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 12616957972) (lf 6912794663) (lf 6912794663)) (lf 3178789)) (node (node (lf 1564833) (lf 7896125277042280857616) (lf 1564833) (lf 1564833)) (node (lf 129206509461643) (lf 9150512914241415659596) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943791) (lf 8560054953404329705510) (lf 16040943791) (lf 16040943791)) (lf 3539291))) (node (node (node (lf 872488965) (lf 783715955829489692) (lf 872488965) (lf 872488965)) (node (lf 15771984011) (lf 1116978477548699676) (lf 15771984011) (lf 15771984011)) (node (lf 65426915254343) (lf 14765514844) (lf 65426915254343) (lf 65426915254343)) (node (lf 1121531563521933496) (lf 13288439878) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 13758472331) (lf 109962102112320) (lf 13758472331) (lf 13758472331)) (node (lf 7010591510958326464662) (lf 918829987938271278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 76971719688204) (lf 778319) (lf 778319)) (lf 9445859000902036996286)) (node (node (lf 101165808402568) (lf 7526974222785304559632) (lf 101165808402568) (lf 101165808402568)) (node (lf 1728707) (lf 113256140750912) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 747687704002871332) (lf 66528037642313) (lf 66528037642313)) (lf 3359023)) (node (node (lf 6509830161) (lf 9150566924451595370512) (lf 6509830161) (lf 6509830161)) (node (lf 14765629642) (lf 981897974907617358) (lf 14765629642) (lf 14765629642)) (node (lf 16577896691) (lf 846767996659007526) (lf 16577896691) (lf 16577896691)) (lf 3342697))) (node (node (node (lf 79187223900077411688054791) (lf 1134996726765027356) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11745452175) (lf 1116994970222805032) (lf 11745452175) (lf 11745452175)) (node (lf 12691900407449987498056) (lf 6124949611188743929864) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16846250171) (lf 134155988795496) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745222795) (lf 131954482479168) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 9150485880549023481910) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 8560090967907697573900) (lf 1892581) (lf 1892581)) (lf 3162371)) (node (node (lf 12550627467) (lf 7527055287578597376016) (lf 12550627467) (lf 12550627467)) (node (lf 118211393151111) (lf 7600977402648716738632) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117020816129425608) (lf 101166076067876) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375425)) (node (node (lf 10773348921001831055364) (lf 1116978477548240924) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071978770998018190) (lf 1117012562409160794) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712114419) (lf 108863060230186) (lf 16712114419) (lf 16712114419)) (lf 3252619))) (node (node (node (lf 9740205152083120300036) (lf 95668450885678) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12550856883) (lf 1135017065582231592) (lf 12550856883) (lf 12550856883)) (node (lf 120410684874907) (lf 9002749773083725561864) (lf 120410684874907) (lf 120410684874907)) (lf 139105067245757)) (node (node (lf 3422724115) (lf 963882481382768716) (lf 3422724115) (lf 3422724115)) (node (lf 1548349) (lf 1116994970222854202) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 9003056020057410568204) (lf 7315726437) (lf 7315726437)) (lf 3408145)) (node (node (lf 121506840682637) (lf 900799095143661584) (lf 121506840682637) (lf 121506840682637)) (node (lf 12101532535098123534344) (lf 9150548940839411433544) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 13429788193594314408036) (lf 134151425392676) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293515)) (node (node (lf 127005338427527) (lf 927827290380304412) (lf 127005338427527) (lf 127005338427527)) (node (lf 6510190609) (lf 1826836) (lf 6510190609) (lf 6510190609)) (node (lf 7986798647) (lf 97863783350322) (lf 7986798647) (lf 7986798647)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 918823943845543952) (lf 1597573) (lf 1597573)) (node (lf 10920940896786378424328) (lf 9150503880653881835548) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8929206034056095482002) (lf 14966816828) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950812216) (lf 127555966140476) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7453250302387237781643) (lf 102265520652346) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134153036562610) (lf 1135039055815114792) (lf 134153036562610) (lf 134153036562610)) (node (lf 14832853149) (lf 127552476479496) (lf 14832853149) (lf 14832853149)) (lf 2105595)) (node (node (lf 10256777044238822162438) (lf 131952334995552) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35738222010401) (lf 927851479636181056) (lf 35738222010401) (lf 35738222010401)) (node (lf 15638257863) (lf 720916) (lf 15638257863) (lf 15638257863)) (lf 3309861)) (node (node (lf 1564827) (lf 9150503874056812068880) (lf 1564827) (lf 1564827)) (node (lf 8634004080183119200394) (lf 981896875395989580) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 7453286337776762372134) (lf 1974385) (lf 1974385)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 107212853215260) (lf 2483134469) (lf 2483134469)) (node (lf 1400973) (lf 837765192095219752) (lf 1400973) (lf 1400973)) (node (lf 135804116164807) (lf 15570108511) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 127556905664586) (lf 8389615707) (lf 8389615707))) (node (node (lf 13758505101) (lf 112163272884288) (lf 13758505101) (lf 13758505101)) (node (lf 9076653868811560468630) (lf 7527109351664846848054) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321753) (lf 90169349013516) (lf 6510321753) (lf 6510321753)) (lf 8658067553)) (node (node (lf 101165808402568) (lf 9297861653864642740240) (lf 101165808402568) (lf 101165808402568)) (node (lf 56630687883271) (lf 117654187327552) (lf 56630687883271) (lf 56630687883271)) (node (lf 108807751488355205487820872) (lf 9002758795676143108132) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522863)) (node (node (lf 1335331) (lf 1134986279256850448) (lf 1335331) (lf 1335331)) (node (lf 120960038027404) (lf 1135020364117311566) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577880275) (lf 11140956198) (lf 16577880275) (lf 16577880275)) (lf 3260781))) (node (node (node (lf 13355786375) (lf 4496818216) (lf 13355786375) (lf 13355786375)) (node (lf 1433745) (lf 117653516058664) (lf 1433745) (lf 1433745)) (node (lf 1549304248956297288) (lf 738665108095533064) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 68727732084845)) (node (node (lf 13892968591) (lf 138551552344128) (lf 13892968591) (lf 13892968591)) (node (lf 67623924949035) (lf 9150503894947532996662) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 103363488743436) (lf 1876131) (lf 1876131)) (lf 3260675)) (node (node (lf 1286173) (lf 7527091316375616405520) (lf 1286173) (lf 1286173)) (node (lf 8486430125394151096454) (lf 8855355999663247949896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 9002839860469435924516) (lf 7315742795) (lf 7315742795)) (lf 3506497)) (node (node (lf 1876133) (lf 7600842270470639566876) (lf 1876133) (lf 1876133)) (node (lf 7583948877) (lf 1135039055815114848) (lf 7583948877) (lf 7583948877)) (node (lf 16980582645) (lf 11409391658) (lf 16980582645) (lf 16980582645)) (lf 3539321))) (node (node (node (lf 13490004101) (lf 95668451147822) (lf 13490004101) (lf 13490004101)) (node (lf 16308986035) (lf 1117004865827602472) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029609626) (lf 91268592222216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1153060609606975708)) (node (node (lf 5570453523) (lf 1080976071694614604) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311901) (lf 900822186498523194) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 90165859352596) (lf 7315693605) (lf 7315693605)) (lf 3227925)) (node (node (lf 990895282853224602) (lf 79171280175120) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 127556839325832) (lf 9150566955237920948296) (lf 127556839325832) (lf 127556839325832)) (node (lf 13429788193594314358860) (lf 90167201955876) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3162451)) (node (node (lf 1035927981061849222) (lf 1080949679992602652) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7583899665) (lf 801731999512805414) (lf 7583899665) (lf 7583899665)) (node (lf 16712130775) (lf 8117414170323392626744) (lf 16712130775) (lf 16712130775)) (lf 3539327))))) (node (node (node (node (node (lf 90117) (lf 100066497421366) (lf 90117) (lf 90117)) (node (lf 31338833174537) (lf 7896107269240841109532) (lf 31338833174537) (lf 31338833174537)) (node (lf 1728595) (lf 12819185706) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 12348751928) (lf 16577781943) (lf 16577781943))) (node (node (lf 5033271307) (lf 837769597188259894) (lf 5033271307) (lf 5033271307)) (node (lf 12685090995) (lf 1117005965339246632) (lf 12685090995) (lf 12685090995)) (node (lf 53332555816989) (lf 765686709349597192) (lf 53332555816989) (lf 53332555816989)) (lf 1153060609204125884)) (node (node (lf 14161436819) (lf 1080977171206242382) (lf 14161436819) (lf 14161436819)) (node (lf 1548445) (lf 9150503897146556252218) (lf 1548445) (lf 1548445)) (node (lf 134155989721252) (lf 91266713174036) (lf 134155989721252) (lf 134155989721252)) (lf 3375389)) (node (node (lf 778273) (lf 7600959357463881646096) (lf 778273) (lf 778273)) (node (lf 99740291233316286277107722) (lf 9150666034429723279432) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449927727) (lf 1098968476817391652) (lf 7449927727) (lf 7449927727)) (lf 3178841))) (node (node (node (lf 1204363) (lf 107212048171024) (lf 1204363) (lf 1204363)) (node (lf 10994736874783047434250) (lf 9150512887853136592924) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1999058) (lf 13556768842) (lf 1999058) (lf 1999058)) (node (lf 136905775456441) (lf 909830486070214716) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9887797105876965343236) (lf 963872585778118714) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 30239992635415) (lf 900815587818078254) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353181) (lf 1044909887589253128) (lf 16980353181) (lf 16980353181)) (lf 2056439)) (node (node (lf 12282159251) (lf 1117024659922944112) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705601568) (lf 1135017065582231616) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781927) (lf 7248478228) (lf 16577781927) (lf 16577781927)) (lf 3457321)) (node (node (lf 1564815) (lf 8855364976076177129488) (lf 1564815) (lf 1564815)) (node (lf 7315497035) (lf 1135019264605683788) (lf 7315497035) (lf 7315497035)) (node (lf 17248952553) (lf 101166210285606) (lf 17248952553) (lf 17248952553)) (lf 3514795))) (node (node (node (lf 90169349832837) (lf 927831143905607708) (lf 90169349832837) (lf 90169349832837)) (node (lf 1433647) (lf 1080963973643681832) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 16376127604) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 14764703832) (lf 16980599027) (lf 16980599027))) (node (node (lf 7526974222789667537028) (lf 119857706909760) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 66524816023593) (lf 100062001102902) (lf 66524816023593) (lf 66524816023593)) (node (lf 876645) (lf 6789149493632830849036) (lf 876645) (lf 876645)) (lf 8657969249)) (node (node (lf 6107389979) (lf 927820693310341136) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768159698950) (lf 1135026961187029056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 765702102512386084) (lf 136904835915977) (lf 136904835915977)) (lf 3359031)) (node (node (lf 1351843) (lf 837755296490520604) (lf 1351843) (lf 1351843)) (node (lf 7449731143) (lf 9150566962934502342742) (lf 7449731143) (lf 7449731143)) (node (lf 2007157) (lf 1098969576329019430) (lf 2007157) (lf 2007157)) (lf 3457393))) (node (node (node (lf 13356032135) (lf 10939531304) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 918844280247222312) (lf 1466419) (lf 1466419)) (node (lf 104576584825607806998102042) (lf 6789140484234552836104) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 68727329235005)) (node (node (lf 2214731789) (lf 109962102308936) (lf 2214731789) (lf 2214731789)) (node (lf 138001260109995) (lf 1116992771199860790) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 9395961868) (lf 1990891) (lf 1990891)) (lf 3408135)) (node (node (lf 51131384569869) (lf 837748699823554576) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047028807) (lf 927851480844189768) (lf 7047028807) (lf 7047028807)) (node (lf 16040943787) (lf 846766897147379748) (lf 16040943787) (lf 16040943787)) (lf 3227975)) (node (node (lf 56628540153895) (lf 7527109337371195686940) (lf 56628540153895) (lf 56628540153895)) (node (lf 7584096335) (lf 12818907144) (lf 7584096335) (lf 7584096335)) (node (lf 16980549861) (lf 846774592386596914) (lf 16980549861) (lf 16980549861)) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 734172510832263184) (lf 155659) (lf 155659)) (node (lf 57728185999397) (lf 9150485866255372320796) (lf 57728185999397) (lf 57728185999397)) (node (lf 12470512453668770955282) (lf 11946156082) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528440393817) (lf 134152767569976) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11476770955) (lf 918834390481076278) (lf 11476770955) (lf 11476770955)) (node (lf 16443220147) (lf 119853210615848) (lf 16443220147) (lf 16443220147)) (node (lf 68725987057741) (lf 8560117987306438590472) (lf 68725987057741) (lf 68725987057741)) (lf 1056863)) (node (node (lf 151734483853330) (lf 117660831187030) (lf 151734483853330) (lf 151734483853330)) (node (lf 532543) (lf 9298086856935755857978) (lf 532543) (lf 532543)) (node (lf 7449927751) (lf 846777889042399252) (lf 7449927751) (lf 7449927751)) (lf 3359007)) (node (node (lf 1319067) (lf 9150485859658302554128) (lf 1319067) (lf 1319067)) (node (lf 129206375243915) (lf 8043708269816829296716) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175194319) (lf 93469628776486) (lf 16175194319) (lf 16175194319)) (lf 3342681))) (node (node (node (lf 1597587) (lf 1134996725959720976) (lf 1597587) (lf 1597587)) (node (lf 15772016811) (lf 9150566931048665137180) (lf 15772016811) (lf 15772016811)) (node (lf 48934106587207) (lf 14966997074) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284712) (lf 115462009143366) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9731940491) (lf 1116994973108994106) (lf 9731940491) (lf 9731940491)) (node (lf 93696104730989123407757334) (lf 900815589428756526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794719) (lf 801717702841499660) (lf 794719) (lf 794719)) (lf 2023615)) (node (node (lf 14429905047) (lf 6862891436130552741904) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 1117004865827602496) (lf 680003) (lf 680003)) (node (lf 66528037642343) (lf 6789149506826970382372) (lf 66528037642343) (lf 66528037642343)) (lf 3260715)) (node (node (lf 4362346525) (lf 963849491537641488) (lf 4362346525) (lf 4362346525)) (node (lf 6241755149) (lf 963883576398102606) (lf 6241755149) (lf 6241755149)) (node (lf 7986896947) (lf 7453331373773036159014) (lf 7986896947) (lf 7986896947)) (lf 3539303))) (node (node (node (lf 4764803079) (lf 107212853477404) (lf 4764803079) (lf 4764803079)) (node (lf 11142112669538808283150) (lf 918836583665713192) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 66526963769431) (lf 1098993770618060882) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315739) (lf 127558113624156) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154239495) (lf 131948912050211) (lf 3154239495) (lf 3154239495)) (node (lf 16711622839) (lf 7896107283534492270646) (lf 16711622839) (lf 16711622839)) (node (lf 942187) (lf 9002758782482003574796) (lf 942187) (lf 942187)) (lf 17249050865)) (node (node (lf 14698127515) (lf 1080943082922639376) (lf 14698127515) (lf 14698127515)) (node (lf 127008023060679) (lf 1117024657037197376) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803273) (lf 97867541135396) (lf 136905372803273) (lf 136905372803273)) (lf 3359035)) (node (node (lf 1351717) (lf 963856087935942684) (lf 1351717) (lf 1351717)) (node (lf 1071978770998051014) (lf 9150666042126304673878) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1675405039932162148) (lf 103365502009386) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3277173))) (node (node (node (lf 22541129293829) (lf 138546787147816) (lf 22541129293829) (lf 22541129293829)) (node (lf 11289920815357227327522) (lf 109957605818408) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138003542139083) (lf 8117306057544056471560) (lf 138003542139083) (lf 138003542139083)) (lf 114852675792889672658288700)) (node (node (lf 9731940489) (lf 1117002671837872200) (lf 9731940489) (lf 9731940489)) (node (lf 9224227824150620029082) (lf 927843783054721082) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1597603) (lf 134149814779916) (lf 1597603) (lf 1597603)) (lf 3293453)) (node (node (lf 85837127663781805736280076) (lf 8043618164838932889616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047159881) (lf 8043744296414825070664) (lf 7047159881) (lf 7047159881)) (node (lf 1126030764498567338) (lf 120957285662756) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3162443)) (node (node (lf 88859811120682653817520134) (lf 9150422815860589019164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583932489) (lf 14966423564) (lf 7583932489) (lf 7583932489)) (node (lf 8121147479) (lf 127555295051826) (lf 8121147479) (lf 8121147479)) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 837759150552727568) (lf 1138821) (lf 1138821)) (node (lf 10920940896786378440740) (lf 8043699236229295472668) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 16309248211) (lf 14966784056) (lf 16309248211) (lf 16309248211)) (node (lf 66528305946681) (lf 115461338054716) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11476885643) (lf 1080963977066709046) (lf 11476885643) (lf 11476885643)) (node (lf 16443187365) (lf 136347495694376) (lf 16443187365) (lf 16443187365)) (node (lf 12839492374438441861196) (lf 846751503984590856) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 974959)) (node (node (lf 1237015) (lf 119857706958938) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 9298239979323086733370) (lf 1564859) (lf 1564859)) (node (lf 108203214782563847118569510) (lf 103359999082516) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3195173)) (node (node (lf 1826977) (lf 8043699229632225706000) (lf 1826977) (lf 1826977)) (node (lf 129207314768011) (lf 9298086866831360507980) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911055) (lf 765703203366191142) (lf 16040911055) (lf 16040911055)) (lf 3244381))) (node (node (node (lf 1409359877) (lf 819744752848519196) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 1134992876326617116) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 65426915254295) (lf 14764728412) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153058410315186360) (lf 115462277578826) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 9731940485) (lf 109955995164736) (lf 9731940485) (lf 9731940485)) (node (lf 9076653869361651925158) (lf 927837187193028654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 1044912086343385100) (lf 1827035) (lf 1827035)) (lf 2105473)) (node (node (lf 10738647176) (lf 7600761199080276983824) (lf 10738647176) (lf 10738647176)) (node (lf 1630279) (lf 1080977167783411776) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 8117315080136474017828) (lf 66528037642281) (lf 66528037642281)) (lf 3408175)) (node (node (lf 6510092321) (lf 9298140877041540218896) (lf 6510092321) (lf 6510092321)) (node (lf 120960038027404) (lf 9150566958536455831630) (lf 120960038027404) (lf 120960038027404)) (node (lf 16846332147) (lf 11140792358) (lf 16846332147) (lf 16846332147)) (lf 3178861))) (node (node (node (lf 9597689991) (lf 95668450738216) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 1135009369000722472) (lf 11745419407) (lf 11745419407)) (node (lf 1549291054346977352) (lf 76974940848136) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16846119099) (lf 16375513196) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706443) (lf 136350381572160) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487979) (lf 9298059833138968330294) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 6936804511016068513804) (lf 1925349) (lf 1925349)) (lf 3187075)) (node (node (lf 14698111115) (lf 7600842263873569800208) (lf 14698111115) (lf 14698111115)) (node (lf 127007486173319) (lf 7896125307828606435400) (lf 127007486173319) (lf 127007486173319)) (node (lf 1117024664621465800) (lf 828752497295687716) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3408193)) (node (node (lf 10773348921001831055364) (lf 1134992876326158364) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092016033906830) (lf 1135026961187078234) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549875) (lf 111062083518506) (lf 16980549875) (lf 16980549875)) (lf 3424633))) (node (node (node (lf 9731907719) (lf 107214061174830) (lf 9731907719) (lf 9731907719)) (node (lf 12282388627) (lf 927853678659469352) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675210) (lf 6272640657369000624136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139105067049149)) (node (node (lf 5570207763) (lf 981896879892283468) (lf 5570207763) (lf 5570207763)) (node (lf 35738222026781) (lf 7527172404258653405242) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 1098955282677858316) (lf 7852597349) (lf 7852597349)) (lf 3457297)) (node (node (lf 121508719730829) (lf 918813493921579024) (lf 121508719730829) (lf 121508719730829)) (node (lf 128106595147913) (lf 9298122893429356281928) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429734148749317144652) (lf 909817290588504100) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3178833)) (node (node (lf 819750800901554310) (lf 963856087936139292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7583932433) (lf 12819136548) (lf 7583932433) (lf 7583932433)) (node (lf 7986667575) (lf 103366441533496) (lf 7986667575) (lf 7986667575)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 927831143100301328) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 9298077833243826683932) (lf 1400875) (lf 1400875)) (node (lf 16443482323) (lf 13289119814) (lf 16443482323) (lf 16443482323)) (node (lf 113643491687329514818043960) (lf 12617351228) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1155085) (lf 107214866481210) (lf 1155085) (lf 1155085)) (node (lf 134152768077988) (lf 1135043453861691432) (lf 134152768077988) (lf 134152768077988)) (node (lf 139103053766861) (lf 9127690248) (lf 139103053766861) (lf 139103053766861)) (lf 2105591)) (node (node (lf 1237139) (lf 136350381572192) (lf 1237139) (lf 1237139)) (node (lf 70922862567481) (lf 963880277192015936) (lf 70922862567481) (lf 70922862567481)) (node (lf 15638257831) (lf 15570108436) (lf 15638257831) (lf 15638257831)) (lf 3326245)) (node (node (lf 1826971) (lf 9298077826646756917264) (lf 1826971) (lf 1826971)) (node (lf 8634058123378647646346) (lf 8855419052257054507084) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211053) (lf 8117369124431514189862) (lf 7584211053) (lf 7584211053)) (lf 3375457))) (node (node (node (lf 2483200005) (lf 900809546141335580) (lf 2483200005) (lf 2483200005)) (node (lf 1548453) (lf 837769590141796392) (lf 1548453) (lf 1548453)) (node (lf 118211661586583) (lf 15571083368) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 13556875338) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537246853) (lf 113260637044800) (lf 10537246853) (lf 10537246853)) (node (lf 1515577) (lf 9150422830154240180278) (lf 1515577) (lf 1515577)) (node (lf 8657838173) (lf 738667310608580620) (lf 8657838173) (lf 8657838173)) (lf 8658067521)) (node (node (lf 12349341832) (lf 819734300642836496) (lf 12349341832) (lf 12349341832)) (node (lf 98531217821735768226848834) (lf 1080981565829988416) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807456308923179341512744) (lf 6567806592340562624548) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162419)) (node (node (lf 303139) (lf 9150666003643397701648) (lf 303139) (lf 303139)) (node (lf 14765629580) (lf 9150666037728258162766) (lf 14765629580) (lf 14765629580)) (node (lf 16577880243) (lf 134151559610406) (lf 16577880243) (lf 16577880243)) (lf 3309933))) (node (node (node (lf 11208351879) (lf 109955995164712) (lf 11208351879) (lf 11208351879)) (node (lf 1974447) (lf 6442975272) (lf 1974447) (lf 1974447)) (node (lf 1794139) (lf 9126969352) (lf 1794139) (lf 1794139)) (lf 68727732084829)) (node (node (lf 7600842263877932630150) (lf 918844286085726280) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 67623924883483) (lf 9150512902146787754038) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925351) (lf 846753701665669132) (lf 1925351) (lf 1925351)) (lf 3285391)) (node (node (lf 18143888187405) (lf 819734303461523472) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466154191170060422) (lf 9150503904843137646664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 103365099356196) (lf 7315742763) (lf 7315742763)) (lf 3522881)) (node (node (lf 15369281669) (lf 819740898383806492) (lf 15369281669) (lf 15369281669)) (node (lf 5302231057) (lf 1135043453861691488) (lf 5302231057) (lf 5302231057)) (node (lf 16980582645) (lf 134151828045866) (lf 16980582645) (lf 16980582645)) (lf 3187075))) (node (node (node (lf 13490069641) (lf 107214061436974) (lf 13490069641) (lf 13490069641)) (node (lf 16308920467) (lf 1135019264605519912) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956382669815962) (lf 8117315064743311228936) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1153060609606975676)) (node (node (lf 12013723795) (lf 1135019267223158860) (lf 12013723795) (lf 12013723795)) (node (lf 1548475) (lf 9298059835337991585850) (lf 1548475) (lf 1548475)) (node (lf 7852564517) (lf 90167201529876) (lf 7852564517) (lf 7852564517)) (lf 3277077)) (node (node (lf 990895282651873420) (lf 1080943082922835984) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15570903176) (lf 9298140907827865796680) (lf 15570903176) (lf 15570903176)) (node (lf 1957999) (lf 1098968476817227812) (lf 1957999) (lf 1957999)) (lf 3195219)) (node (node (lf 8486322024707295297670) (lf 1116978477548437532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7584096273) (lf 12819152934) (lf 7584096273) (lf 7584096273)) (node (lf 16712130743) (lf 8560136028093227171896) (lf 16712130743) (lf 16712130743)) (lf 89619861889040))))) (node (node (node (node (node (lf 155653) (lf 10939293760) (lf 155653) (lf 155653)) (node (lf 57728185999399) (lf 8043681221830785957916) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512453668972421186) (lf 11409285162) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577650871) (lf 120958627840056) (lf 16577650871) (lf 16577650871))) (node (node (lf 5033517067) (lf 100066497396790) (lf 5033517067) (lf 5033517067)) (node (lf 12416606373) (lf 1135020364117164072) (lf 12416606373) (lf 12416606373)) (node (lf 68725718605901) (lf 8560054936911655288840) (lf 68725718605901) (lf 68725718605901)) (lf 1056891)) (node (node (lf 945853788618670227) (lf 1117005970372755534) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 2072765) (lf 9298077849736501100602) (lf 2072765) (lf 2072765)) (node (lf 1892455) (lf 1098969576328445972) (lf 1892455) (lf 1892455)) (lf 3391773)) (node (node (lf 221199) (lf 8043681215233716191248) (lf 221199) (lf 221199)) (node (lf 120410416455883) (lf 9298239987019668127816) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449731119) (lf 6567806593440074252326) (lf 7449731119) (lf 7449731119)) (lf 3211609))) (node (node (node (lf 1335435) (lf 1080953530431176720) (lf 1335435) (lf 1335435)) (node (lf 10994736881380117200906) (lf 9298086840443081441308) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16376365266) (lf 14966931530) (lf 16376365266) (lf 16376365266)) (node (lf 141303956283625) (lf 990895278289256508) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9887797112474236461066) (lf 981886984287633466) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 65424633258023) (lf 95663954591790) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053652125) (lf 738667307118788620) (lf 139103053652125) (lf 139103053652125)) (lf 2056431)) (node (node (lf 14429642899) (lf 1135039058432458864) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705568800) (lf 927853678659469376) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 1044956066809085972) (lf 15503777959) (lf 15503777959)) (lf 3506473)) (node (node (lf 8191210140627507527822) (lf 9150512881256066826256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5167996941) (lf 9150666036628746534988) (lf 5167996941) (lf 5167996941)) (node (lf 140753663541480) (lf 8560118003799113007142) (lf 140753663541480) (lf 140753663541480)) (lf 3162467))) (node (node (node (lf 1006706695) (lf 963859940924637212) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 1135007169977434152) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553853078) (lf 16375513183) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 15570108504) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154255887) (lf 119859854393408) (lf 3154255887) (lf 3154255887)) (node (lf 1405158271937331240) (lf 1080963973643763766) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 942181) (lf 6936723446222775697420) (lf 942181) (lf 942181)) (lf 8657969217)) (node (node (lf 10537361555) (lf 963849490866176016) (lf 10537361555) (lf 10537361555)) (node (lf 118211393167559) (lf 131948912312384) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803301) (lf 8560054952304818077732) (lf 136905372803301) (lf 136905372803301)) (lf 3424567)) (node (node (lf 1368227) (lf 85766202261532) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 1080981565830070358) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867123) (lf 97867943788586) (lf 68727597867123) (lf 68727597867123)) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 131952334995496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32439284424723) (lf 927851479636181032) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733439179) (lf 6936714436824497684488) (lf 121510733439179) (lf 121510733439179)) (lf 68726792364093)) (node (node (lf 10035172900632860393480) (lf 109964249792584) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 138001260109979) (lf 9298276005921082507318) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925283) (lf 120955675049996) (lf 1925283) (lf 1925283)) (lf 3211529)) (node (node (lf 85835946946058649289785356) (lf 7379535378184181071888) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4899528713) (lf 8855365006862502707272) (lf 4899528713) (lf 4899528713)) (node (lf 16846250187) (lf 108862657576996) (lf 16846250187) (lf 16846250187)) (lf 3260743)) (node (node (lf 30239724199943) (lf 7600896313666168111132) (lf 30239724199943) (lf 30239724199943)) (node (lf 6510206993) (lf 9127583752) (lf 6510206993) (lf 6510206993)) (node (lf 2072821) (lf 846774593728774194) (lf 2072821) (lf 2072821)) (lf 3441021)))) (node (node (node (node (lf 548883) (lf 89619861667856) (lf 548883) (lf 548883)) (node (lf 57727112224777) (lf 9298059818845317169180) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698602707) (lf 14966734898) (lf 14698602707) (lf 14698602707)) (node (lf 70926621122649) (lf 101162318233656) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 13624254603) (lf 927841589735833654) (lf 13624254603) (lf 13624254603)) (node (lf 16443138213) (lf 1080983764853276712) (lf 16443138213) (lf 16443138213)) (node (lf 53332555702301) (lf 103363220307976) (lf 53332555702301) (lf 53332555702301)) (lf 1007735)) (node (node (lf 151734014066692) (lf 1080981571400237142) (lf 151734014066692) (lf 151734014066692)) (node (lf 516155) (lf 981886979791339578) (lf 516155) (lf 516155)) (node (lf 7986798663) (lf 12348489748) (lf 7986798663) (lf 7986798663)) (lf 3408159)) (node (node (lf 1319063) (lf 9298059812248247402512) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 927853679867445324) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 7453250308979743342630) (lf 16175194287) (lf 16175194287)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 89620666974236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 9298140883638609985564) (lf 12550758539) (lf 12550758539)) (node (lf 65426915254355) (lf 778328) (lf 65426915254355) (lf 65426915254355)) (node (lf 9445854497302812360888) (lf 13288276038) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537246859) (lf 1135009371618508858) (lf 10537246859) (lf 10537246859)) (node (lf 101717107957927) (lf 9298059828740921819182) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 828739301008375820) (lf 778331) (lf 778331)) (lf 1958111)) (node (node (lf 12416376969) (lf 702640711002193936) (lf 12416376969) (lf 12416376969)) (node (lf 1630403) (lf 1135019264605519936) (lf 1630403) (lf 1630403)) (node (lf 66527500754985) (lf 6936723459416915230756) (lf 66527500754985) (lf 66527500754985)) (lf 3309867)) (node (node (lf 6509830173) (lf 981863890047156240) (lf 6509830173) (lf 6509830173)) (node (lf 7315496973) (lf 9150548944137946316878) (lf 7315496973) (lf 7315496973)) (node (lf 8255332403) (lf 8117414160427787976742) (lf 8255332403) (lf 8255332403)) (lf 3211625))) (node (node (node (lf 2617434119) (lf 1080953531236483100) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594819598) (lf 963872580610506792) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526426882121) (lf 630578715964833800) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315707) (lf 14764834908) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301985295) (lf 131952334995520) (lf 5301985295) (lf 5301985295)) (node (lf 16711622839) (lf 8043681236124437119030) (lf 16711622839) (lf 16711622839)) (node (lf 942147) (lf 93467883945996) (lf 942147) (lf 942147)) (lf 17249018097)) (node (node (lf 12550627475) (lf 1116971880478474256) (lf 12550627475) (lf 12550627475)) (node (lf 118210990497927) (lf 1135039055815114816) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117024664621465828) (lf 801730899531415588) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3391803)) (node (node (lf 1315073083908046852) (lf 85768349745180) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 999912930287337614) (lf 9298276023513268551766) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1675407238955417700) (lf 846770194340085802) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3309941))) (node (node (node (lf 40134926016521) (lf 819750800632234030) (lf 40134926016521) (lf 40134926016521)) (node (lf 11289920813158002606098) (lf 1080973869248479272) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733373595) (lf 8560027915313891016712) (lf 121510733373595) (lf 121510733373595)) (lf 114852675792889672121417788)) (node (node (lf 720655664502898824) (lf 927853684363739212) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9224227824150619963546) (lf 102261024358458) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8929278100447367282850) (lf 990868890010189836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326221)) (node (node (lf 121506572230797) (lf 837748701971038224) (lf 121506572230797) (lf 121506572230797)) (node (lf 5973286921) (lf 963880277863219272) (lf 5973286921) (lf 5973286921)) (node (lf 68727060930667) (lf 127554355527716) (lf 68727060930667) (lf 68727060930667)) (lf 3195211)) (node (node (lf 100617059360903) (lf 900805692213428252) (lf 100617059360903) (lf 100617059360903)) (node (lf 5167980561) (lf 1564692) (lf 5167980561) (lf 5167980561)) (node (lf 8121147447) (lf 11946262578) (lf 8121147447) (lf 8121147447)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 89619861864464) (lf 1204357) (lf 1204357)) (node (lf 10920940888539839889416) (lf 918820092333621276) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14698569875) (lf 12819333180) (lf 14698569875) (lf 14698569875)) (node (lf 66527500640313) (lf 12617187388) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13624369291) (lf 1116992774085738550) (lf 13624369291) (lf 13624369291)) (node (lf 16443220133) (lf 138546787385384) (lf 16443220133) (lf 16443220133)) (node (lf 14832853197) (lf 108860778528776) (lf 14832853197) (lf 14832853197)) (lf 909407)) (node (node (lf 5838659591) (lf 119859854442586) (lf 5838659591) (lf 5838659591)) (node (lf 1564855) (lf 9298276008120105762874) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 13288128532) (lf 16040927463) (lf 16040927463)) (lf 3227941)) (node (node (lf 1269911) (lf 918813495263854608) (lf 1269911) (lf 1269911)) (node (lf 8634058124478226456770) (lf 963882476886474828) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911023) (lf 6936777503711955402790) (lf 16040911023) (lf 16040911023)) (lf 3277149))) (node (node (node (lf 2483101701) (lf 837759151358033948) (lf 2483101701) (lf 2483101701)) (node (lf 1400997) (lf 9298239962830412316700) (lf 1400997) (lf 1400997)) (node (lf 103367511432038939215151174) (lf 14967079004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410180968632) (lf 13556711498) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10537279629) (lf 109964249595968) (lf 10537279629) (lf 10537279629)) (node (lf 9076653869361651925142) (lf 981880382721572910) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 6125057699778824273932) (lf 1827031) (lf 1827031)) (lf 8658067577)) (node (node (lf 12349341846) (lf 702640713149677584) (lf 12349341846) (lf 12349341846)) (node (lf 56630687948871) (lf 1117005965339246656) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129453998121) (lf 8560036937906308562980) (lf 62129453998121) (lf 62129453998121)) (lf 3457327)) (node (node (lf 1319069) (lf 1080943082923098128) (lf 1319069) (lf 1319069)) (node (lf 13758972044) (lf 1080977167783559246) (lf 13758972044) (lf 13758972044)) (node (lf 16443662547) (lf 120957419880486) (lf 16443662547) (lf 16443662547)) (lf 3195245))) (node (node (node (lf 10134560903) (lf 102265520603176) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 109955995140136) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248956297302) (lf 630578720528236552) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9298289549712696230074) (lf 1044956066809086040) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222791) (lf 136352529055808) (lf 11745222791) (lf 11745222791)) (node (lf 67624059232307) (lf 7600977392753112088630) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990885) (lf 101164465455116) (lf 1990885) (lf 1990885)) (lf 3219847)) (node (node (lf 14698373275) (lf 783705506442493968) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489772093634) (lf 8043699260418551283784) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664621449416) (lf 8560118002699601379364) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3440961)) (node (node (lf 1315106069256880132) (lf 6862972507520915324956) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5302231113) (lf 9298276025712291807322) (lf 5302231113) (lf 5302231113)) (node (lf 16980549875) (lf 11409227818) (lf 16980549875) (lf 16980549875)) (lf 3449251))) (node (node (node (lf 13490004103) (lf 918829992434565166) (lf 13490004103) (lf 13490004103)) (node (lf 16308953267) (lf 112156629106728) (lf 16308953267) (lf 16308953267)) (node (lf 8191345281055680184474) (lf 6789149491433807593480) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 141304224719069)) (node (node (lf 3422740499) (lf 112161125564492) (lf 3422740499) (lf 3422740499)) (node (lf 68723839311931) (lf 7600959380553625829434) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258149) (lf 765702099425329172) (lf 7047258149) (lf 7047258149)) (lf 3490065)) (node (node (lf 846764701413228684) (lf 927820693310537744) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15570903238) (lf 981894676372734024) (lf 15570903238) (lf 15570903238)) (node (lf 13429788193594314408012) (lf 945846087607533604) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3211601)) (node (node (lf 1035927981531652258) (lf 981870486714056732) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7584096329) (lf 11006631972) (lf 7584096329) (lf 7584096329)) (node (lf 16712130803) (lf 7305757431078695960632) (lf 16712130803) (lf 16712130803)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 963877532305375248) (lf 1204359) (lf 1204359)) (node (lf 32438747488267) (lf 7896134290838605381660) (lf 32438747488267) (lf 32438747488267)) (node (lf 16376365266) (lf 13288333382) (lf 16376365266) (lf 16376365266)) (node (lf 113643749955258445145505848) (lf 134153036005436) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 15944059559947) (lf 900822190994817082) (lf 15944059559947) (lf 15944059559947)) (node (lf 134153036513444) (lf 6863008546213539004462) (lf 134153036513444) (lf 134153036513444)) (node (lf 139103053766813) (lf 134149546344456) (lf 139103053766813) (lf 139103053766813)) (lf 2105583)) (node (node (lf 1237127) (lf 136352529055840) (lf 1237127) (lf 1237127)) (node (lf 11806208975238779568160) (lf 109957605818432) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 884756) (lf 16040911047) (lf 16040911047)) (lf 3326247)) (node (node (lf 1237135) (lf 7896134284241535614992) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 9298140910026889052236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194665) (lf 801732000385220646) (lf 7584194665) (lf 7584194665)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 918820090991108124) (lf 9463472261) (lf 9463472261)) (node (lf 1351821) (lf 900819985864507432) (lf 1351821) (lf 1351821)) (node (lf 135804116066455) (lf 1564780) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255332411) (lf 14093582418) (lf 8255332411) (lf 8255332411))) (node (node (lf 112710479093893) (lf 113262784528448) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737953558569) (lf 900819985864589366) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321697) (lf 8560027917512914272268) (lf 6510321697) (lf 6510321697)) (lf 8658034801)) (node (node (lf 1269787) (lf 79169132494864) (lf 1269787) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 1117010363385823296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 6789167521225479897124) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227955)) (node (node (lf 319523) (lf 9298239956233342550032) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 9298239990318203011150) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 1044926379995103270) (lf 16846315731) (lf 16846315731)) (lf 3342701))) (node (node (node (lf 13355835527) (lf 112161125400616) (lf 13355835527) (lf 13355835527)) (node (lf 16174669969) (lf 131948912050216) (lf 16174669969) (lf 16174669969)) (node (lf 104575551798932480008470554) (lf 6125057697579801018376) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 70926889558125)) (node (node (lf 1187857) (lf 963880282359513160) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665754) (lf 9150548930943806783542) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 8560136003903971360780) (lf 1990887) (lf 1990887)) (lf 3293443)) (node (node (lf 33537050976269) (lf 8855256889685120040976) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 9298077857433082495048) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960491) (lf 846766895805202468) (lf 7449960491) (lf 7449960491)) (lf 3547567)) (node (node (lf 1368103) (lf 7527091322972686172188) (lf 1368103) (lf 1368103)) (node (lf 6510207049) (lf 9298276037806919712880) (lf 6510207049) (lf 6510207049)) (node (lf 16712114405) (lf 1098971775352274986) (lf 16712114405) (lf 16712114405)) (lf 3219847))) (node (node (node (lf 900799099506311300) (lf 1080959579020197934) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 133602945163411) (lf 963883575726948392) (lf 133602945163411) (lf 133602945163411)) (node (lf 1810525) (lf 8560036922513145774088) (lf 1810525) (lf 1810525)) (lf 9445872513900345000124)) (node (node (lf 14161207443) (lf 963883583041880142) (lf 14161207443) (lf 14161207443)) (node (lf 12685107357) (lf 7600977394952135344186) (lf 12685107357) (lf 12685107357)) (node (lf 16443580645) (lf 801731996492808212) (lf 16443580645) (lf 16443580645)) (lf 3293461)) (node (node (lf 990895282853224588) (lf 1116971880478670864) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1663051) (lf 1080973869248675912) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 8560280132286187012132) (lf 7584211047) (lf 7584211047)) (lf 3277139)) (node (node (lf 31338833174565) (lf 1134992876326354972) (lf 31338833174565) (lf 31338833174565)) (node (lf 12396716473472877428808) (lf 11140849702) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 16577880279) (lf 108863999754296) (lf 16577880279) (lf 16577880279)) (lf 89620667195420))))) (node (node (node (node (node (lf 286725) (lf 112161125400643) (lf 286725) (lf 286725)) (node (lf 57727112241161) (lf 900805693824106524) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470404365078690807826) (lf 14966669354) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9150697582724241866934) (lf 127555697705016) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9597722763) (lf 107214598045750) (lf 9597722763) (lf 9597722763)) (node (lf 16443187379) (lf 117654187327528) (lf 16443187379) (lf 16443187379)) (node (lf 51133398229021) (lf 97865662087176) (lf 51133398229021) (lf 51133398229021)) (lf 1056887)) (node (node (lf 1243008891726479364) (lf 1135020366734786638) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16980091037) (lf 927843784262795322) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 11408850964) (lf 7047274567) (lf 7047274567)) (lf 3490077)) (node (node (lf 778267) (lf 900799096754339856) (lf 778267) (lf 778267)) (node (lf 129206509478091) (lf 9298276015816687157320) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194347) (lf 6789167522324991524902) (lf 16175194347) (lf 16175194347)) (lf 3277145))) (node (node (node (lf 1597579) (lf 1116982327450206224) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 963856088607408156) (lf 12550791339) (lf 12550791339)) (node (lf 1999068) (lf 14094426194) (lf 1999068) (lf 1999068)) (node (lf 136905641238713) (lf 103361341489212) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9887797112474035109892) (lf 102265520914490) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 65424633258007) (lf 7896107279136445759534) (lf 65424633258007) (lf 65424633258007)) (node (lf 1135028616763637916) (lf 747674506507747340) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 2023663)) (node (node (lf 12282159239) (lf 1135043456478969976) (lf 12282159239) (lf 12282159239)) (node (lf 581699) (lf 112156629106752) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 6272640672762163413028) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162411)) (node (node (lf 1318945) (lf 9298086833846011674640) (lf 1318945) (lf 1318945)) (node (lf 59928551710733) (lf 9298239989218691383372) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679251) (lf 828753598149492774) (lf 7852679251) (lf 7852679251)) (lf 3309923))) (node (node (node (lf 1543577607) (lf 981874339434151964) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810471) (lf 102258876825640) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798001593970114710) (lf 16376389748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 884824) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301739535) (lf 10939531328) (lf 5301739535) (lf 5301739535)) (node (lf 11511308769138242404392) (lf 1135007169977516086) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 876647) (lf 91268860657676) (lf 876647) (lf 876647)) (lf 8657838145)) (node (node (lf 10537361547) (lf 981863889644093456) (lf 10537361547) (lf 10537361547)) (node (lf 127007486189767) (lf 136347495694400) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789388489) (lf 9002776810074652622884) (lf 132506789388489) (lf 132506789388489)) (lf 3473719)) (node (node (lf 1400995) (lf 900805692213231644) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 1117010363385905238) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867109) (lf 101166478721066) (lf 68727597867109) (lf 68727597867109)) (lf 3178869))) (node (node (node (lf 1122313) (lf 136350381572136) (lf 1122313) (lf 1122313)) (node (lf 63225878470707) (lf 963880277192015912) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139091) (lf 90169080578056) (lf 138003542139091) (lf 138003542139091)) (lf 114852675792889672658419804)) (node (node (lf 9731956873) (lf 1080973872671359048) (lf 9731956873) (lf 9731956873)) (node (lf 7010609527555859234970) (lf 900822184887844922) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 127552744914956) (lf 1990851) (lf 1990851)) (lf 3178765)) (node (node (lf 85837127537679366701088780) (lf 7527109330774125920272) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57730333745223) (lf 9150512912042392404040) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846250155) (lf 111061680865316) (lf 16846250155) (lf 16846250155)) (lf 3342663)) (node (node (lf 56628540203047) (lf 837755299040804892) (lf 56628540203047) (lf 56628540203047)) (node (lf 7583948817) (lf 12818939916) (lf 7583948817) (lf 7583948817)) (node (lf 2007269) (lf 108863597101106) (lf 2007269) (lf 2007269)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783715955024183312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 7600977378459460927516) (lf 57728185999369) (lf 57728185999369)) (node (lf 16309215443) (lf 12819300408) (lf 16309215443) (lf 16309215443)) (node (lf 66528306077785) (lf 108864268189756) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11476787339) (lf 981884785264377910) (lf 11476787339) (lf 11476787339)) (node (lf 12685090981) (lf 1117012562409111592) (lf 12685090981) (lf 12685090981)) (node (lf 68725987057693) (lf 8117414143935113560072) (lf 68725987057693) (lf 68725987057693)) (lf 1007727)) (node (node (lf 1243008891726479364) (lf 1117010366271782998) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 516151) (lf 1080966172667281466) (lf 516151) (lf 516151)) (node (lf 7986798631) (lf 990893079265738772) (lf 7986798631) (lf 7986798631)) (lf 3490079)) (node (node (lf 1319055) (lf 7600977371862391160848) (lf 1319055) (lf 1319055)) (node (lf 120410416439435) (lf 8855365009061525962828) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 8117333095634495160358) (lf 16040943823) (lf 16040943823)) (lf 3490139))) (node (node (node (lf 1089541) (lf 85766403588124) (lf 1089541) (lf 1089541)) (node (lf 15772115115) (lf 1080949679992864796) (lf 15772115115) (lf 15772115115)) (node (lf 48934106587159) (lf 1826904) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410315284664) (lf 127556637229126) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 112710479093899) (lf 109955995140131) (lf 112710479093899) (lf 112710479093899)) (node (lf 101717107859607) (lf 7600977388355065577518) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 9395404812) (lf 778327) (lf 778327)) (lf 1958079)) (node (node (lf 12416458889) (lf 7379400270195359711248) (lf 12416458889) (lf 12416458889)) (node (lf 1663171) (lf 963883575726948416) (lf 1663171) (lf 1663171)) (node (lf 66527500738601) (lf 91270471270436) (lf 66527500738601) (lf 66527500738601)) (lf 3326251)) (node (node (lf 4362346513) (lf 8855419019271705673744) (lf 4362346513) (lf 4362346513)) (node (lf 121509793849485) (lf 9298122896727891165262) (lf 121509793849485) (lf 121509793849485)) (node (lf 7718199347) (lf 8560136018197622521894) (lf 7718199347) (lf 7718199347)) (lf 3260777))) (node (node (node (lf 4765048839) (lf 1116982328255512604) (lf 4765048839) (lf 4765048839)) (node (lf 11745452199) (lf 102261024309288) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769417) (lf 6051162634893771505672) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846250203) (lf 15570141288) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892722831) (lf 131948912074816) (lf 13892722831) (lf 13892722831)) (node (lf 2039993) (lf 900819987475267638) (lf 2039993) (lf 2039993)) (node (lf 106994141370981130044981282) (lf 97865930522636) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304157634800)) (node (node (lf 14698111123) (lf 1134986279256391696) (lf 14698111123) (lf 14698111123)) (node (lf 127008023109831) (lf 1135043453861691456) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461640) (lf 6936804524210208047140) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3350935)) (node (node (lf 1315106069458231330) (lf 1080949679992406044) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1071978770998050958) (lf 1080983764853325914) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712114419) (lf 8117414162626811232298) (lf 16712114419) (lf 16712114419)) (lf 3342709))) (node (node (node (lf 9740205152082650513412) (lf 837765199141748782) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11289920815357025861650) (lf 1117002666804314152) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003407855819) (lf 738665112927502344) (lf 138003407855819) (lf 138003407855819)) (lf 139105067245789)) (node (node (lf 1204243) (lf 927853678659469379) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 1080966172667019322) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 8560280119092047478796) (lf 1876069) (lf 1876069)) (lf 3375377)) (node (node (lf 121508719730843) (lf 9297996761853464100880) (lf 121508719730843) (lf 121508719730843)) (node (lf 7047028745) (lf 8855401035659521736776) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930637) (lf 11006738468) (lf 68727060930637) (lf 68727060930637)) (lf 3244363)) (node (node (lf 127005875364007) (lf 918820090991345692) (lf 127005875364007) (lf 127005875364007)) (node (lf 7584096333) (lf 778260) (lf 7584096333) (lf 7584096333)) (node (lf 7986896951) (lf 134152364916786) (lf 7986896951) (lf 7986896951)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 107212047908880) (lf 1335429) (lf 1335429)) (node (lf 10920940896786378440712) (lf 8855355975473992138780) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16309182611) (lf 12617244732) (lf 16309182611) (lf 16309182611)) (node (lf 113643749955258445950943288) (lf 120958896275516) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13624500363) (lf 1135007172595253302) (lf 13624500363) (lf 13624500363)) (node (lf 103366442500260) (lf 1117024657037197352) (lf 103366442500260) (lf 103366442500260)) (node (lf 16980353243) (lf 9127526408) (lf 16980353243) (lf 16980353243)) (lf 115457138689183988937637950)) (node (node (lf 5838921751) (lf 1135026963804553306) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 918844280247222336) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 13556596756) (lf 16577798375) (lf 16577798375)) (lf 3260709)) (node (node (lf 1269903) (lf 8855355968876922372112) (lf 1269903) (lf 1269903)) (node (lf 8043708269824413548682) (lf 9150548943038434689100) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040714415) (lf 97867675353126) (lf 16040714415) (lf 16040714415)) (lf 3293533))) (node (node (node (lf 1409392645) (lf 89620667170844) (lf 1409392645) (lf 1409392645)) (node (lf 1548459) (lf 9298275991627431346204) (lf 1548459) (lf 1548459)) (node (lf 103367511432038939215052822) (lf 15570821224) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 120959835799626) (lf 2056315) (lf 2056315))) (node (node (lf 112710479126669) (lf 112161125400640) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651826838) (lf 837769590544482358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 6567779557548658819084) (lf 1827023) (lf 1827023)) (lf 8658067569)) (node (node (lf 12349259912) (lf 8855139796094808195088) (lf 12349259912) (lf 12349259912)) (node (lf 56630151012359) (lf 1135020364117164096) (lf 56630151012359) (lf 56630151012359)) (node (lf 66527500509225) (lf 747687705345048612) (lf 66527500509225) (lf 66527500509225)) (lf 3506479)) (node (node (lf 1319057) (lf 1116971880478933008) (lf 1319057) (lf 1319057)) (node (lf 120960038027404) (lf 1117005965339394126) (lf 120960038027404) (lf 120960038027404)) (node (lf 16443662515) (lf 127554489745446) (lf 16443662515) (lf 16443662515)) (lf 3244397))) (node (node (node (lf 11208302727) (lf 10939269160) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 112155286831144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549304248486510664) (lf 8559919828922833928200) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2072701) (lf 1099005860212736104) (lf 2072701) (lf 2072701))) (node (node (lf 13892706439) (lf 138549404860480) (lf 13892706439) (lf 13892706439)) (node (lf 32439015923739) (lf 918834385984782390) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 8117396131735627300876) (lf 1876163) (lf 1876163)) (lf 3227907)) (node (node (lf 8043618171440365453450) (lf 819734301314039824) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7896134315035445444742) (lf 918844281589432392) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 828752498637864996) (lf 1925227) (lf 1925227)) (lf 3473729)) (node (node (lf 1351813) (lf 7527055294175667142684) (lf 1351813) (lf 1351813)) (node (lf 6510207053) (lf 1117024657037197408) (lf 6510207053) (lf 6510207053)) (node (lf 2007283) (lf 127554758180906) (lf 2007283) (lf 2007283)) (lf 3506553))) (node (node (node (lf 9731907717) (lf 981880387217866798) (lf 9731907717) (lf 9731907717)) (node (lf 12550824083) (lf 1080976068271767592) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675162) (lf 6936723444023752441864) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224522429)) (node (node (lf 3422773267) (lf 112163273048140) (lf 3422773267) (lf 3422773267)) (node (lf 68723570860061) (lf 8043681238323460374586) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 11006148628) (lf 7852630117) (lf 7852630117)) (lf 3178773)) (node (node (lf 990879889489084556) (lf 963849490866372624) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13490503816) (lf 8855419050058031251528) (lf 13490503816) (lf 13490503816)) (node (lf 13429788191944845590604) (lf 1044925280483475492) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3260753)) (node (node (lf 1035923583015338118) (lf 85768349941788) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510157841) (lf 14966620196) (lf 6510157841) (lf 6510157841)) (node (lf 16712130791) (lf 7748479288848530505784) (lf 16712130791) (lf 16712130791)) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 981874338628845584) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 927827291588378652) (lf 58827831894059) (lf 58827831894059)) (node (lf 1802450) (lf 14966898758) (lf 1802450) (lf 1802450)) (node (lf 113643749955257345633878072) (lf 909830484728037436) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 42333143965709) (lf 918836589504331834) (lf 42333143965709) (lf 42333143965709)) (node (lf 134153036562596) (lf 837765192497971246) (lf 134153036562596) (lf 134153036562596)) (node (lf 16980353229) (lf 74774039166984) (lf 16980353229) (lf 16980353229)) (lf 2105567)) (node (node (lf 1499287) (lf 138549404860512) (lf 1499287) (lf 1499287)) (node (lf 11806492703664705601592) (lf 1080973869248479296) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 16375513108) (lf 16040911015) (lf 16040911015)) (lf 3375401)) (node (node (lf 1564823) (lf 8043708236831480463376) (lf 1564823) (lf 1564823)) (node (lf 1679437) (lf 1080976068271931468) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323242088) (lf 9002812839971183280166) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3440993))) (node (node (node (lf 11074084997) (lf 918823944650850332) (lf 11074084997) (lf 11074084997)) (node (lf 1548429) (lf 918834384642424872) (lf 1548429) (lf 1548429)) (node (lf 1108007568553951430) (lf 884831) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255266875) (lf 127557442535506) (lf 8255266875) (lf 8255266875))) (node (node (lf 13758472325) (lf 117658683621440) (lf 13758472325) (lf 13758472325)) (node (lf 66524816023607) (lf 918834384642506806) (lf 66524816023607) (lf 66524816023607)) (node (lf 8657838169) (lf 9002749775282748817420) (lf 8657838169) (lf 8657838169)) (lf 8658034785)) (node (node (lf 3959660571) (lf 900799095143464976) (lf 3959660571) (lf 3959660571)) (node (lf 98531217785703672605851654) (lf 119853210615872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 6936741473815424745508) (lf 136905372803303) (lf 136905372803303)) (lf 3277107)) (node (node (lf 352291) (lf 9298275985030361579536) (lf 352291) (lf 352291)) (node (lf 5302214727) (lf 9298276019115222040654) (lf 5302214727) (lf 5302214727)) (node (lf 16846315699) (lf 8560280133385698639910) (lf 16846315699) (lf 16846315699)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 113260637044776) (lf 11208417415) (lf 11208417415)) (node (lf 1974417) (lf 136347495432232) (lf 1974417) (lf 1974417)) (node (lf 104576584825608357357961242) (lf 6272631650169745866760) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68727329366109)) (node (node (lf 1140973581) (lf 963880284506996808) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124558541550600218) (lf 981884780768084022) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 108861046964236) (lf 1892547) (lf 1892547)) (lf 3318163)) (node (node (lf 51129237020685) (lf 9150404794865009737744) (lf 51129237020685) (lf 51129237020685)) (node (lf 1646665) (lf 7896134315027861192776) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 8117414159328276348964) (lf 7181262891) (lf 7181262891)) (lf 3162439)) (node (node (lf 30239724216359) (lf 9150404801462079504412) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583948873) (lf 1826879) (lf 7583948873) (lf 7583948873)) (node (lf 2040053) (lf 6936804531906789441586) (lf 2040053) (lf 2040053)) (lf 3375485))) (node (node (node (lf 1138699) (lf 1116988376039227438) (lf 1138699) (lf 1138699)) (node (lf 133603213598867) (lf 113256140750888) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555817037) (lf 747672312182259720) (lf 53332555817037) (lf 53332555817037)) (lf 1153060609606779068)) (node (node (lf 12013756563) (lf 113260637192270) (lf 12013756563) (lf 12013756563)) (node (lf 12685107357) (lf 918836585008037946) (lf 12685107357) (lf 12685107357)) (node (lf 15638241445) (lf 11140382740) (lf 15638241445) (lf 15638241445)) (lf 3326229)) (node (node (lf 270359) (lf 1134986279256588304) (lf 270359) (lf 270359)) (node (lf 99740291233317385855918146) (lf 1117002666804510792) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584210991) (lf 1044925280752042020) (lf 7584210991) (lf 7584210991)) (lf 3342675)) (node (node (lf 22542605918217) (lf 7527172387765978988572) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396644405983100600336) (lf 14966636582) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 16577880247) (lf 111063023042616) (lf 16577880247) (lf 16577880247)) (lf 10939293736))))))
set_option maxRecDepth 524288 in
private def p23649 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b763f786dc8e971fbc3a547438fde1d0a08cc7bf02311eae3df87ca8f2b1efc3ca47878f7e1e1a3a4c7bf0e911e4e3e887928edf1f443b746e98fa21ba23c2c7dd0f091dd63ee8774899f1f6c26746d18fb61b423bcc7db0ef11a5e3fa86968f531fe434b47a78fe21a5a3d2c7f70d2d1c3e3f986968e171fb434b45138f56144a267c7a5099d1c063d484ce8dc71e9c26741898e1e062236ec70b03110466380811880a31b8c028400f8dba003a36cc6d9001d1b5e36b800e8da31b4400742dd861a0b7216fc30d05bd118e256846288bf12b422f4435895e10d221bc4af086d397e1f58e5e87070ca41c1437f86520dfa205c32b0815130625584c09e1706cc7854f0986263c22776c1c51dd93b6e25a8eda9de7071c7794ec18a4a3b02752c6c71d493b5e2af8ed6872f0cbc1cb4ec38b823b0a756c32f1d59075627c81d49d470c347514eb5865e3ad274fc3271d3d3aae2598eaa8ed70c4c3b54257862e095a1e9c4b707a511ce2598472873b0cbc1ce4395865e0e521e6c4b707990f2e25b83ca87a312dc1e842b3862a0aca15bc315056d0ae618a82b885df0c4c17742e986260ba2173c31305cd07e60e281f883eb07140fa41fb838a07ea732c1c71cc91066198841883e707140f9435b865a0d6a223c4b5088d111625a8444888712d422142b1862a0ac215ac31505690a060e482808467071c119435d865a0d721acc32d06b10d56196835486af0cb41ab4399865e0e621cdc32f073510fe25a843e888312d42204f0d8b16399a23dc4b308f511de259847688eb12cc23a4479896611e2321c32d0c853bc61668f0c89d713ac7784e7f896a39fa742c3151d090abe0e282ae86f339a40fc851b06f11c863ea87209e33048477b81328e8b1f543a24f17844e0b9a78ac14902e93c4e37e87cc9e23015c03183788c87018c292835c81ab072432486430501034606a80d100593c3e26f802103ed3c3618a85fb023e0ad2785c4ab0d8e130275fc3ef1d7d3be60908ef88e131d743844ef583663bd2784c64905d13c1e28d85509e0b16242c384ec9e070c5408f82b08f3f1e7c3e9c7d50fa53c0628d854c9dff1a6c35186789dfb051c05681749df71b2c33d4ef9896a18041a584449def12d47348eed0c02111277ac4ab0d8e130475483229de70cbc2b484ec9de3137c01081f885d70c4c175472f8e9e1cba777c1b5032a05e2776c05703f1148e291851f0d613bae11382e884db07041364131836a04c2581cb2b14320bcc581467d8d9619f2774c1b702713b9e08f82b69dcb071428d81f48dc3031412641eb8a1e16ac15284cf03d61b843d442ed86260bb2771c3130c920bb2770c55b0abe38ea76fc5950b2213b276ec1bf01020892373c7270dcd2e9e35186990c652e6e5cd8ba709022e7a76dc121088539ce194855f1ce63b5a76cc18b032a04ca76bc1bf010a089276ace7902191bf63cc86fc9da7168c2d086b08dff1d3c37f4ed189b6137432a4e698a4a39a2767c6bb06411cf611e873c9d9b02040184e9989ee3a62765c4f90ab606fc04081d504461c9c3884ec98b5203c4086826d1d8f1cec37b4ec59d6e1b2435846298c4618a4358473b8fb61cea729c1b7019e03b209dc13b09f613e4729413b9ade13dc6b84137826e063409d4ec382061062752c30b1d493b061568e6884fb00b4093827d05690e5e04683969d7f0fec1f1898e9d7b1d44398c7ef0e613aee0c881a301d93ae63ce87058fc61c1275bc6450c8613b20fbc1c503ed3ad604683989cd307147344eb389fa189c2a6449d8c8e127433f4eb182821182757c57f03be09321e7c4b701b20f3a756c08d07353aae325841308ed3aa63ac87a18f461e82753c30f057a3a960d983249d4719040a182dc9d430c4c328867d8b0e1ac20bec5d90cf905ee0bd818b02f93a562678e950aed074e27a81d29d3f144402783408dcb1c4c3ee86e48c6b192435846318c6a1a6c3184e9d8d9619e274dc7b70e2900c601883ad01c2028a74cc6610aed3a5e2678e958f661f6c3d24e938cbe17320e7c1bb039d07560dd803903a93a462ac85729d1f06ec0ea4e8d8ab615ca745c66109853a260da81348f6f1f443db4e878cc2173236dc6db0f961732742c60502560ad2741c0f3021d3a0627d81d49cff181409584429cfb06b40c484c10e161fbc3cd4e7b821e39e638b86fb8f7e1bea386c1890f1a1f8c3864e7781460f9c2b945798c4218943584575865e39da157c51b055e017c0fc44c38af2130c2ba4e778ad2025c1cc476d847a33a23b5c65105d11a0e263853a879f165c1e746818d021a64341471d896e0f3a370c6e10e391d7e3ed876a8da71b4c3af47278fb61c9a3b0c7610ed9001e00380030ab6088a73ac12103491eb62ad85591ba51df636d877c8dab1b543d6473f8db61cfa3b0c6d50ec139ce1c086df8dbe1cb2738c5771cdf1dac3ed87b28ee308fc6ad473d8476336236fc6df0ee11ca639e87d10e511bce3e286f29cdb0494094802c824f049c091802c9cd7047408d802c9cd3018c0fc4e6789660e141e7432386160c8a732c08f04a208ca731c36b1c3107460dd81d09cc32d5c1fd89809cbf0fd41ef8b8c9cbb2df41f889889cb70fa41f683d5134131661f583ef07b22d8a626ce5b189a00c401a8ca4989b396c62c80391899396e01980370076313a72cc1b30641) (q (ReplayFast.packedGroup 6 0xc5c80bc569012e08ca80ac04b1f95404e2ad84cea01340245fd50118abe0e02807c0f10efa1f7678987dc8efb13cc80747658efa1d9273cc0f11cf1403e2d48ffca01b003c38c4fa39f46396c5b183db130d402e18a83170a4a018c0fd5009862a0c5c77250078a9618aa7b8c01b018539de38887190e2a1d7c37587b71cee0e020b4cf7102d14016283833aa0071194756500180b20d6a7ffc0850abe0e0a7fec60f0b953fee18983151ff3040c2e082809fef08fc14f4ff58f6e15c27f9c003000a0894394826e9fe31ce43d447418b5203c43a082bf021a3c4c2e54fef8102029a7f6c2d31fd7156c76e46e98dd21c5273cc10d1cf2074a7f4c5af01f210227f3c03b03811d0613687410dfa04327f2c10d0df61c5c7474fe389f616a43e7c5cb0f9e3f8638d8e8e9fbf067c0c881329fbb0b3c09a4fdb862a0c5c7ecc05703e53f5e186863b0e153e5e0c781971f2d260e7eb898316c60f9c4c3498387f60f8c4c14fd793122d941f28b7c8b7716fc2dd466d8c7619b213dc27b020a16d414d4fd5807607327e9c09f035205aa7e8c19508f53f3e09081329f9b024404383b49f9701bc7e4c6e503a13a0635c8e809f8f01dc039802c9e2f3c5c1924fc5827e18ec16e45f38be6045c1554fc3891e05aa7e0c127005a09cc15a4bbb97760fd41f18b669d7306b40a084831d721302658c5ed05552f3620d847a978705840b18cb094072f0c501844b16f212045c34a039406123c5b94bc3889e11245e1848117993efe09584469f7b17ac30c4fbb828a05d207ec10101fa0692516c48b091a11fc5164fb9881a10fa7dbc14905fa05d24d2cfb7136e0f5c4d24fb787e20f6c5db4fb58d7618e42428f5a9f67052417640bd894202f41dd4bbb97060f745dd4fb19f622f5c4dd83e517753ec67d883fb07ce2eda7d8c9b707c626927d7c59701b20f4278fc0d31e3d3eb61fd8b7e9f570b7c7d4c74d0ea53bde0d98ef69f4f190479d4fa59f4a26dc5db83e116fd3e967d289a507ba262a7d2c3f707ca2d9a7d1c3d707e20fa44c14fa19f4226dc4dd83ef13313e867d083f107f62e927d0cbd707e62e822aac3850761154e2a984d10aa93e7e20684429f3b105420f4f9b894203047ccc14502ed3e5e06081749f2b04ac2224f9382421112740c4c11d0219aa7c8c40d0d4611da7c7c331065e11d27a8c14902f102be2508195023a046c7908f51015d3e2e1c28f8a9f1b053c0d24f8b8d321a747c4c4791f0f065c38e4f459e8a05aa7c2c1210fe93e0e186874b0dba0b74089826305693e0637e872c9eff194411782ec9ecb0c4c7b24f7d991e36b40ff8d5e9e4f191c7934f7b8e9e050431c8189085e117a7bccdb103fe358a7bbc11f02693dd61a283749ee70c8c0b58f718e0e1d627b7c4ff0aa13d7e09f8f5e9edb05140a3802c9ebf0bdc7af4f6b836a3b640ba4f698d361a8c33f46ed8dda1ef27b3c5fd0d613d9632682eb0b7716ec35847138daa1c4a7b1c65105d93d8620684770d46110a797c2f91e5d1e7617b879c9ebf18ec16f4e75896a39d27aec6bb1eb70c8c7acc66d1eaf1efc3a94f559e1a0e1406b80d308ea10540164f53881a3b6a7a8c0bd02ed3d3e36a87b49e9b049c15b4f4b8ca611ea7a4c40d08f510de2f98117086d1e7631d813f061a123c35c81ad09561e6c3ce874b0e0a1efc16f82dd02d205ac336866b0fe202042ad85a901e2027c2b987b30e4e1cec267822304da17c42c1870a9e8f047c15a4f458e121faa7a1c09b1e83127c1dd4f3f8ba619e279ec47d1dd93cee0a184609e73063c79bc19d02653cd602b81f69e67146c0fb4f319e2e0c8a797c6bb06453cb6292835a9e5705042448f298c721182773c49f1dcd3c9e1c284789ca701ec7294f2589f23c8e0ea8e9b0aed3c860da81769e3f0e2404c4f1d870a0f3a78dc1ab1e331b141914f178dea1d6277bc6c706450ee61be83b89d733ae40b54eed847e0eea775c4fd0aa13b9e05c83ba80ab015403e4ecf8b0a0932764c51b1dd93ac631c845e9d4f043c00580a69d27067409c4e818f7e1e7202ac05300aa069273ec1890f4939ce2c583d09cb311f421347f9836a04ca057c0af00591fde2c585a48feb0d1422247f38d72123c26047f18cd613dc336427d862a09f23f7c4ab1cf90de60e283788fdb071478c47e3862a3b9a0f5c1bd03d507060e08ec88fc3071477b47dd806604323edc4f71d251f561898f168cfb191433e47d1810a39ca370c3110dc11f2e18b8eea8f8b0c2c76747a3895a3ac23ccc03b1d011e3e27d8e8e83a706ec0e946c98d8e3a9a0bec6c902f909a60e08268839b06ec0e6432586160c92110c1bf044108960df8224844706fc111433b864e0cea1a0c32706810aae18782aa849b0c44126424b8622092a1c0c32907010aa618782a884df0704137426b838209aa3aec30b1cb10c861858320863f0c2c18f431d86160c72204c32b08110cf6193833c867f0c9c19f4343864e0d0a202c32b0809101e195840688bb12b422e4461895a11823adc75d0eb51ce63ae873883131e8c0c447078f461c1a3a7c7a30f1d1bd63d186f48e371d3c38d46ed8e9e1bb2007c799001d1e5e3cc87968f131e643c446eb8f321baa3e1c7c50f851cd63e287348e471f1439147818faa1e023b4c7d50ed11efe3f187e08f1b1f8c3c6474d8fc61d32385c7ef0e15) (ReplayFast.packedGroup 6 0xcc4196843e8b83072419885c109d909d613a82b4a18709d47a350c189f2074285fc5c108451a1e73684448c3f103c76d461b8c3e1a1c30d46d9881e10fa08cc1190db142f606d81a4a17706b449650b988f606542234ab389420eea4a9c95307ae2552557caaf15620f6c5594aaf87ca0fc455750b78c763a0285ac2711d0942ce09582b894e70fc453950b185020a6a3aec48f05f21d72857c195057142b61ef8b3080e300d403850ab8bce140a854c12b056d3fd67fa8714800f1ecc3de87270e36001c0e850a783561f1617c87c4a14b1e343a950a389423c822f1c6a50d3a178a562c2c11589290e52e82bf148542864a58943213f0f8c4a4405f80be07e284ad0951add4276208802ca13735a41b68c66a133018c0fb4b3396660f745a249a3934626d41eb89969e172ccc1f28b449d53402c30e40338066319a3aecf0b1d521d72054c0fd083102960548003014941161b9805920893ad61d78eb4a12f359c1d38cb8a12b0eb465c509380b20d62848c0f104dd423e0a28104983713e460d502b8b5e40aa76ac0391da909f6273827c986f13cc61b507b835e41ea3e6c4f70f9939e601d8e789f8706b47e140af831a02ba83fc3f720fd41b6241906ca11b00ec0e8440986261022741c0371d053abe1888eae9f8b0bdc7e24f2f83563cba793c49b1e4d1e660dd87988ebb1b1c3ae508b819e39ca844d089211622b41798850a1170bd417c8834a113226446b82f7106d29ce53983e514e9421e040855b04454216232839a9f2b18147ca50838a2a145c358499f8932267a5b0c2271e59267e206899e86af0d5c5ba898507ca2d824c1d0831305267e0a5847686af0d5c1fb83e117610d5e4d683dd133d0186030835686cb325c1b28e2ca107420c84283e107f22ed2842d08313420f7c4da508387ee0fd41ee89a29cb7396c841899507c22e32841c3f707ba263a840d08107ee0fd41f48996a10342044da83eb132942061fc83ed173d41fe1f883fb16b141f659883e1163941ee18e8ebd0dc141a62259068a0f312ac2578bc6a0ef163c27650758d4a1c72839c09508da0e6a838c69d0d4a19e27c6c4b31f1941be2ef8630a0db0504835c1ad02d541a635f8fbca0cf16a4136506388563fa2288c5b50831066e0d0819302662fc40d084b5032612cc0cd8c2b0b6a10642888bf7052604d2288c0ef09d713d401d8fe483372fc45ff80f303362fdc27580f300763b5462044eb97fe015c5f584eb0a22418a830c03b1cf6074275cc6bf1d7141662448a268a231444199906089d700f45f5419b8386100c0d0819b0d5200fc02b829505260a3460c82b5181a041427581f30b5e00b4114823d180e2fac82c8c408a2312d425b8510a0cb00f4831c0eb00f941862948374a0bf1064211505d807604327e5c0491f95404e0df84f12025416e1df804ea0b30b4c823505783661b1c1928ea91e15141e25a84b70a12141c288cbff0c86307a1cbc7d30e1d0cfe1d78396809f013c288833ea0ab1e7c30e505389c61062828c4b3096e413e04b85690739413611f8176a09712d42598ec29e273c4c2e64b5f96da0f945af50498342064c099499d896a12dc82489ab13220f5c4ce5049896a12dc82483e507e22e22824c4b5096e2eac1ed8b94a0771b1418f4fc99eae19aa038cfc900e13ff6226844f150d3b0e1988ec29eb701641ab4f2d8ca605541764ec78d7618e47ad463580c63cb2205c6cd0c651026365863486733b1c13741e989e63ff208ac51b207501462678081037e1c9c76e822306561de4368840b0812045406581e906723a8c3a68050a08f09bc3948fea9cef0e9c04185591ced411628c83588c571b3431590438d4e1692228c60f08a13a0e0ae8e82a08339ec747503f8c1e14e281ec56907351f36743815d0f9a1bf4741503b855a07e276aced503a9178e2f1867a9f7f18147df503986aa0d7402c837a9ce3020c2ac83a71ce20e0281bc22d02a20b9a815c0f904de40ac747503580760b4c07882250e561c9c39f871104de131474750339d1e03c476a502f97e62f8c5f6803b205e40c674784f9187940be6048bed01e240b601d8ed4a0571cec388501d9e5e1b743a84f7383563dca80ac00b04dd402e3ad87d8a0070ebc80146198d8218643ec875b064930c6360832495730c4c18a89dd157e0bcc55c4be397c62fcc11e8be697c70da45f184fb18860a1c6078bed03fa00ec6188ed51fa9402626e84d50aa1312e00a8023018530c60778c4a97c73fec1b48be7184e2fb401d8c311d7607440ff8be29d7703cc76a4be381d62f8a618cc3d186208fc60a4c3180763fec6138313062a3a3c38887190e2e1c5439386fd0f561edc7438c430b6e0a0400a80231d0605640b080c318620e7c1d78c211d3608e46014e9b8ab615dc17b8ed69d0f169c7434c378c22172a60dc1cf17f73a6c2b94369a0122fec80e8c3717f6402c60d8ebb09ea08341b49014a05302142af901f877e0e02804cebb203e2fea7f9c0b904c130de8048c369fb70b4c7f94f4f89e2141c1b1859d0a763d3c2b94ebb9d762fca3b0c76107013aee80486af0d4208f42d28bfb1fb60c5c75d8260a04f03cc086502585a6300a625c0f306260c547fd82810b6e312a811c0dd01854086040808318064064610501f806a4072051c081014540767ed8be2a03700d47e550198626))) (q (ReplayFast.packedGroup 6 0x1ac281ec097207945a62a2853f09d9459e3008444a2cb136c26985508f9f13ec3e751638b7a16e435851618a3607e28afc5b30b621ac2885c1af0d82442c192515d8a9616928adc06702653b3e0668ece8bef17dc2fa84eca2b30b3c2a942cd859a1f8a8abc5f922ab0d143fa819d07a1454e2a5840aa2a30d147d74025804a0e6a8a7c5f90889453629086b0a297071412b4511884e144420f4ff1835e0c8a374c6e91fdd139e25883110b0a3fc4126427b89ce09ea798c1af1e62039213dc4e904f600b28a4c05d0795451e03e805300b20f428a2c35500bb0d6c02e871ca287016403e4ea99d520c9289ac6990d4618ba87cc5410a8e3ada878c5e50d01439e18286808337151429f8eb68223047c15c410b833630ea002c111000a042a806c51906e6153a59bc1bb03fe012480681cc93870bd44e14aeb9492271c1798a5493e327c457582f7166d43664e28a6105ee291a51ac2f51469279e4f390f0a1872e0458e82f9140d42a6352869d060a436262ccc591c0d3a1e27b8e868f9b00dc3e65099845a44d27c7c6bf21f13dee35e90e684eb17fc13a46d98bfa1b627aac5ff2185187e2fe861e99c318148544b2b8a4a426256cc4ad1ef52b467c78f54957f179414f4a3f947e2b4455f8b2a95a30af41618ad8957f0b0455f4a3d947a2b4416082c31579299e5e58a6695a32b4415e8b20874b0e941d683a319c1450670483ad19a944ee35f84c09bff0e8c6ff4e5f842e2ca639087549497292c4e44b0196522c041798a169497292c1798a56874b33a41d28e3a87ab44ec72f83d507ba2e3a170c09305c203fc0ab513f825a069289ec3451f2944ee72f83d5173d44e61f58a9087ab397c1f483d51769324602b8c90a26f02542388156a26b054488451339b52356c1008e18a26339441008dbaa25f33dc67f82011a3533c66658cbf040233c2896ccc7197208046735011860a3bea6dfd01115c70af41618ae299172ce42268b4695ff0bcc57f4c6b98d6322c10681ff1b7d147e28f81f4a257089c884511d919a3b361f788b6947b295453782bf147937262ac855b1b9128fe53c8a57057e28fa651c0f11da9320e7658c828dcf3b34373908698fb31f46e08d7f03fe328a63ecc7d18de080463f4c7d841a31f2808cb4705822b0a520ca5b14820afc5494e57836606b44e24ca1a23a2d6263dc085202131ae63d8c6b040232826beccbd03fe332262bcc510402315a69accbd040e32d2645cd7d040e34ca372c6e5039931f669b82071afd31d63d5872a98c713d472b420f841e31d46368c5d040a318a63acc75041607f463e4c7598ea322a107d12b041e080c1048d34a25744ac69582071aa944ae10681ff1b4944a627a84f91c9d324628f81f698eb080463a4c859ada34bc1038c6698e732141008c7298cb44a46488c65040231da894d1291ac2081c696512983fe08346d750ad963a2c6c5904ffd85e642b2599cb3316ad23e67fe83e907ea23e27fec8f507d62462533ca6f14d6112c5334bcb9ffa2f2a893ca6d14ca0f8c5354b6587ae2d92892ca6314da0fbc5354ba58a6e14d45d24d919b22081c1068d269b2335140ff8d90a24732341b78e1898b700ec62d51219c62013c6dc50ad827e3dca62cc3631bf9186e360861b06492cce62c8b7c96332ccc58e8b19163d2cce59983f52159447e3628324a23b0f8c5a8511b8bda0aa258cc3e3163144663e1859e81db06340ce80ec886b17ac21a4b11865a0dda4f3cb1105ea0be44f34b1196220bcc519511781720ed2875c10308453e7e7cf84a697772eec5eb8bb707be2dfa58ac14f21d527ae58a82f505f227aa58aca3705e62c52858d0b1053d431e30f90c6a22b24ac4bf5113832a067404c8e6a8d5b1abc3568563046643dc04781a48cf3125c33c5111892226524b1c3e51631186e805861a8e9b1d347e2492b925624b417b8962a1f31b0487c510f807a030a495c2f505f224aa886c3db1769442e8058fbca2130bec17649f5890227d22f1d10912f5175635285d50bc63c12884c3ef12e5441e7d18e5b130142c617d90b0a20b0c0c14f45e3860a178a881c3fb07e22ca2880c3dd134d417e24a905ea0fb41f44bc50cb8d4e432c83b50ff802e00940614f7180223dc279fc6a50d3a3cfa87ec30302e942e635286a7217143ee38981cea1f31ad45a450c18072430287bc09321b943d601d8d18a1e71b0419050f193ee2bb417b8b4893c70bd44f14b0b85e62c2a877c2f513c143b628e835ca1d7105423d50e9819e0f32873c6bf0d822d1286ec56304652d0e5a689f905ee2bba553c9fd09062d0a2eac3050baa3bea343d0c50d0d23ae2db90dc91cb23ac4728aa70896237a475c8eb12392a9e22788e49223113c2258aa691d7244422488ea91cb242c22688e4a1cb0bac1194b1b889e112c58d50e3892212245cc50718bc241c21ccc561073129ce04480870349250e539894307ae2502870c94907ba250a5e5ca9308922a225b7cb6f179611245c14b6f889e112c5b750df8896045c3f750dd8b82108a84ec3312139436e46488b907ae22f2586c63916191fbe24181410fdd43662f2867aa07340e41ba50078d3a1a9c80350d78a2a153a861c2c9218543567eb8750a1a712840bd50d1838a072415950cf8f1a1e9a866c5150a99432e1a286d8a0ef164c83b50c984f20baa863c4ed218b) (q (ReplayFast.packedGroup 6 0x1ac42358c3297cb164c1a783d087fb0ff461c4bb5875e3ab256fd15f0b6a2f922fec3d1069e1c741c68385065e010425484ab15be2ed427685fd17cb16c40cf8442976b12ac47a4adf865e16d447a84ec88f711ec61f47978d4e1e5c21f45fd8c961ac438e85fd071a13b223dc3a3184507ee34e869b22a9074626e84e1069e23e2020c42308f607ec02084af09560cc40e8840d1212104c83b83cb081f119421341d1866211ec20781fb03a2010425784ab068a0d1c484841320ee13b41c6871d031e067461c837322b62f9255ac3451f0a1a9c1e5414f829e00b24d5c2cf026d1dce1f98bb48a730b3c317447b896212ac2578bab03f610342114393881a1b647dc84410d4618040ca8e6d09da0e4c23d440f896212ac29c8b630f9e1dcc28c840e8ee712ac258853916c6424c8ba453983f61dcc206853891f341dc1e583d1071a06743c9d16709d91dd62c590d68a7307ec25784ab16da14e41c28775081e1dee28c900122e91dd625784ab0ef514e625784ab0a722db23b9c1fb095e12ac3c98b6d0ee60e1429cc53917291dce25784ab0f262db40fd80410ee611ec0cb87750e391dce0fd8473095e12ac3c98b6d0d4a1c7406789ab07da1dca3d7c195033a41d423d47978d4a0f147e884428f270484207843f069e010422185f90aa10cee0cb83c708f507ee02084b1095a12bc25581fb17822ec421f833b069e2dd447c87970f5e110c067869b0bf226b41fc879291f307ec3ca47af895612b40fd84af178212c45d8843f06762dd41a78913122a010438e879708861a6c2fe85f909da0e1c5cc83eb0f271e4c5e74797895a12ac2578121178110fe220843f033a1a9c1e84795895a12ac2578bc10d4e3b6a190cf590641009601284ec8f2715442d2440f83a230e20fdc4b1095a12bc2558bc1176207ec5ba879306a2103c06780d3078e26b41f68b990f2a02fc1da4795895612b448984af213a2f02207c4ad095607ec5ba840f17320fac1f68bcf04be26b2207c4b1095a12ac5d887950e3a12bc5e08793069e244c1988041070e103c2764795895a12ac2578bc1122612c45d8833100821e523c9c4ab095a07ec5ba891309622ec42578bc1066201043c983d10f2b103c83b4793895612b448984b1176212bc5e08041033a033c8b38445135a1a9c2fe83ed079613b41c38b9883f712ac256891309622ec42578bc10662010419d8f951f5e2b7c55a90cb07a2067406b916703f62a2c0ef8bfc8f0f459c3fa86a70bfa0f2c3c1c38709d91dfe0ce84468ef70f2c874858b13560fe45e2447388e611d43528f868eef05547a54775895e12ac48484b1175612b45e0890b0d4a162c83b8bc508260fac2398773892a2e52327d0b90795192e325864f09d91d8e2c5871c8a730fac1f68bc50993097c4d5449393560fcc5e24453819e0f42228c6a7078a111a203c8f911c5101628b85fd09d9100628c855087ff093c59543fd86c60dac62441d1987e1674616836b188a183c27983fd0f0e1e145f787af0f92074429c877d17ea13246058c37050a30421bfc7850f910cee25884ad095e12ac5e0834517610746279803b07fa1e0c3c587850da61c6c3e4900522e207443be8c1d182208048b941738d9a1692070c58b228d01062698c4501c20cec61f83ad07462fa46119003185210143bf871b008230e427f8bf50f322fba020cc4501c20cec61f83ad17d2134c1d18c23200630a41cf808d080a1de43e381730ef61dd420384b1095614a42ce850308020104811433b81c2311420384b1095630fc19d837f0ee61ecc1ff8451075e114a228c37f0f8e1ecc37b845108a7308c2ac823f1d32305a228c0dd09a602348018c2902e645dc061437f89a61d7c3bc837f1846400c228433b86762fa2228c40518510ff625784ab08a10cee61f8c45080e12c425784ab067630e42ce83fd0eee1e1c2288c2c867713fc5fa81d5185a101c25784ab0e321e2422940e1988a30cc7c68c39187e0ea46028be907761e5c61f84070752197c27784b1095615dc26380e10f2a0ffa070c3a9096212bc25580e117ca2d5c1b98c1d0676124c3c98762980b31146198c3f0752197c2778239180a156c2bb87978f761e5c2494f8d988a3e348bdcc3322f30ea461f4f8d9866101c61f84b1095616741fe87958eee1e542494407880e3a1e61c836b185903a601e8ead078e023423681a501d2030a203c35f09b2135c26984d117c230fc203839f075a0ea41d18be91866308c04690031d6a3ab461484050ef21f1c0b98c2d06da0d845f28c1d007a0f1c02c9001018600b473680e91f1905ce0b98e87182d45de017902717dd10162d384ad095e10123e7cc1d06c230b2249c4ad0956124a203c4ff17ea1f3c6148bef080e1dfc38d8798a2eb2f941b68c2ca2e7302c7608bfc9e47023401647cf97de13fc5fa8799187e12b425587190f9e1e5c2498c328f9f13fc5fa803b187e30b426984ef0e221c6438b87150ebe1bac3d587b706fe308c8018be91e46198460b91730f9e184c76a8c1101e20a0c6055173987e13bc265857307f2028c11b8c049e4717342658f228927197c249437f896212b42ac837ea00b12c42579004a2e3082c8464407895a12bc0798406a2df17e476d510780e63ba21c1c55907053e8e01f805700f92d468838fa316ae0f945a8516da02e1c728b5c3150bf6) (ReplayFast.packedGroup 6 0x13462180f717e6073460a823f17ce30f40ea871109f208dc601855b007240841b481bd06260c546048ff90322309c19585a7166e0142006c55b05ae0b642d482a104da003400480f503d609a405081ab0589028605081af13b501360e68c15046e300c61e855b047e2f9c81080f717e607543888727044a1c543db87170e921cec1b48ecb048a091c27c8039060a06f45f08309062a0a2c1488c0917da303c16b82d901e207f4150826d099a16ac368804d04d2056c830426983121d643d28269158e3c642b842698d761ad416341cd81ee2fcc1898317039a300c80b8239184230f45f383a703aa408438c86eb014e2fb20e6c0f717e60da4189831504d20b4c6048ff917c6309c01c826b18860a1c6078bed03fa3aec0e6426b81ee09a41698c0917c62fcc01c831506263fe4613878f17da1c6437e8e8284d309a407b8bf304d600e4817426b81ee40c45f942698e2209a439380f71dba40ba134c55b187906661008e7883230c4c18a8ff9184e03cc5f640f788ea30240c88be106d20c4c18483150332303c150823d17ce08ec11a8493182a30f46018ab71fda0c6418d8247048a1cac39f826904d603dc07a85ad0b5639f20ccc47518122fb40788293188616a423a8c09046a08f42498c3d1806411c5f3419188f606441428c08832308ec60a8bed062606440cc8317047a124c2238be688f711ec23a8c09092708ec11a9025182911d65f18c3d08ea0a2460a447b981e0c4c18a8317153a2a7c15e8a38814f00dc0ae80a688ef13e45fd90c088eb0c4c18a8ff9051a309c62187cd17d911ce17b8ae8888f05d40ae89d4887b142429d44078ab615da1f5c3fb14fd0e4e24781ad1d010d56334868f0b3d0d2e2ee85cf09d9061e148813483070a2c74241538a320d52020c187008212c425784ab175610f42038a1f0726111c1a58153208a12c425684ab1762240447f864b095e2eac34881830d1610342e18edb0bf22edc76c847708fa125c09b8bb905760fac5984153887a061c25884ad09562ec448088ff095e2eac1c984470696192c1a6840d06f63b6c03d80790d361a9c4d0814f08ee12545c685a50ee5053e0a9814e88a300f47914447895612c40c38446872712c425581870726111e2238b62872712ac0c384b1087a240447f84af175612b45d8837700f20e4a223c18722ea3a1c82287ce880f061c25884ad09562ec424c8406887f04843fc4407830e12c425584070776030425884ab030e101e8bd8b8c8677103423a41fb9e8a19aa0c3c1870d360cec7a981fa878b28bc1fc8934867707ec0c38407095e12ac5ca917b087a12bc2558909121607ec1e281870d3a1a64020841b06760e34276843f0ef62db221fc1870d3a12bc255834707a20dd40678541092510f62f38040880f12547c543eb85f20ff20fdc4ab095a061c1f581fb16ea111c48984af1782182434d8f93069e431c8b28e8683f712b425584af03f62f021f5c187080e0f1434e84ad095624544898bd10d9a455c5e78b75088e0fac1fc8b99135a033c5f287830e39101e25684af09562f021fec66b1eae43ca1e2c5d700810cee1e5833b0e3907463bf83d0830f01040c381d10b6a16c41e283fd0f5e110a1fec0410b6a12a43ca8ade878b01040e885b5030e12a456f83c5087d0f2611c8f2c83a30ff41e48187008212ac0e884fd088e101c23d8f75092a2d5a203c04103a213f43fb844709b2134c26883fd0792061c25484ab08ca11b42358385087e1e5c19d834509922d5c5be86ab087a0fcc0d281b7130d07460c383fd08a20f2425484ab03a2103424a843f068a101a228c331065e0cb432741d1a0ee074447c864b09da0e3438e81a3180a1ac21fec3c9030e010425684a909562454489841b087e0d141a78b751d0e111c83b84ed07fa17e48b243fd888606740cf871d0aca1ac21e4c187008212b425484ab07922454489845107fa0d141a783c516ea2b7c22384ed070e11ca223c44700810ff60c3804107fa16d421f43fd830e0f2425684ab07fa1144489891520ee0f440ce80cf135a16cc5ba83ed17320e1c3c945b3895a12ac1e489151226061c1fe907707a206743c38473a2f62e621fec041095a12ac27e83fd06ea2dd2228c3c9095a12ac23d83b117310f260c383c9081a11ca223c4fd1d0d0f260c3838508a2065c1e48f91088d11461c2838d030e01042558be508a21a8c35285b307a20d142648407880e097c5fe44c9865e010425584ed09fa2fa42fe4451870a061c02084ab081a11dc0ca845107a20d1426484fd22f617f67438b568993061c8bd85fc830f061c25584af095a2f042aa84ab095e061c8bd8b94830f12ac25784ad1782125c24c8bc9144e061c17c8b38830f010425584af095a2f0424b84990cce289c24a8b95179211f42e18691030e1a2c33587e90e0e3f4c2644667895e12ac2568bc1092a2e5424b8bc9008211f4484890b0b861a443458bc50ade199c3f387c308f60e34543869520f2173c2ee85f720ee2fa234ac6950d1614cc2cf4c1d82aa194c1754c178fd61d6c191477b8f9e1dec7434c1189fa1692605d00b0c2d301635184390675111e06781a3033a12a43588447065a0d3c1e38345008212ac5fe864b09fa11ec2d2908116ad111e223846f07952ff647a88e307da20825fac7b31d192fbe4a483f315212fa6254917917c2)))) (q (q (ReplayFast.packedGroup 6 0x170c36287a510de18ec464832c91ab1fac3ad8f2e9193123c43c43b389120b1a17fc1c9038e0bfc1d9489d860a232443e88710392070c0e38f0904c2227412048c991920982468c0c104d5232618388c58386071c460c0b5048122f60e181c70ade09040608874917307240e1829a8f4b05543d248b5870a3e2244ec6c5013602e412c887510f220c4437848d1ff9226e44184c91065221e2c8825690f725344a2844b129121ce103820d1a611fa65c08a0709122dd22c6c6350fd21f8a136c58d04d9212e3cc803b1cf5205e35d8fc9063d0d9640b83649073129c2884829807a0902411c855102601b444e481d901620b4036883a902f0db41b08c948fdf24c41fb8a148f5f06b40d581a912f11e960e481c70ca60bba386c1ab0352205235cc3f1101915ee45b83f1102910b647d83f110550f4e185814120390cc635c84c0865f19241808efa865b3f2479742fd85f609c414b41cd85fa3d4205bc0c10f5d006600c80b713d2073419888e4839b0cbc196837506620732197c32d085a205c2bd89e9065e1fbc41183d3103a27a419784af08fa23dc386891d10f617ac0628a9d1202127c25084950b0a248442589150d6a18e40d48ad90f49208e4f4832f08fa06bc41188f7153a240424f84a1092a031c490884b08662452411c9e9065e20762258a9d07ca24123f7c9e90fde0cba40bc57b13d20cbc1968a9d06ea152c53d89a50896208a3f7c823089620a22fdc2f907550cbe485832f11fa17ec1ee88de81f316bc07c4777836a05d43a0c19502691ca61b58e2e8e1b0c2c18883d310f517ee19788fd162201ec1f2881c86630cc42ef8422865f0cb419785fb21d220722fdc3fb153a24322bdc07b162105a60b48ff088670c2c56c841d8eb23cba163c6390d7619aa144cfa91f8900ae2fd82b280330cc471e832f1c6a00ac00c8295051a38546f485af01f208d46ea40199c9200641978e35065a38b41638e47083a10cc1df8e708033392401582c7051e0a2420e8e031a3237a400c80370e8103e607c82d304de1ca476b44339c8e198470a441d89ee391a1d9c14905cd0b363938bf4858f00ac11e8ce2805735a487a8d1900560cc471e80f31fc902de198841e805713e472340278a9641ba010c6a30cf5006616680b711b200ac010802700320cbc219841d07660b1a219c32d065e43a220ec39f21b50b361e98261016e236401080190056009c16682c7065e0ece24f83b0859b205c54e83db117902de45c841d11a223241668839065e2a7445e83e5102e02dc25083b2885b152c1ba441d91921074196832f07c62a1a20ec3fb102d0b36464842d059a235435a8a3507a621cc188832f066212ac0d6848f083a13043cd87a10f4a3f5c3bb442d87a621cc196832f0af616141e588bc883b112c4f488c0859b2a7c1e988730622232425586b9035a123c44d88c1083a23140a08639059a289c56c88b50fde22f42c287a5085a10cc386845e8fdf0cb419790e906ea205c2a583fb11a10b3644d88c107a621cc18887ef022e221c2fd8f0f05992a7e1e98873065a0cbc06280cd150e205a20ec8b9066212542ef841c91730cb445c90db153e422c46848b9919222e41f88816953f22e4196832f07e643a440b4a9d865a0cbc4a94a87a1d222f21e9c25907a52a0669a820d1af929ee1f883db120128e604f84b0946b0cb419885ed0bd6221c7df88c087a7096c1e94a278662113c22488d522de23024f4c32d066227560908440913717e486243d387a622f446883e7102d0f4e2cb83d28eef226c31c877711890f4e196832f01b20f4a4a9c58b079524ee0da8178905f20bc53a48f9a12e35ba435c015002605bc0ab48598eba271a417c9c90eba29ea3f4c5210c0a40023e7c0950739109623784248f9b29cc85e47af860605ea3cbcb430f2e27a417c8b128f2f0bcc51a479595020f9454847938822107a319c6a70d3a18ca2eec0d30bb91e3e8948d6f09e235b23c3cd770c2235ea3c1c41108451dfe09284428ef70eb466342a18542339a3b9c35d09b60e723a4c4cb04dd1d1e23284a68e7f183c6dd472b894e11942114695962a129a348c3db16611a2e1ed8a7e8ccf2abc4a9465d9aaa183c6ac464f927a0afc49d45fd85a6405411245dd87221c722dac58b21d916ce11382568b631d3c3d145ad8c0a42ca07bc0f70c8516ae11a82568a77006c009807c8a1315142fb44dfa02e08dc17544d7833a063c03c8132899b17ec16644c985e63c6a258c13f05ee05aa1a8c58b06a20f4224bc4b51ecd124e2dd828088f7109c842842288eb0bec5b044478ab20e8c2bb43ab8d7605042448f7286570bcc78d813f1f550c6e35f90de86331934864431785863a92184c7230e8d0b1e45c88b700590b161d583a919d10a861d68e4e84db1a9c64882b684d7071c0e1824084d313d470341eb875a338a0f2c4db09a615320e6c4df09ae15320dec4e109b215320c8c1c7229503de73f8e6881433e545958ce080a309cc158404d9eda05d2006c31506120da45f081bd01ee2fcc0e68c15046e08fc181830518062f9c61e90210072156c0ea8ecb0e221c6412387270e7608940268c4300a200345f680f120ce0a940f281df001e20bc42c886b02b60c7432e90d4801b156c0ea87110e4e089438a87b70e2e1d2438c86eb0e763b2c122824709f200e40fe800c80a3) (q (ReplayFast.packedGroup 6 0x182c1308241016a4224436886910aa217441683a10e1121b6001824304c2070c0e38241016a4224075886d0746422447d889f11ea20fc247870890db21e4649460b8c1623ec12f882b10a70fc448f460b8292003c12f885308b6070c0e386bb0482026c87f815910da0bd43e287590ea21d4c37a87bf0c1623d443e83a30cd9182e31d82f50d7606cc43b866d0cd6182c77a486d90da229a429c80d04d721741f8886282cf1d3c79d400f8292003c1358167123e0bd4453442d91f60bd444f416784d642240e181c710a6097c4688241085a0bd40b348538006090c13088c52111203e43482f510a915ee397889684d715ec844400f801e09ac41b857b918e070c0e38241018202d42bd426b801e203c428891f04d6030405a842c901f003c35d87c50eb21d4c37a87bf101e214c135809b10e2030405a887710fb000c41088f5018a06bc07283a910f3070c0e28f7890ef11f4240848b11e621d60a5893a90e311f442484810916211c41f80b910160f942aa884290a720b4431848b11a221723e2c1c9038a0c7c77b82bb0f8a218a407c6bb001e05240e481c310a6203a35cc84d07de20fa305c4ab0386071c120809b0006090c06080b504c216644388d5f1b9e182c10f86b9183521c643883f1093223ca438c499103d182e0018311003e070c0e281c7002e36b46af8dcf048e09140ff82010e16323c0728e290c1601f42a5882690db059c41a48538386071c31d8825914e20d41208167818202d444f83f11025003e0a4800302b242240b3800f030a04fc44c8855114e3cbc24787510ea61cc43df88250d1e09340ef88318e5e220a412c6bb0392070c407c66b0b860a72007c14902b242240b3800f0eb23cbc42b8003038a1cbc44281df1b51003e0a481592112059c383800f0e961d4479787718386071c3b8400f8e0e05240ac908902ce070c0e3800f0ee31dc4463400f8e0e070c0e3800f114e1dc64008fc2801f3cbc3a987bf1f8a3d7c001821d043e18ec0d586bb0dea1c1c0e181b9038e1c24247849110c6202447a880f0cd209043d2809b017216640b2882101e20314072806900d6003c3dd857309f21dc2407c5c30392070c14e47a58006090c0e181c71fe60902384c6bb027e070c0e3846082cf05240ac9089115a059c09f88d70386071c48f86c708c320047b94167923e120c246891711f6059c483844787ca0f8c415825f1249059e1c284b91c3d05260e481c70f4a0ba4173880f0c6e04f40a4816711ae21a444b891710a20af42238709104a1182384c7910eb63a9448f44478006059c434880f112e077c0e181c51a5e1c24168845f09f23b5c39387b3088d2096241891e82cf07240e382e7029204f440780031062214c43681df02ce20dc43881c9038e0b9c0a4837d0f4a0b44412887508be129c424839f222e1f441f2880a90eb07240e181c5038e366c6c78d330e12156c04290351a0121c63d288471092120436490a51e512096412884690df070c0e28d2e82cf000c0e481c705ce05244188853101e21b40ef81670e1307146dc41678f4a0be44618489038e070c120845f02ce1c3412f80b9119a15bc45b445f838a071c6c5416783860714697855b0386071c120809b0392071427c8d970f4a230c0e481c705ce04f4174863705a216bc22f87910e12059c01d90328b5f16bc7ed902a90db221417c883290a7215c17c882c9063000c418881b03be214a418c1c9038e0b9c0a4880f0f4a070c442888f106220ca429c1c9038e0b9c0a487a50386215c430882d106320041d548258902212240dc1c51b51203e0e481c5038e0ba417386a3215d200604d82408fd7070c0e281c71b1207fc69f47c5857a3c0c44847c3893e43c2397c2c9065b07240e28f02854b04848a742a385b20a8c1528e7c8007000c12d832c8e031b348ae459f8d9616922bec84905e6229a2aec81510260bcc405432d865a000c0c8857d0aba23fc1f388208afb000c0c8882512060f9448c455d87f60f8c40d432d84b2000a17fc1af223d078e0e181c51502315c627419181b2165c0c8400390f20cb417f8831000621c40e181c70d8e157444081e30d9621bc120809b1ffa11f4241867f0c8e21da2aec8710d8e0cb417f883105f2123c2ae886f0f4a21dc1d5856d813609aa2aec32d10e20bfc418826b01363ff2196c32d060a2202196c003065a0bc417f88310b3221c417d886f10f2123c31d813f0d7606ac7978ffd1eba1d443a9874b0f7e0b7c3f882cd859a421a196c00304be0cb443882ff1062203c04f830511021aec17d8ffd10dd0cb617f8831091a21e217fc3030006097c407887904d603041f888748007227400141e38392071c1808f0880070bfc0e481c3053a2204438832d106206ac3f587c50eae1f0c3a8874b0eb21c1c3aa87d305f20bfc43e86c5100206e40e282fb10de04fc7e28f5f11720b241678853037a21b443f853304ca099c2f686170b8e1574001857d03c630047eb40038dc61c0437e872f0446000c040810d02c915762ae856d0b3d1fae17f81c903860aec14d432d85fe07240e1830305390bfe438889d11020cb417c82f510620bfc437432d90fa227444085c310e21b14196883105fe0c0c43788bd0c7619a43f5875b207623260e481c307670aec14b432d913a22042e18871065a21dc46a83b2865b21c443e889d1102) (ReplayFast.packedGroup 6 0x79c0be8d4905461b1c77b87510572092409f82db073e1ff43858de50bde13e474a42b99dee1d443a5800303ce077c16e863d0d8e07240e18d49001e195c0dc81c70482379404d84f9105a1ffc7fe848d1d290a8e00181df10ad05f600181df048a091c255831105ae0a8c363885682d706cc0d688368097044444881fb000607240e3800f1e12229c10e856d02d6087c4048657038606e40e2886303be36546968db104ce099427c804b18ee03ac87f8821073e231c74a82bd0b0641ea025c4f90006077c0dc820d006a3a3c38887150da2133c3db80cb0096160c2f885711d5e1ce4289416b8006071466281df10c504460fd81c9038e003c78480030386044446388a710920c5c410825f123215fc36284c90eb21d6c40082b911ea07240e285ad121212bc0d581c7001e3c24453813f00060c447fe847d090e244c323817d123617ac3d482d91b2a09140b543178222231c42482b9038e070c06e90ff04810ae60e481c50b5a242425781ab038e003c78488a7027e000c0e18241013602e441080c502d61d647f8831d0d820aec015891a82d7003c001831103920714383818902d6044c1d541118392071c0078f090386044409e8249048202e415c88351016050c1f288471e4e210a15cc13d0392071c0078f09027e050440988a507ca3c9c45042498392071c0078f090492227c09f883e84930fc4124813f1016097c2e342498392071c0078f090765044600182b9018a044440a825f062d06063d28ecc8223000c15c80c50222202c12f83a08223000c0fd82b91dee1d6438387510d8e070c12280c9019603140c084ab038e0594088848d08c104460e281fb000609140e48d950492071c0078f090622227c16c870b0bd204420b2c1c5038634b40e48d95001e195c0dc81c7073e09046d8809b0172156c27c81650ff615dc078803b085b1edc36b42b98392071c0078f0903860ae441a88990d8e090404d860b1ee50ece409825f07de22a215cc4ab0392071400780030622070c0e383b3088e090404d90ff0c1610b435c81ad0dba044c15c849f1ed11ae60e481c50b5a20dc4228ef508961334427442d8e061d44835842c8c17003c0e481c508fa3da408845c787de2132223c25f038613640e284e1038e09040758c65099a1532216cef7106d0ece42b86c71cae20b4255800f00060c440e481c3038a071c77b87590482062404d81131ffa0eae15c847d1ed10b56124870e8407120c3d141fb83f6080c46382d5062f1e9488e42d5801e1b2c12f881507ca22ec2c582d511a645741fb88b085ab097c0e181c7001e090487f839f0006205406285990956201442b8657062207240dc81c50d7e1cbc44281df0bda36246c28d931a4e092c16a8267098613e439a86970f6616042c184ce840707ec0e481c7001e3c24001820305e6212441683ab0d96097c2ae80c507ca210c2c583f71076457442783170ea21cc412581df06510eae0fd820305e621241d0c7a50d710ca639788328407071c6e541fb8392071c0078f09114e07240e3800f1e1207ec44c8003048609840e481c7001e3c2442a80031026031441a81ad03861b2c120809b07ca22842c583290496077c44183a10eb21bd407281ff04060b2469e43a1839207147528317057600ac455432990aa000c40980c50e6e1cc437a875101ca0c5c411915d115507ee0e481c7001e3c2412f88a907de1e9444f41499dee3fc4410400f8742003c12f87a4801f0e84007837d0292000c12181c3038a071c13088d12112090404d842d03f620dc428880b0d7603140d783230eb21e8437a80e500ce2074632854b109e2124438913b07ca112c4218ab5108907ee0a48003048609841d088d1085a070c0e38241013642242cc839f001e1c340fd882b018a0ca41d580e50fd621e47ff8e6f09850eae46b81c903861bcc3ab83b306390ca600181fb105603140a4870d074223440e181c70482026c844832901ca1bc4382906d123d0ca60a481fb0006090c13083a111a210b48448599073e003c3f5887909861ecc3af891f088e31ea0fdc70d0292000c12182610742234421681c3038e090404d9089001e0df40e283291132205431d813f0756019c03681fb18ca22c42a588d3118e3ae41f2844b11762ad445f43ab800620540628899027e1c340e181c70482026c07286f10e0a1dc20fdc599073e070c0e280670fd621e40368c651ffe22c42a5875f11a61ecc46386b51d1a123c2e381fa86531c340a480030742234421681c3038e090404d9089073e003c79783ab0eb21bd41948813018a03943f5855f010a3ffc36f822486533cbc3a8874b0eb21bd438383ab0e1a0ca400181b90e1204fc7e28f5f091e05940428fff104203c43b780c501ca01ac03486d6885b422442b886910aa20b4384848f10c50e860078149074210b442b886910aa2184407885d090a1c2441688c5101a06bc1d18fb4885b0e840078149085a097c436860a885b10b4415885311f510b6440842d113a0bd443e489d90260fc4453442d885a22da440c003048609841be887f113e22dc40c88f3028623d400180c5008206bc18886bb1fe21d640c4874f07ee0f9424088db11da3bd42c583cb1d620d1421788f090ff0e8c70d43a1874222dc305887d902a21de1f888c68c1722dc12f88cd07de231a1d0c00f0292000c12181c3038e))) (q (q (ReplayFast.packedGroup 6 0x97c449888506060bec44d87510e623b3c44688911ca60592051c0250006090c0e181c5102209840b481e3111201b462e409f89f200e400781d5060a0c0c17d87190e2a225c419888511061bac3db8f2f0ea21d2c7af809f01ba097c051856f1125027e00182431022027c13040f581c607140e4802b001e08fc01280030486070c0e38d2b1b0e330c6d384f901ea03740ea83030e2a20cc13087b7013f027c2cc8e8c81eb003c11f81c51986070c6958da703720612071c00f047e00940e181c5038e038c07a8d2b1b0e330c6d38039030206e6375871903a906160e181c51a5600e40e38d8703030eb405140f581c6003c11f82bd102a097c46688c707ea0f8c4588e531175038e007823f004a07146638003018a038c01281c508be36e41d68041004a000c0e181c51a5e00c62ad8311007213e40ea8f250e221c6438a87270dd61edc7f58fef0ae618ec09f857f0d6e3abc399821f0e99009600782fb0006077c012800f060a15ea012c0f50062000c0ef825f004a05a639788850586225412681e6804b03d401880250233152c36685a50bbe401a012c00f01ea097c001830303be003c178872f110a20cc4418811112a224401286bb0f5e18ec09f848f0ea20ff40b48ffd0e9600dc0e08fc481eb00c40fd800303c2077c121800f060a0c0c17d826102320b3c0de872f00f6221444b88331106224c0c286bb03563cbc09f857f048a08743ac80f50ea10466001824304c200c40fd81df09b2138408c854d04fa060208cc0030486098401881c3038a01ec10740f58c76003c178874b05ba1cbc40180030622070c0dc81c5041e31341678041112a3f5c0c485eb01ea0462018c1fb0006077c00784d909c200c42a7872f1112224c18182fb0a6a20cc44288830542132444583df0eb20ed41dd888d0e9e0df41c2847d1f4e223a018c1fb09b213842cc81e30062154413e825f04d509f60e481c5059600aa135c00303be222440883f71121078e00f801704be01f2018c1c30f1e071463e818503c602041d68e8d0f761ef4375871b00620754633424d8b161c02124c24911d2238c22588dc849309242278449121d092648d844d1211080e6a882011c0d0606729818083f708fc00741e7912220441f2888c830b07140e381c31b2231cc62f4181912222341f1889281971354065417d8c8e19e20b5ce5b16a101a6274806882cf035c1a84123823a441a028c12300a105262c785dc81a30064121800301a1044682f84268197137447540c9892a2b42035c3d51665001e27c800680d317fc13e404b828a43f2012c00f05e21aec3e2400f801e012c251801900d20324007804b029223d427484e109b21394365849d004a044443f816a80d3052400780c90d96012c24e825f019604440be864100d211fc1f888151dee1d6443f816680d3032c0888149001e0324365804b093a097c0e181c70482026c0be8641028612ac2cc865700060c440dc8819116e201c42e80c503623bdc3ac87510dea06243a580e51d460b7c035806910f203d410e842d098505f640f83f111e505ae0888e23075238820b2c3f5111103260b280c88223059408840cf819e1c720b2c1c3038e23040254111809604440b288d104d50596088804b02ca234443b88b682cb232406581110006059475287550ea21d14398816b02220fc40a4872f111505ae06281df04961b8416986930551059600c8111035e000c062800f01921b2c02584e90386136427284e1038e0524397889103be090424e809b004a23d40b280e500ce0f6c47f81b50b163cdc38e4165835e1bbc37987310eae1b8434483248293234402541118032032c00780c90d96012c00184e909b2139427088d1093a0094406811103be1cbc4084111903207240e2811105a636741d18d98822320640e281c71b1a0e8c6c940cb809605640e481c7001e3c240e188248193000c05cc24304c1012e064804b119a0604463404b838e070c12081c9038e003c784804b0afa032408882f3115202e41fd855c817307240e3800f1e1202e406541118392071c0078f09009615f4064811110990326064804b03f607240e3800f1e12000c0e1825f0482157404d90ff029215f40b28835105a0b4c0ef82bd0d921d543a887450e620aa434986e082cb06bc1cf8003018a0bcc42a81df057a1b243aa87590ea21d1437a874f0e6217cc07283e50dc2228c41188a10fa21a3c55a8203049105260e3800f0192012c0fd81c91e12000c0e2889910ae0b4c0ef8d968193032444282c90392070c14b411187de0fec41f80b90ab9032e1f7889e81930ca40e3800f0096072478482f31061012e0e481c7001e3c240e18111009603244418833110a1b1c06586cb0482026c7fe847d090619fc323888e8197224c1f787a511150326025816b03f607240e3800f1e1205f441a8149113207240e3800f1e12000c06481df10a903260e481c7001e3c24001824d11523bdc1f781e70eb2227c0c280c5019603243838164849b07240e3800f1e12000c12f8813018a079a0a4c1c9038e003c7848835009607ec00181c3038a1a242bf8585048e22a4450825f113209040a4809b21fe1d641cf87070fa241b46d58249870a22920bec17d1035087e39b873503120a9c34b41e79dee3af4126417d83f6000c10f804b02d612ac0078657062207240e181b9048e) (ReplayFast.packedGroup 6 0x13e08590490846100c2168bf10012013c25b84b51eb6307c623844717be06840c984b31fba2d9c5bc8b71164202942e584f71881029636380f109521f1c39d826f028619041e1404f8d3e1aa429c8b7e8013042c62384472092002403a804f183e15c461d84f30c1e172c1bf8458809f013c004810b188e111c34f86a9014a11643c587850dfe1f242e48539093a068425a819309662f1c5e8842b17e204d415d800505722d1a052c10b188e184c609842317e2100c1df842d184a03c4828833f180e31045f58ed507422fdc1478c18809f412403d80090216311c03381a1032612dc4d08a7f1fba2edc2118bf105b2184c307860d080630ec2168b31208a3b2407881af183e2ffc192804f0eaa1d9c39086ff20ba0862004c10b0d3e1aa429c9049093a30d40d08193096612dc2839045064e307c25f807b00120294225842b176626945c881350942127c15d8a23177e0ae459a40a58216311c24e8c35096a12cc25b8bad133a2ea430984a1093e28745d7842308060ae459740098216311c2238bdf093a12d425484b307c60f5c1f283bf184a414419f8c0718822fac0df84f70ab615cc3d987bb0f721c9c36984cf0dd61eac7f5850d066e0cd405285cd027e00244d445079876042c62384f30c1e111c2e587c90daa141c2cc9049096e01ec7d8410b8ada127461a841b18560a4c5fb8bf101e600ec82e86fb0e2e042c8248c2f17e20a4c5fb849d186a106c61580f320ba1bdc3bc84b7208a307c83182871819042e61d810b0402074a19fc49d186a12cc25b833e8b5f0ddc28c854c8b4f093c120458f89aa15322c2c2c313d515fe00580a68afb3ccc12d8f008af73b0c2114327864e307a037c03503fe3f2a024c035009207fc037436786ce13b22b8c4b5096e0d7628c835c89db10ac27687651fd1127624e856d8326068409a455d8a36153a283c507207d147616985ae8a2712bc1ce450b86c2307a284c25704c1127624e8bf7096a11f4259851101de39641488bf1183200ec0b0810f0df61c5c74784f9188113b62158e9e89cb113c2258b7289b3100c21044c99fc21ef2257c02308310ece1d98a0c8957001437f87bc893b0a4c72c4431846e095a1e1c42b077e10c41e190cf08c512465c683e7173d11864cd84811325117e2288a1b0902284a228c483091e2e72223c5a70b5210b6615904b1819109624f85d91dfd1016235842487fb1a9c34e85930b1e0f7e122862e876743bc4f641838522060a1d5c093025e44fa1d0c5a909ee19842ad85cd0f8e1c9c39d85fc86a30a041458f2c86970a041418f2c8623005c4068311001e0c0c18282fb105a21a442b88551e5e1d64383874f067a21741a5823f07690d2e1be83851e5621821a0c5f90c5d0cb606090a28653122415c431186520cb41f28310867b06a42488a388173166405c432d802e218a194c01710190c5e00b885c8623005c42f42df814604ca16ec5490a8600c216dc0d700590b661648f7685af127c34042d5893221d215cc1411d62429485342a987ce427a004c63906820cf428583bf0f4e1e3479440018002002408642a784b6405a151c6470cf509f6353869d0c5909ae28e914c84cb105c2db810480330064284424580320d2a10fc01908a1087600c864a841f0064202414f8032053a026c0190099082600c8f6c833700640cd41fb803217da0f4c0191e99079e00c90f883c700648b441e18032444a0dcc0190ba9061600c9076830300647e3416980323f020b2c0191dbd02be00c80ae82b70064782412780323b1207ac0191d6d038e00c812681470064735409f803239b2016c019005900c600c84ec805716f42338418804b00642bc85670695005e00780170522003c0b2823f004a07140518cff001e005c17d8305057608fc01281c3038a05a401588d3124e22ac04f87550ea21c843a58fc50b52038c07880f4805705a40158017001e0aec11f802500060c440e481c3038a071c2f68181198236746948bf9075a3614154815b0ab63c9401887450d6a196416a418181e221bc816879882d300ac00b800f05f60c0c18282bb047e009417881c3038a071c41b884f0ffa20d44288169000a1b0418f85c504ca1bdc3aa884b0e42349c69b82130a5a404a051c1c501463412071cfe301c606020b4c1c9038607140e38cc11b3a34a41d68d8519fa00dc374879882cb003c11f8025039207140b281691b2e18240e181c51a5e07147f181818072329a0b4c025038a34120b2c025038a36ec3048025039207146cb8025038607140718d2e81eb34c410982110fba07a2071c03b1fc5028e0e481c3038a34e46cf8ccb1946370a015c017059e00ac071409f801e0bc481d831d124606bc12f88268057003c00b82bb047e009417881c3038a1cbc44286c1063e0a443aa802b01461c8404f8213042234e43078872814707240e181c5196a33046538fe7199500ae0e481c3038a34dc6ce8d031fce370a00bc017038600940e2802b1a56028c07182c303920714781888481c71cbc44a402b802e00940e2802b1b46028e16082bd11a500ae1968017112a003c11f8025038a22141618cc3013e369a00bc00f047e009400182430392007c0e280170056038c07a8165014608241058181013e31440b48cc88303000c121801f038a005c63f8dc102d301f42a5826082cb003c11f80250006)) (q (ReplayFast.packedGroup 6 0x104c211485799da0574690485596560dd23f9c22b0fe5214e26d84d309c612fa301c6031e69214626d84d30a9d213e85f81108e1b0914386484d807200ec657449189222652425d017183a413a424cca116ad163e26e858e866f1de419b484785f22b9a3cac3fb07ce2c1a1f5ca21126e0f9451742a9a1421e5485082a907d521160c283d0908729dc4a083fb14e920fe5318b5b0a662d6241dca170a6628623f9c1ef006116fe1618fb08207108c14e8103069610620c6c18d02e90f4e0d583d2809b003c02640c9895a03222dbc4f9080d1146246845086a316dc1a8449989323e72065c4e301950f7e32683de835b06b43f942e58b7e0b92256c25f062110ce244843287a712b41e9431b861e0c6a0b4d0d102d120de1e78b2a8cef25cc33b8b26906b250c53a48339f9a036a0f5c1eb1c8d07ee0a681fa906338546ea8e491c8e0e846f4482f9baa38d46d980851c5920b67fc822f0b8120ae6b38d2f1aca02146a0473584be0c4439a43ab9ff2108a047c08f0755209e16487e2904b0ed41ce876f892a0eea0e2c76f038a0ac2411c4a708d2108a0f4d0d103d107ee00781fb05d9208607f81a487bf09e417440198a7e1b3400c83de903f271c53882f914a920764fd82c113b5206e40e881a857f291c51d82bf14a1207686c82f905e6294a40dc9d31386271240cc27705cd0c8635d832085d72a544e682f914b507ee11781fb05d5205627185670ee20b6204fc09f0885204e1798afa8e6b056c39a481194aa2a8c0ef8abc901f066c77d40a5889e0292406c0930465202e20f80fd0a211de63bc842688cf119c2114809891612344fe480784c63f1224bc49705b120160cd833690071b7c14048018a8e00c23ffc6491df51f46352867e840b1f446a78d2d040a35823e8c7d1041607f46d7431f8d820c7a382c6a30e091ff61d68cd8830305340c047fb8b4a161e2c3858904891fae09286d9005a0e2c01847e99fea3a3a2b2c3611bf90da68388564867f07740fa8369067d159679f815a880b0b6424e84050ac91f7634c86a50b4915b63f4856d141a120c5bd47d19b4208046fd40e3832a0264071475d96ae2c5c5ae875d13fd0b9617280ff0501139e06684e68f9b0a747db82808f8b3bd442b416f884e108c0b78469094d1cce0ef8ece8ddf09c4377472994b62a4c52789cd0d823ff22bcc579089e112456e82bd16790d8e3948e2d06c63912394c3610e5118065a987c516b5149e3008526824b049439942038406368a3e4c205041634ba3e3cd8b0402375a3e2c44b16ad1ef64178a568f7327444e082bf13891a8635086af0b491e9e34d90428f4b03f42114761812a053c1ce455f99020db46ea43bf869a00b2042c55f010a0efc3b0905a8acb159432a47a3814604d23c6ce3106c2391a3c5cce306c2337a2d6cd6906c2359215bc60502560adc14285ac8f0b291453082bf15351de601584228ee3145c303476f8bfe0ad23b3c5ff1e8d1d960ce874d831e04d239ccad715aa0f944ac47358ad600c2399c4110881104e20984a68e5f111c75946bd8d7a1872387c45f093a108a386c6a70d3a18ba384c51922cd1b7e18982d9064f0c9c36f47058ad6083a381ce4706da326a37fc6a30dfd1c0624789f48dff15ac2ff400998b2003400446f387121c721acc67306b11bc65338a5514e2216453546ef85923d1a374c33f03f1060e73481830c851b7e3268030892f125c30080308daf0dac6b6427b814609ea368c3f10cef0f9459243598cee0b62004c00906b117fe30185ff00611b260a784788d633afc35846b98aca0b62358c3f113451aa66b8860f1ad90bbe16c82ef0856181a34fc5bf0ca91a5e04780da8d1f06d40ba46899e26043a33ec00f0d96079c33d43dda0fa0f744ba4679832e063c0bc464b98ce0dbc6b6427f94be112c52c417182e205b40d241fb84fe00c2093c1fb024d12a6097812d095118b6097812d034918a610481a48c1b065c0ce81048c170e2c04c45f981463a222fbd02d1fa917c601b86fd0dd63a9a2f7c7e3099a145c2a845dd8b42435a2ecc5650739175633284c28b9b259457a83e515f1109621281268b97397c19245c9927e0f9453244cf857a077c26745c792c625c22dec5bd17720f844dc45bd87ee44022ddc0e7034915e65718c8a8ae30a6411d829a8adb123c2408a048a7303f4016452382a214360a6802c8a1743841f083f714fd141e0c78e9289e70c5408f81a4899f085c5948ea488a7114c8a344bf9de60ed225bca4305862b1225ac1650727034412b426b8c760bdc1c941cf89f2073a004c00904d50eae00483aa804b002401244b380121f32249c009092503a600480e889530024539449d8012458a22fc00922bd0156004805488b300248b544478012420a216c0091da510260048408885700242dd40fd801203f21e1c0091ec90dfe004867c867f00242914337801218a2093c009024d0cd60048578864f002475042d980121ac20d2c009034902a6004916301510ae60fd862e84df28b422f425d80ae3cca0d0c60f03272694085cb9113320f945d04009985e002425b84b520920d7c7ad850a809f137426a854e8013042c623804f0c26304c164810b188e013c824860f1876002421184b3096a18248048419002a007403e8a670aa63b245ff825d014a2b3c0ef8aaa814b112c48881df1595) (ReplayFast.packedGroup 6 0x122c49c47958f2a2c3a48fc63b1619121620d810484df11441378a151466121451448e7835e3c5c072450d85ce40dc286446188c226b448f899488c3239c230491f890a26e2473c48b08fe26ca1aec35d06ed042e08589e70d5e0f942258b8890cb279c1f886ae8c1b095c3068392906b024442246ab9cd20dda29ec4f521f614f225fc4e3097d0f5635590c680d70f5403544879ee2247a228c451090d149e2c98526812f15a404b48158ca220d2274c31104be239a189c31104be2192177c31305dd09ee274827a80130d7c00440e9875e03a2382c6a70e09158e2b18814897f136c25f4433835610ca4aacdbf148124462cb89010de512262448a31146e120451549018692248a1f5c3eb12020fec488416392a2058c0b08cac92230fac4888900896b09e425a44898912123c2418bd492a3342c6fc815f19a50ad605f804281c7038c15a45e3a206178a4a5c0750099251603c894380ea00b2355c69b0d5516be2d7837a928306c485d492b85860b044ab4487a1c6121a357d115125625bc17989388347068c357871c927f0d1c2c983ca879b1c741e6859306b5249e0118105082a0e6a492c9cd13a2112c4e5484f85b606160c2871c908f42044234697a1d6213a29cc311011e1a5c29c492385b60f42379c02d05b61bca3e6c3030f990f8e1f1897a92430b6c10f83cc923f0c44625821e923b0bcc550420f841e3e4a243cba3090e2f4a356d0170d590f8e1f1897880cb0194016491387f60f94584448989122f6a42cca9b1526123c4e84847922639741f983ef130d0c6e062831a8d630b9c1d940f981f23572035c06b10b20fbc5b24497815a02ec0164491815a02ec0da82de87b3124435883d887670ecc24b884705a20bdc1d9491b963e2e1417c8a0887c70f8c1fd8974921f0fdc1fa894a86df243c1b74919927e29ac1fd8a6c922f0f9c598488b83be25521ecc88b13420f644d144e783be139a3e6c04b0f990b6e06982da90bb36a40ff8c8c908721744214913a102244a48ac0ed036e04ca43ac8751c29244e7308b5892230f8c4994527869e149a487c36d06d63262486cc871b2e07fc6a5490b98f2080464c490983fe3202483c2f5102d1cfe39f8db6920b057467748139182098224bc8131645110e09084430d36125a25ac2770969240e6b88c9d03fe36ea24bc6a30d4e125a440cf1103e50406080913681a3034444040f99aea350c6b980f91a9924061f5893507ce287a355c6a30d4e1aac24b48ff9f5e39a446042e39e5a3fe2119cec91cd20dd204bc09705c608ca40ecb2715fe28523dcc81d0f7122fe50383e51401207640e82c3057a277a348cba1089a2e521e1c3c30d2222fa032c0a300c917fe2ff87e291e7161447948bf878622fa3fdc25f06221fea47ecb69131a0f945c0456785c6159a47dc55b11c523de49e892905f2253a2e4c3ed07d225222e3c5c71639142e28585c89113097c18886cb111123d61c7802c81c7067407148f387ca27c236fc25f06221b7c3518fb291e30304559448989122f42476c25b1655174e2e985e1006110ee211843b11791dfe1408ff90efd23ae36686330b4923a60ec850281eb097c18880f52021239653489c714aa17ec53848e389f22fec7474835845e4422348c22f0061023604682310ad519de348867682a729d41fb894080bb01740a9468b8d1620d246fc23f11bb08f414f468b92861a2c4a448db9bfe382246ac25f06220c4c36f86a30e6a10ac17448bb91aa22ec018487393d621ca2b3c5670ca917262e48a6a91b304847ca916703f100960e3802491af156c23b48d580621dc42b0464f8c9e2532469c34d00c9182e016860b006123463ce81ac919b14641b248c987a2035c79948c7888e00c2460c5971181231653188c3927e0fc4535436f992e0dbc72248c181b2095a45fcf63006122f6211842708723e7a450c8a10ad522ee21c8560856717fc15948b985ba158c2b38334906f2cac1bb4643906e190a45bc495116922c624f842680bf39a402f914e86130c2415548ad8e3a05aa455c185079522a654983fb1299223640d8797111a14cc439440f881e108a453d11f064a3dec5eb48a589ba0442439c87315e20bdc5a748a39b6635a41008e4491430444232489f87760ed423585d8913b2d7458b82f913fd226e5828b2d05e6286a44ccb5720ae2c5a44bcb4d09022d0244ac8911c29224e7318e1491230d84707488fa2123fe2446c81b0f2e14cc4f5488b87e64432348c69107e20f5c4ba46918d2225e2162c2c51c9a0eb467243998b4a1fdc1cc47c3860a1f0a444c1b90b4922165578950810b36e46ec8e31010a38ea441c9f107ca4452410c821110626e41f38bb891070f8c1fd89a691031a9412b487f85f22c2a43ec5b50b4921e61008db88efb1df463a908690ef032c14048759bd238f471a80f91ba921ce4f589fa88bb2134747414182821172438c34710df0e1c018418d832a0632436c2a7048121a61f4913888d3109c23484228dff1a9c37f4821937a2f641f28bbc81f703ec410483f995e34741d38d1688cb108c213847b08ca414a35cc83f174a29dc2988a7888d311a420c45618ac21ae242fc4951f39124642f849090c3449453b83f514e9217e75f899707ca2e3a42ecbef07e20fbc4a5485987aa2122374c4590dd11ab61e683cb1f5e063c0ce86ac8827))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc1f08af288e716e417884731136179433e45b988e6222444d43e187ea2c0412f83f712cd06e60dc83d3801224c20dcc9ef035e11cc44d82f1001e16e40dc825b1112275c2948a4b018a16ec58186c105860c943aa87590e421f4c37a85db0c8a191c0f389ff07c201b4507821901ca072c04d83d28bb714a41788efb0b86185c2f485ed157210b22ddc00f0bb6203a2dccb01142a159e00483fb126114e612f897308e6226c178800f0bca3bec40e81e70a3b0fdc58b447388e6278c4f7447385f211ca289cba70c661ba2284c1930cee0b0c34544bf82c20012215c00906e6450a024c6e50091075e02b906483871684491407d801201f2034c1c303b2075c11480690fe50efe343896f077d104611c850880431a6c01043fd8cea19bc22f88c687bf1b0430b4307860e128c87843d3848240f4732871c879b3fbc37684068707162c1a2837507961b642a3854110dd0d7632e86150c26360218bc009062700fc8a140a984be02a2187c37d07690a262d480f10d1109661ae837a84930ff41e8422d8ef636e20f5c55b04490786675866119b106de1448f2e834b1d6c78c419f8d3a1f420cac015003a01f206dc05301b50606187830b1579048e1a783d48227044c5e188568227344c66d815f1c4903b658f8a0916ee17ec5c240e78856159c16c40cda09e0b9a05ac40f207902ce21c85210b72181a055c2310481024e34e86a50cf5020e346861680f70ac43018f4680ef065c87b916c80e74394120406b87be218200bc08307050026004801700e606dc03b80b50606013200bc009016a2452004c00901d6005a030c76b0301005e00480ab002e003c05981b705bd005e11f800980d600240ce80e71dd1002603581b71eee005c00780ed00ee01ac0db81350146046c09081a50bae08b412f807b0bbe154c0ca8235001228f41b180611e3e28fc04981ea801303b403b8017001e01ac0db81350236028c09081a50bae08b411a81e104b20a3481b825f00f6177c2f281231fb204d4090819f049211f4004811307a500263678553024206543b780cd1e3e0e2c32a80090765092640583bb071e0f4a116c241052e08b414041a58ef20a6484c887682270e3c253409386d60a8200bc0ed012606dc07384f301da039c03581b7049208ec076807b012601ac0db825f034a046c00b906f009e177c8584017812606dc0d2811b1cea03b4089807b00ee01cc035825f07a60f341828839071e028c00b831710c60fbc189411380d606dc0898249833e04d2089c0ed1dda11f43b78f4100e609640f9823700f601dc04982f100d606dc12f81a51cea046c066906f009e177c08840cd819a3c7c051801704921f1443140cd8aa6044c0308363147a03343788b1917763bd405284111b490f4e2a98f5b06c628f48a0884884d71a5c14d40ed80d606dc07640cd963a2d8c5558a0716ea03345c0416f83fa36da049c06b012505463dc89550f0a09ac15f4093832a06dc09a406b922a04b403581b7001a16ea035c91500d6070c149842302a204040cb842701260ed44114093852642a4458807b04be0f4a035c16f122a039c120807b025a06dc0358093034901ae12f90190346445c035409384be05bc12c891501ce0904007807b0126054440690dd202e134c25f83d38e3a01aa0b7c29102dd0ca65c58b2506522e4a0b7c915025a06dc073830505f60cdc211816f02020ed219bc00d034904e6313833681db03b409c40cd819a0f4a20bc55b0a390f7e434912483030f7c018415182a20602208c41116de14cc5dd44138ada1224501844d179241645e0441194ce104c299841088272df45e2844d17ad104629a8b7e84bb097441b440591461ef20f3c1e70fb907064ad888b1291040e3808aa681eb1ff470d40a981ea0c442138423059202a411f8239053a032c8758ff902060cbc77c81c10a8e168c2d083c311aa1b7c1d788228383140c3ee837b0e6a068603a821e81530b24167825b0846109c07a8311080a0c1411b828306060bec0d085410a8e168c2d084130e5602a41b98fdf0e1e22ea054c40f08460c441bb812f00ea01e43f580a912460e1c20b8030815320cc00680a88343108c213850306f60dd43508881025e04b403a81c1082604040d0872a83830dd421184db09ba3be41a381c1081e144a0e0c3b5074a1a2c0c98885225a228c89786a90e7e00dc898820103be07046f5440585920a7412084050a82151c41644059ff6140c1bd8375105a04bc03a8079068e14e2085c03b11c503d618881d903ae0a3c21384230216152c2a080f5059208d411e85a30b42252c20984050822105c3b880310ac300342b044058846109c3a3840f062210141b980750fd61064418c00d0e1d10162118ed91fbe0ddc1e1870f080a10e40884413876a104a286c88313ce21cc357844b07ca21fc50e44138826129c23387348217108c213828f050a075c0ec83110fba0dec1ba88890d4218ac11e805904b608d4286894b025e04b40858747020206860d28fcd078e036a085c42706220e941da8695117a104c4278831021625d40d08e1c92973dac0da894a92eb25d470c48839106279a4bace511bd6375c1d08e4e92df008c208809e922f0d1445543e387c63c2c1fd8916895f12bc1cd496587ca2a124b1c9fb13ee112c4f9495980ea0b7a246c48f091a266a49cc9351262) (q (ReplayFast.packedGroup 6 0x285435b83e5141e162c82b81b108e614bc29685291d4a1d6c885830b0d7e20f4420859f04b6286c4eb86630cbe171432d80c51e621c2c2c08d230be21b8a1e9c56714220f4c1aa42ff8ace28441aa82ff07a7112c50a42ff86aa18244e4883b142e1adc2b38a110bd61af43ec875b13de1adc17f83d28d6f27bc40583548acf20144ff80090fdd0d5650a83550ace285a1aac355141e097c4988a15143209341fb89fe86ab097c3a0893081071adc1aa87d30106185c3f3869322310d5635b87c10fca0d52402c8071009202e16189c8900b20141bb4807801224c418880790e82283c7c283450d4e04944914805801224c41a28a0f0e830f9450a418b83161d02401c00906220f5428c820e8ffb08dc460411d823a046c24b47f38eb61c2a319c2cf0c660912348c25b03e5180612f831102b6200a0cec3d1033a1112224c6010d2211242278b968db7097c18886f2890b121414e44cb8e2e132c36d46658cbe199470e47eb806a316a193c49f02d50bbe12f8311064e0bba3e8c3f707e2164a246c939091a44444dc4397826e179412f867d032a0a640108efb104e03520b2c8bf125d000e121800302c9010602083968f9b01047eb47a980823e0a0c4c04103111b7602086dc8e1701043d4433f80821c2a156c2ad067d1f2627e845f00611f1622385508f7b03ac24347a58d2e15c23cecf3907a11e56008801b12b10b7e0da800906223bf416f4787807641023bdc68f028e05120b6c03d02da0152317c3031df905d676c81b5060612440ba45f5809e17d431745fd835e17f22edc6c1181603d2101c58b1169034e10185db01a518b66538ca5040232ca006c00d0c5903a600680e88953003425443fd801a0ff2289c00d0a25039e00680e68273003409c4443801a110a397c00d0e5d05c60068170804b0034012476d801a1e9207dc00d01f51dae00688048eaf00344054563801a158a1acc00d06b110960068424824f0034093408f801a023a259c00d0965124e0068492893b003424e445f801a117a02ac00d00a91d360068e74888f0034223442d801a10b207ec00d01f90dfe006837e866b003419a42d9801a0b623a4c00d0d96191c22345c7801a097c1888e9d06fe174a1eec74907ba171a3a4c5c707ee41f23a3c05920c9071e00681c711711cf6004868992321a244a483f915211c364138a3e8b23164438643278d460c9a387c00d0952443a380c00912e518a600681b50c511bb63ab83228dd3031c06289d9123a27c20c2c871030901360da804c8dcb0b44848429d853a02e414c46df89c6006480446a98b163ebc464468584aa3cca190c63b0d761a1415d83208d0b19b43ef874b100e0a6a334c58b00ba254a2fec53708e5020e041866886bb0d743c38d528b5713e40374407876a22b21e6c44b22750ce61d38e9085eb0024423415f85ea05840af8cdc85eb241471442d392261e52147ca2505ea2792144ce470cc23922087c5ab04c103d60d58c30817308f411a810f0e7a043c1478e1b050a0a3c2fe810f1bc2372c20380f1051e03d427b8009080e00dc08686f70df21c9c3db908701723a32087c5fd080e0a1408784f70cc20a241d08ccf006e05741d683cc8513333433084f7006e05741448dc4821f37642fe8407050a1db46f6815d006e03c42d482d30672043a2fec28f050a101c1498def01e238742fe8ddd19e60b4c01b815d021e1bdc393873b0e923b722fecddb19d603c401b815d1fda3e0408744ad801205aa203cd1d080e08f41498d1f095a0a1465583a1046a32a2203c2931a3e12b414283ad046a3424683866109ee156c20387b30e4e1cec2d485fc895b0a3c6884315862a18141bf40838d0a020a0fcc4dd1eaa07e220bc4f9082d0f8600783e0870712b41c14015802a25ba00fc01f0d511b6608d908e829b053440c431786e60c5a0d9c1b30012250225acea5114d07260e484b481c7434407146d7807a24821e1c00f07851aa6008890080bb146402e4653838e1fca0aac1550ca64422335c6130cd51a863a78f288d3b06b43ce8ae68d37112c0d64397872e185a1cac39b106a0e520b1c16312a2335c0ae8d0e8b272d742408b54880b136c41243b788fa0edc13741a383461afc3608b1c83472dfc3638b2082df2c741fd8b1e81a705bc6b640cf8d5e279c1fb83b280e7164c38e819d0e9a0b3c2c9871d033a063c09a85930e3a034c0ce818f032e0f2c1a785210a321494067893f03460f3c26e84db00aa00f403983b50b3e211a039c055007a00bc1da88470fba10140c3828700e5101615d88270f9a39641d283b5080a180444c4405876a0e94202878f17960dac36b912d1c9e38e473b845c8d13243c48c4633974e18cc2b54109806e029c0ae800b02111a0e164829a88ef13d42ce83ad0d0611da074c3c702e203a2343cf0103ca0aca33ac2c3057a2b92337c2f30f7118be366862e8cbb3804702841b1c1512460048311092105e60048260828b06d400483110d1e3eec4a28ed8811306d4004831102f205ec76c8089028a00f44a14645923e205a2a7c0790a9d180e11c82ec8bb71f2410145bb9212362a2dcc55b1d2e3a32184c309042114e62ce8e0687c3148c77141b983720f841798539160200244b983fb164d14e60dc83e105e614e21f0c3e1160200244b383fb10390f861f0881c88e71b041618ea887c3) (ReplayFast.packedGroup 6 0x26c4bc815901ca0b24139806081cb0314561895503be085c392871f0dea1cc43a180e502fe0aaa0acc1450176002418880ad074601d401680ef01460e0c12d81b5041212cc0338aa5047a0e245a381590a5214bc3d38f85167205a47ec83090f0e44ba0b4c2c902d10c265a385eb1586255408b81df06110e8e248814487130e2458e800912f2051406083ed164d0e2608c8383828a00244bc8b4501820fcc593411d836a0024188811d0269051e6608cd1040232da0a2c30321a62c9c3478147001225e40a2836987da2c721a9c6cd0ff618aa1a7c27d02e50cee8b28f070bfe28f2044c30301110c3e03c817485ef15ec14e42e988963ef43cf83cc85bf002418887948567002442142b19dfa04520e6c1cd02da3eda0c6c1b502660b7c05d818c84e3138c3b88560845f0e241da40cd8f9e0332112c58b0db5088e05c906e840713e474641298252234a075c0eb0e1d07f627082b283a3194417440198a960062014c6c50cb500560148014803f007400f41bf837e16e20dec1bd0d0d03a60748eb480f713f41fe4069817201a2030c11f00f5003e00780608323064448841cf84e20ac20a9c8c50b92054a0bbc555130503ce1c28e672292065c19d408b801203cc256847d108e05dc323858b1f123a741c683110ba61d240454177895a211c18880f3097612f425c847d039e0fdc1f88b5d091e081c0e885f103fa05dc19982bb162e0c943aa8781086e0b245644177895a0c44423814b0b1605da0fec4ad0622211c0e8814b0b1607f40f383d1031e413433c41fd895a0c44423814b0b16080c0bbc3d1031e035c0bb81fd092d080e268831106a604dc24c814b1d56080c01e8f20840723d442741fd831e19e411f8f9883cf400409b41d18b1610344cf86a30d3207441a7821d182210820e7c47d091a03cc0a58f21047e0b52079c1cf01e61f4412f8460839f00240e783e907ee079c4c941cf839e2d540f3c483060e081a0e7c3f107de11fc4c2825f16ed03ce07983ef09160fa45c240f38b260fd45cd40c9952607f40f38859153627440798a5f039e080c0648a8e81e729e41f880f283cf079c54b88a903ce2a5c1f78ee714f1079e12f894d14be0fc40f38a7883fb00244a683f111e229e20f3ca9303fa2a3c11182f10d96097c4a6886707ee0f945378a8303ce162c3fb867f1df6111c25287c913a20e1c179856b045e2942111ca931dee1d64111830713a1088e3838a931e8641b2101c25f129a17ec17c8ef507ee0f9406f8a6f150610cc1c18a8881932a4c12f894d07ee0f945378a831e1a065c26b80c883fb097c4a6849b0c8e080c1f28a8283d7026c1878f2a839f2a5c54983fb01e700244a6408b86d2167a03fc23f01d63dc4887807f039e121c3878e090116376477080f31a3a386c0f588df03fa179420d85df1036279c7268585101107f670d8dd905a2089420d872d1c9a1bf425f41eb9c36347410381610bea3932079cd1d0076390481380f30dee17dc39381fd0416088c6dc8e4f04863cca0e7c0eb090e1c3c88781cf01163724686803b03d6236c29c88e283d703ac387910f039e343401d84f9011601fc243803d0856236c10381eb1d1d073e075910f0a76022c03f84871ee2312c188803d0746081c1d4842b0dae00f421584f901d607ac0e78e8f03fa00ec67f875b07b107ae3d687110e2a1c9c3af87b70aee14f40f582f7047e141229ecdd1203e374a282cdcb1c2240a470743a98746081c27c80eb221e14ec1af808b0e1e121c18887ad075200ec74788e30e221c5439387b70b3a375c71c823f1d3638621d4cd1b1a32082c30a8a790a7a18c42828632874703ac387848709f20ea41d18e371a2e00ec74787190dfa409c71985f58836237a2e7c95b07ea2572203cb1f07ee2d1215cd03d0481071e2e781c68567134426d81ef056500962a0880080330b3c2a285dd00121b343b2853f062200641aa84068033002400c82370a8a177429d81950d9a0c4489a82b90bea0d0445040198a8a14fc00c86df0bba009414f46df84820066004818b032a0c4437080190dbe3dfc26682810dc50ba611782e88fb316843e44337859e41ba16dc2db005a0cdc38e4037909a32e401b8cf68f832e0482b8b228eef17a43d385290bb51dd67e68337812a0cda3adc5470a9601d42be416b908e254c0b546bb8d76305c163451f9656147c1e8474184be0382389c0091305038e37f80e28e170e1c45546e38bbe0a62370c0091f451af68a183628d271a4c4c54115826e003c3bb803d0bf1018e0318114880313fc20046b7801e3e5c31446ad80ea01e429146939f5a2e0a333c1b30f5e27da1b5ce0306d6381a034c1ed00d100ce01d80328cc704847b0465f9da2111a32dc6c10d762f72327c667110917ce5958c6a8be326445a983f7172917262e488c28b0308fc3404477a1821c4c23b455d8c9e24ac2ae45679f5e1ab21e5c775079515764a6897d057a257a296c3b5074a081a239c00909fe00fc03e855d21ae014c08743d384aa3242155c1df0dc21a4c15543558c4215843e4415b84be0c442eb85e702b50bfe12f8311101d081e2b38a110d6e28544f78ea50eaa1d144e483550bd60bfc12f893107a606c4239852d040e17cc4ee83e5141e162c29490572216167c50d865f05923832296c2ff06aa0f4c4e48567142217ac12f893113de))) (q (ReplayFast.packedGroup 6 0x15400285410b4610cc20f83bb076209c42b08793016606841bb40058bca01540448133073e0a1c14885990172023405580051c8502ae6888de31c4e357401d80f111f63b546e6823919b500160028cf91af2058425585d4800b002468c81610076001437b86f90df61cec3db87170baa3a3c6f884c50dca033a046c05509fa179431391651006299c2a8851720123c1c044813305920a1c14880b900120aec294842d011a02ac20f83b108de106420981951ef902ae004825b0766430c60e8a0306020292046c62709fa154428b842d0a32459440180550266002420f83b106ca11bc0ca851080ab022409985e5050e0a4405c80090c4e13f420d808d0aa23c1c28c8495015604140ca805502ae0b4406685ad01f20d840d3803b1a2903e687a814a819b0734099862701720a4404682870bca13f42a884950156459428a851900aa065c1e888250012106c7838105032a02240ab80cd00ce200c16482bb0a521bc412d8239014a03e20e6c1330c4e0a4404685e509fa154424a91650a32145c401847d01120b2400482bb0b86385444a825b085a18dc0e8405581720a1c09985e509fa189c20d808d1e0e0a442a88519092a02ac082812f00ce145c8b2880308fa022416480090576170c2948055001a00bc01e824104b610b4732863705a2073470a889103a30c6c40b90ac839b07346b4814b9c8e38f40a58de8839b299c05285ad034f0d843c68e2b1bce052e27c902a814b068c861831b036607b458d80a50b95041676c8f39056a0192055d03708cd0196004831100ca028c082408d80120c442eb802502b6106c0998287052202e42d1825b04ba052c09089d51db60dcc1a686a31db20ad4082802d011a02aa0a5c009062200941648287052202e4313856304e203e4143829100120c4401281d106be022409985e50172189c27e814b06e63ce40bf850d060e386a0a5c35f00120c44385850d1c2636a470784ed1bc1022609984a1036a0a4431384fd011104ce148862709fa04cc0d381b5011324ec0448eef0cf2052c2a887090ead069e31380b905220a1c0d384fd0aa214640e68515001212b42b3879d1052451a0e6d1650012307481b839b02d5069e00483110bae00942a081330bca0a1c14881d1034e09bc1e58e16834f175c09982c900120c4431384fd043a107c2068771085904ce004831105aa17940e685d7004a129c2a084fd043a189c20d82c90576170c294842d0bd2181c4ea8121082e0dcc09981a70cee0f7c0c942d58c4e13f42a885190a2e07342f28009085a129c235816a839b179427e862708360a1c1488009036a1b6416f855105aa05d40e684678b46197a16fc1b500120c443bd82df092d105e1c6891687bf0f7c8058c308813064c2ed8676879721940dc40f99c2a03e46f48e3d1c8e105c6ea439d89f21fa2183cc8d1ab616ac6d443019ad607fc6da42d788de0e7215cc1af035624da019c03319ed05c618082d681ab035428d825b16563cd41b240d58b420c1c06a85810d960f2c16c864708120c1c0b8835f057240248b280d506b20d9428c8467176a4512233c827072d0f2e18380d5047e00821cbc77f05390c1e0b8835f0572459412f8311119a10ca0b8c0d50d9608f41af82b922ca097c188853b007a1d1c8a385ad02e213f4219807b0f8a1d242ec83b1060e01fa0b8d06500a6097c29d8311007a028c11f868102e20b5c88742b981aa0ae41af85450bb90ae612f831103361b2c19a823f0cf5035606a82b9072b006409b42b986be168415c8397072a108a1cbc0d506be168412f8311024e0ae41ca91651e8204dc0ca853b0d9605f41cd83970ce6109a1cbc41905b210e40b543958d9613f419a86710f890cd612f831103360cd215cc39701ab0e5418280210d9619ec12f835f0572065441380d505390ae61af825f06221684093876b1e820e543658305054645942cc865706ca1c0c28c80311ede13bc01b909b05720e9426484c2872b3d041af85a104be0c443b59165024e1b2c27e87c90e9214641ca85a106be459412f83110f92146427e83cb0959049e26e84e309aa049c8044461847631c2133c2670fe206fa223c4031d6110de23388230e563d220a9c52305d901ae03581528867168c3ec4421844e230207fc0ff0539013603a8079009910763e486251dd50ff608d810480b707cc02d851e86372b4c5c38b7b170226345568b7306362832158c1b505610fbe38286ff0ee10e8e004884707b20dcc1d143a987b20e8e7d7826083d7297415983a31532002454882a911e205644e78a8d05f21074383874f03d641b21d1c5e5001222c442141ed96420be450541e98022006c0f681e887132cac35443839d92144a1b4c77507690c2634480e10a150aae10580c8842f13e463141858c76241a0bfc185108901ae12f806a828b05fc3e1814482ff23c41fd821706fa0ec452d89cd092a05fc545421787f623c42cc82a914b627340ac8a8b034a1f0c54a41a59e5e4294795417f876a0ec404d849f0bf62a520acc4950aa90516478814506fa24f449481ab0b320aa41c28947127a24a44a788f71e5606943c84145927a23c449483b50762026c24f8495129e17ec4a340ad815a296a072c0090622028c03a80db0c5102b60a280c1164e00244bc8369028a02ec0048311015a0e8c03a802d00ce0e0c12d8aa50712) (q (ReplayFast.packedGroup 6 0x2e040d780c5064a1d543e98781170e097c5b984e520d2170c47e80bd0b1603b47cd892281db11f419984d90869037612f898d16ba0fc45c0409d863e0c740d7898a810b002442387c3163e2df40428b77170a120406e8a0901da06ac04d809d16b103765be800913120fc44788b58813b02145bb8b85163e027450483b903490276004884716fa26240d880dd170a11f40428b77073e12845048b1f01da246c0d2809d1d8e1aec2ac84f707ca0ce4737838081bb037424f907f16f906ae0d585fb034a0be41d38ec6810b03740428b7c81bb00244c4408581ba021483f4225803620920a9c311007a08e40a9421f8b3e0124197408d811a0b041618ac0843b0c0c158421783b612b20fbc49f0b8d07b601e874083d312b42c581e9007a1d1c22941e980321b343fb84ac833336e47278ded033234720edc1db069e237c00c41db83da096c0ed81e883db097c29d916511be20920f4c25f0f4e07a40ca861f1f260c4c85841e984be22240d383dd1eb623c41b188df02ca0ed43b7837d034a0d5a0edc7a704be14ec3f181d700ae10140fb41d18b063fc483d87510a1e1f320e7c437094d073601e835f0d7906de29482bb0c2a102c06441ad84be0d7c189836280230024062801102de25c2062c59909d2097c51e82bb002222cc5908971018a0cec27e84ff035a2c741ee81cf071233843f18b1b0d4640448828163164506b6268825f07ba3ebc0f381a991da3382062c25f002225c45908a3d1eaa166427482bb0f4e1f8c7a38273018a07a40f78b1d07ba0fc41e78b17070e089401881db215503163d386ef15ce097c4b8811f05762a8c44480c5164618ec35a81b702620ecc4f681a9027e1ea43cd87df035a2c720dbc7a70fc62cac12f811f04da01941ee4011947a0aec00481cd036e3e942c581d10022451c09b41d180123e942c581d100ca18d41ad85210fc506de00481cd147a0aec161850b00d606dc0e8cce111da3e520dbc1b70b1a04da0dbc1cf1492162c7d783d1032e141c03087c3065a098c53881b7138d073e08f86ef216a073c3d386350d51073634982c30d1106b6247866b035906a60d481af13d9071e2e783f707f22b820dcc9651529069e2de88fc834316640b9862b09d2161a0bbc92f12e226340d2898482d313ec10b405b9f5e016a0b1c8af0d3a27b20b0d00f1b05057e29885350191052e27c8e8e826b0f8c2df82a8826707bc139860a8217344441f81b8820b057c69240f99c16012470340cd816208ba055c3030481021624a817680f715841da405198d2327c6418c54809300140048311009208f409b8765046a0a3402880190ba23bc4239826105ba3b24443405189fa01442d090cc80a30124002823509fa04dc18b876500120f4402880750afa095c1308005009213f414681370eca0c5c1e8805100ea15f4781823d00120c442d18541086601ec1d282c504e2106c4ea407b800a01243b28137062e0f4402885410b46117c11d84fd00ea15f41468f03056208f403d89d5010a029620d83ba811b2b6c15e8b348113345474f8cfe810b081c51f841b02c501ee004831108660014024823b0b4613f41468f03056208f43038271085a0dfc1da852d043a129c386816280a301240028137047a002427e85530a7602142a8404980120c4400284fd00a2012404d81370eca019c01e81d700fa450c0ca853b0bf217742f78f71047e08e412b839f082202248b2820f09fa15448b285990622023403d87490a210236002829706a202342d680a521ea391c47d8dd4814b2f2c2bc8564811b0c4400284fd0a52239419d8e03014a37ca044c5a308be001427e86210a7e180414b404980a2001427e80490a32154409b8519085600642a7404980a20122032c76507a10126004800509fa01242ee853b0eca0f4403285510aa6021628b842d113e12b2032c0090032260a024c005026d00d601a804880ab17b41ef405180120c44002813700ea01e402885430a96189431083a300aa0e0c3428355076a02c40b44055800a01442a585430eca002418881c7048a221c1304051800a04dc03c837300ea1d941af84fd00aa1504739857d0b42002418885a30f9200140328231005a0494028856280cb001409b8009062213f42e1852900ca06d40428ce11f26275409287050bd2106c10f83bb058a28fc2048206810b00240028065036a168418885a30f92117c0c5813709fa022414582410786021430383ef00a2087a042c4fd0516155c2cc8009000a0dfc3f185610c02312c1cf882b105e1434042810b1a21022600480050eca168412b83110b461f2422f813709fa018413887710e6a0dfc10e8297047e0ed41d283b70e1a129c70240658b42002418885a30f9200140c5876509fa04d43a684f30f46046c17782710926026411f829680ab001409b876500120c4427e8f010746163c0f290cd02fe0984208825704522092002c4fd0c4e002405c80051e02015404682870a9a433420d851904c202ac3068251047208a40328075074602241da40659db20192055c00900f2135c2088042811b00148ac40558c4e001402a85528113001400483110c4e13f42c781e50b5e05fc03c87610019015627e8009000a189c2a685190752189c27e80050a9a14640f280090bca107c13086cf1f5e1cbc2d783bb076212a416b400580120c4431382c90266) (ReplayFast.packedGroup 6 0x3b620cbc39907ea065a0d9c335036608a41ee420987f20fd40f341fb91fe1c4a0cbc3f7045d05be0b782d480b739a402d40ed8b2a03b20c3c319102a00c208dcfaf0551042e20382a281eb03d42fe87590d1a16c2070c25b0142151c09b818b06e627547c9820f0d4603840858237111e15c2085cf7f1ff215c200fc10b003e0dea085c01f0097104409b401f803e0dcc73984110ec9007e03c858b003e1f741ba8347021606d410e8209025a02a400682db05260f1c1328417036a012a085c37511da0d1c3d3858b0b3e01e408d810b03161d943b187bd030e103c1c6838f014610044938265051a42ac0184187849a129c1378427083e0b142e184030e1a1972085c11b0f4e3e142c5859f00f2007c097810b032e104a085c58b00f2007c097812d05b603bc0548293023603ac1ba83470fba167c00683c70a5a03cc34a84511ad6392c855818709d607ec085411b86ea0d1c3ee858b00f2007c1cb811b083a162c00f8079072e046c01187dd116e0dd43d38f8504b61d8c1c38425031610ac13d442f8b3238246e380d31aa2235c66a442b847a08ec1dd82f7051a121213dc18b04f642ac0bf4425801a04bc05483d9101a1d5c149829101d2090220ec1970eca0f1c05483b50526099420bc23921561cd2209c14f094e1d5a208c0490151102e62983ad193510264f3835711e6206a202c25502f1059e06e80eb000a059a114c1af045100ce3f5803282cf0dec17a41438076050a076c1670b21002600480ec8803059c4a240bd801202f204ec0090139054e004815287df002439c4177801205da0b2c00902c9069e00481a6839b00240e6413382ce04ca15cc00905710fae0048692877f059c1df43cb80120f2a09ac00902690f8e0b3841c861300241844145801205120b5c00902d5038e0b380e287bf00247d241c78012071a012c16700490b6e0b382da87bb002433343d982ce1ab20b6c00902d90f5600485c8879b059c314417f82ce05fa1e4c00907b90f160048508821f002408740cf8012033a1e1c009082109260b38248832b00240ca412382ce048a06dc00901b5070600481c08783002424643b980120f8a1dbc1670d910ea600485e2873300241e2420f82ce083a1cbc1670de50e260b384428707059c4384381801215721b3c0090a150d9600488f686c3002432741938012064a1adc0090d150d5e00486ae86ab0024410435180120f621a7c00907d5027e0b3809e869b002429d4341801219da19fc1670dfd0cee0b387a28673059c3b342a980120aa219ac0090f5d0cbe004887a865b0024259424582ce09120a7c167029d08260b3820883c7059c0f143278012450a18fc16707a90c6e0048f70862f00241ab43138012312a057c167015d0c460048fa0860f00247d840a382ce028a061c009018500b60b3802c8603002449442ff801224f2177c00912d900c60b3803085c700244b442df8012269a16ec00913410b5e00489b685ab00244b842d180122632160c00913010ad600489b4854700244bd428b8012263a136c0091331098e004896084c300244df425f8012255a118c009125908be00489368453002449a4223801226ea10bc009137907de004897683cf00244bc41c3801225f20d6c009126506ae00489b8834300244bf419f801226ba0cec0091359066e004896a82fb00244d8416780120c420a1c4c90b6d049e17883c907650456366839881e72f3423c40a580121b8405280f30e25029605c81430476062c004853b022a049c18986e102ce0a3411e823505ce06b43d38889018a05f47c98e0322820294224417d818a0ecc7018ddf1bee38646d083671be9059e11d829d0172050c00483130dc21e9c3f18f9305ee108c11a82e2828702e40048195062600fc18884730092070c10b4127844611cc11e801881e708d440940ed849e0982070c0490f4d037606e80491111037644480dd04be08fc2d0867d01c204dc01e9147064d0386444823f0cfa0bfc8b286cb0546168407080ed095a3ab438e8669031e03ac7e740ed893e0372070c4a301bb160411f819f0092167a05ec0bd1319031e36580e1018e1e9c2d287dd0b1207dc25640c7861606bc06e80c5064a1d643a887550fa603840639165095a097c19388030bc23bb434040c78a521b2c12f83271f4a01240be8e9d06ae18dc32485cd02862d7c3a785eb067e18742258b63018e0f040c4842f08c5038606e80e101da1b2c3fb86690c8e01248b280f3093e0e6c011877881e71b2c3fb8049084d03b606e80ed0d961fdc02480e1060a1a8c2c5829f08020672076c6cb0fee012407083050c921a8c2cc84e90b16049c164839681c31b2c3fb804920210376365859909d203742c587f7066a1dac29f834103ce019206ec59909d212b40d085450a7e066c21284ad0d4e07da05ec0bd0d9a097c47e87f70a522e04538825b155a0e242668ad3099e019c4d540d7892a03ca05ec1af018a0c943ac87a101ba02f45c381af01c22dcc12f8b8111fa0f34786838508fa035c33489531f1621f2070c25f11fa3c340cb84950cc502f606e81af018a0c943ac874f170e097c5bd8b8101c21f0427288fd0242059c05e8a0d03563ce40768762835741941da80ed86fa05042018edb0846170c3bb40bd817a1fe2070c0dd0ada03b421f80bd84be02f407088fc81db06d42cc84e901ba)))) (q (q (ReplayFast.packedGroup 6 0x4dc00c83c501010056054800f800e003c00a9141002a07a4062803307d20fb40f3403383d2005406283e903d2031400a803307da0b5a019c2c300d5005600a800f095a162c0324015802a00cc0078765095a0d3423d8762802b00cc00a800f03d2019c26d9001007228fc18a843a806712b42c581e9006614648b283e28067003c03580a511da034a007c015069a0654256807300660f1c006807d001e0e6c839804a801f136c269838d0ad20a44143800f02ad01f6232843b084611ec21c837e80670d34039809b00fa0d3400a84ad006601cc04d858b0576167c3d383630eba3e4c224409b800e006408a4073895a162c0038073003205ca039c16b006612b42c580a500e60f3c8a480a3013602f408e8b5a817b00cc09882bb1d4a1d4c3df90570d8e0054103844f0582031c21d80bd113a170c16387771ea62d5204dc4ad079e01ac0198131002a06cc15d80670135028e0358033026200540d982bb00ce022c04dcba116ae2ac429b86c10b96077c1648ad68067001c1d2834d000e00cc00c807da2ca001423d404b88e2107a019c4ad014a001c84a82a100d6080411682c900b500560b6821c800f0054019803d000e02940eb80dd0612069c06b816d0792012c002823f039a059417c91328097035c0198007002a00f403e8053069a028c11f82c9001a0a7417282bb02da06cc02583df079230c43ac874f047204f406e81a7095a1d1c0ca809b019e0d8c3c69009085a0d2c3b88665062e111c22040d7800e0054256803303b600cc0038015043a0f2406e81a7007a0c2405281d7047e01240e6820505f20592025c0070066005425682cf11d601240ed4015806600f4003807d00a607b2003c119047e001c025804911b9001e11f804b000e00cc03a821d003e03743d387dd047a054c00a807f0796356a00ac0750162100400a885f06ea1dcc1d840078066012c3ee837500ea054c3d3847d000e027e47687e2800f00cc119823d0066012c10e801f01ba027c2048006813f08f43d3821d0366037404d8e19053e08142e18df30e521e1415f81b7216d012e11f80330952007c0258033007a10443d384a9080204bc00f825b01b603f404f8075025a0cb407f80fb0fba054c11c80ef047a0aec03380dd0136056c2d2903906ea107c35984db01d221d406b8e191a2213ac6ad40d793ce0d5c439826508960f944738b2e8097096c072403381ae012c12d8033026e035c1648ee4806708fc01940cf8792109c24a820302c900ce09b80d7000a08f406e817b0066033c64681d30276044205ecb2317021b1c05e41119b5201bc6ad4033826e035c0028033024e09a409b80d7000a0a7413b8f391db20b3c804817b01ba026c11c815505da15b43518e17094e0ebc08887630499049e09b80d7000a09a40bd80dd0136049c11c8427094e3b6479c82f7075e0bb43b186a3049909a638181d30cc20a241b68c9c806704dc167823d01ba053c84d80330e05074e646836d1c2900ce06e814f047a166411c855f0ab600cc1ce414f834602f459140d786f6074c1bd813701ae08fc16480b902da0c6c0a7869118c9053e03580d786f604dc06e816d029e0d9c2c580d7103e0d941fb82ea81af0b241b3805b059e026c06b823f2245035e15d8a7114aa271c37885fb0a4e035c534414f826e02e40e9814e849b069c1e481651ea6080e2fd831683a7037409b816d019e0bc476c81d2829f08fc0a741d5991a083470c41d38fba180a0a7cc8d1c3208346ad40f3894e02a40a780f282bb02b44fb411d87ee09b2084c7ff1dc6089c0bc410796c205e2053c15d0dfa1bac2bf810680170574053800b0f0d00e604080f91c1235440248e0b023a33548a0803903aa093438886610e4e37cc11b8dc70212421a01cc0491c1638246a88599007104760248ff6807300e40ea88fb0e2a371c3db82371d1637ca084c24302f103e6644802f8102001e01780071c0e38242ce836b010900be0038e071aa203e4069830907aa00bc01e81d31a1a33542178719046e1bf437581091be503e607c81d707a60d3412d88ed1e6a136c032882481f30f4c25688ed00c9001e0038d5101f204748a08e0919aa09a411b82031b8d09a60038d5101f204741748240823b047403f40f99c0e38242ce835f1aa209a46d180d3087a1ec438d908d1a19001e1cf8d511c12001c06980f919aa080c6e382e987fe0dd2101cd511c0e167410187b30e4e421c121885481f3381c2ce839f0472371c686803b11f5001e7038e09073e3544134835f08ee33542ce82391b8e080c2ad80070f6a3d3c12186d51bfa10f45958da2810308d46e38e090ab608f411d8cd5228237cc04080f90632167470380491c160ba474c40f989ee13c407c4319847608d46f98dc701023a34174c7bb0dd6029c6864017874e005a16dc20d1b6d04c63808b270a3a1c040988b2685ab024400641318da2007c1d440af815e04c2162c6bf05d1039603c80e4830f0bec0c3427b800a3222137c2f9064109963748356849b13e40ea84cb1e4905ee0ba817b000a01d403c812d01520e8c18186b6816f0d7c0b682f506be05b425080b705e908be0b6873c82f723c417a816d860601de0bd81b500ee05b40ba40778d1e02e40da8f15045212b4055825b00ed08a6250817a841f195421641ed8e8e39ca0bdc303127605ec05b84ad03da) (q (ReplayFast.packedGroup 6 0x1dbc1bd807900ea0dd40098023012a019400c809f0049007e017837a8017003c0008007076a1dbc005801506f601e403a83750026008c1c58027002a003c000801f114a40e2013c0011df20c7c00a88e88027000400a87a7003e0efc3b9400b801e005400383bb0f4e106c76d8001003e003c00a802706f60dd400383bb083603dc1da876f209e046406480590b8611f43ee87a700161dcc2da832f0026008c41381b90726426440d803312aa191403940338002007c22583e514f9009e2e1800f000e00041dd83b5002a1f743d3800b003e04643b7841b06f60dd402c80f7004e1dcc04a8091001a209c701909902a1009e00a87a71db50096000801f1b7e0e041f2808c802b0054024800f0002001c1da80e10a96096c12e86971e06168c2d082711062009200ac4110001002e00780071565000612d80150016000400780a100921e92005c00b002b000409b806700720054062895507ee0e02005c00b000200bc09b400b804e002c00a83630189009e0958605088a00040d4400b800218d40354001801e08a400780070ede02e4013800f000e0ed4019837d002a0b24005814f000223a412d804b00ba01ec1c38241053a0a9c13c80310a4e1a5a03dc2c9001e001c1dd80b9004e0ed4019825b009600541be8177029e068c23e81b30276166417882fb00f620445908b1d11661cfc0b1407b81720aec00a800f073e166419287590ea21d3c3a5807711c22bdc5548b79140a3d7c137818503a217140df4077834a3e9c4f0405d862e0f240d281648097003c00381f503e6016c26d82248003005416480b9004e003c00383b50066053c8b2900900020bec32a825b085a1dc4214842301663b941418007017200dc013813b0096117438887190da61bf4044810d01e2365c74f8de680970bc400380b9002a068c164802702760aec007839f0b3234bc6b88cb91ade096c11b842d0cb220446a085e9059a091c0254001802a402400380b9004e003c1da803302760b24120829d04b6168c2d0904f012e039c15683bd0ee210a421180b30002356c6b886611add0006007839f000e166422e87110e321c5436986fd0dd61edc89080890ae6078426380008067001c1828093043e21b2005c00b01aa2222005c00f000e0eec1da80270172108c01984290c3e002c474825b06c60dbc1a6832700ba090417d886b001a0f1c06d405d801e001c1da88530246413a005c007017200dc00783b5004e04ec1648015073e166402e8241053a168c2d0904f01ce0ef4059878d0b5a1e2c471814b098e1c4438c87150da61bf437587b70986000468f86611a21000600580010686383a02ec01522ca001c05c80370592003c1cf859905060bec32a8237085a02cc3c685ad0f1623ec6838ca31b8900ce0078007004e108c1da82c9002a0bdc17d8101006645948048771041d00ce0078007076a0dbc1b1800d078e3d6a013c2c901720aec00a800f000e170c00282870522090412d821b00ee06cc3e185e700ba11f424a841b004e016c42987f7076a1f741c486b306fa137c09e807b112600cc04083f716922a545e98a3317922f6c22680f48103098c0d58261034217b42728618806706cc04083f701161d643eb8325006641a40fb408b8f421d3c2608f29089e05f2040c1b301020c9417c87590d4228a2040c03314b62a945618b390a6e077c2268dbc80f706cc00a82c901720aec0038181029e1bc4896817701be01ec39b8759064a20441258aa280f71d3c0c48f2916d6045c566402781720a1c148800f000e009c1da407394b62a945a38b49167e2b0c5988f8f0c7217b4273406b8f4e1f8a02ec00f000e0eea025c30b0fe60272019cb4707ee070a013c00704b6212c120401980fa04da00ac3530b42005400c8005084500660038394802b1b3424e81e3000e006400781370c4601ea007c015001e3ce401987630959005600a804b06f50056013800700ba1dec148801480bb01cc01382c9003e01741f782cf0326012c3ee807500f204c403582bb006606cc1038c310ea21cc4079841f076e100c194873304b60d82039c04b111101ae035835a80bb001c01983a48097012c2d0803300e605ac256805d0ec6063c7e740738822009a025c027000a0052013c04b026e019c039801f004e0f1407c404b80e6007c025407d80ce00e2019c033003e01f4039406b803e01aa03ec0330b1601f40b9807d00660aec05c825b003e003c035808106de007c035858b0b3e1e9c0078b5701162264224879d1ea610fc25385f28103001c150840b041a425203ec2cf017200cc00f900902da003c2c5800722ca001479c83d1016a103c21384230482129c257843906b100ce03e82cf0592001c2ba803304820bc412d830505f602ac15d81b3010204c4103831d0eaa1d443a987450e621d2c3df81310b320d6c1b083ef03261ccc0ef8f8f171a23bc1458b9315fa446c247863b1ebe0744133866c810300cc2ba8007015606cc03e82cf05920904178825b060a0bec15d834106c2064c61886c10eb21d443a987070e621efc04083d707e20b7c0d682e3078212c41d6866c810302040e08ecf05b902061ed8a1f160e0cf45dc407d826e012c47583c5005d01ce0078136809704dc033804b0071019616a8400806702e4019404b800e00641e24033826e00cc00787a70102454c1e24033800e) (ReplayFast.packedGroup 6 0x4c07285970129009615d8059004a41940eb805300260394093859500c2091413e4061801e0042012c05904160aec0e580610046009416182bd047208fc03f8e19052e02c4200814d04e619bc55d406180b20aec83740598576012446f4055806641ba025c8250179010643f828e807704ac0594033826e0084024829b01f60dcc1528696805f0434009402788da0b82007c02700960d7c0098023005e0b0c019844f20ae0fdc1fa80dd012a003c2418f1d002900ce0258023005e0b0c04d8013004e06cc01d835f011a037404a80d90b2e00cc044806d0b96077421884211c320bcc02c403386be003c04a8013079e0df478e802701ba012c0d9802f0066170c01182c318621d643a7803b011a0fe40ce8f2b0356010417782f31f4e3cf470c404182e2003a019c023058600ec1af808d0c36015407a836d059203e2017c35f01b5009e1af808d004e0d7c05b800f005e02ba013c30305760ac2012c2bb036a0c3c317833a804703ac0708023066e26ac16787650a92027c1244023808201e4040807b00e6037c07080eb010601cc04381b1004e00cc0ac87c3019a033c0118061004a112c16288d10b8601ac17d82f68107010403980df00f6038407582bb00b6025a03cc04100e623c406f404180f2029402083fb038614cc06f86c301c203ac041825f0bda23c43e18231019a068403081f70896415434d40838082037c07080eb0592016a03cc04107f6037c07080eb05760e0402dcf55227a04dc08e85e70d2e0084341404181c203ac02082bb12aa44f408f82750026079c1f9813101c23ebc1e7838303b20aec2f3826a808305740f383f302622d1c04d80a50a660384075801322a22ce42f5805b0c2e170c02087fd0d2e0a7202dc0e1079e0df40f383f302623c7459f87d70e9e3cac3e18b488083038402d804100ce0b2409b4041814a2d1c29980eb007203dc009812f00f202b40f383f30262026c0708f1d22a203640c88b3f167200342f583d915da0c34320876d0b8617940208b49000e166c04140f781d60dec075803903ce0fcc09880e104f6004c8a88faf0b2e03641a4869705920a741bc843081e73ebc00940eb8222082407940658042075c03240e78b66004a071cecb1bad029608d80f680cb169c009403b8c1200ea025c11700960fdc03240a1801e0e1404a4069974e012489a4061868a04942008376807f230400940218042029201dc537020d00c63fe8012802f0dd400b80210a060d74318829b084643ac20080c901a614942e081490121005e03e80170062184c30a8e50806339143088e48802f01f431880170556391200bc01700fa18c41558d1a802f01f4010835f007618c414d829f02d23a3c38887190ebe1bf43c4902708ae10a41558e4f1c7e3b0c22d840f047e38e400b8ce6804300840188067052600e2018c23d0042140414980310c1200fc14a80e301ce3a14158818b00c23c0c7a383390faa07bc034833f014210041fe841b1ed2105407589e71c32185470a40eb8c1203ac16181030226185408289628227044c72a8533010103ae07b80eb02260462075c6090c2a112c13f89251c320bcc52640e38062182404b838107f6255201fc28d004100c6010828d00420a5401f823d0a020a4c158818b00620184778811f1e063d540738653038a3a140fe87d501c6028420083fd0bca21cc20a84850912385a050c391207100c6119802105261d94280801301d6175c0014021846a08ec05c803f004201d40188299047a108c0658697050a3fe405081d903161d9409982b680633cb41ec8f6305da19340ec82f71df200c2010c0b9047608d414c823d21d610043bd84270846062c3b280cb0132103c20c8121039e00843fa80bc826b02c41b4412b828a03da093c22b110d017602e8b808247090c009405d85a20fec042401980ba0fdc1fc801880bb01741fa81aa823b1d940bf411b94b60fec17f411987f60c0208bc3f907ea0b5a083c15f01ed00060008106822b00042024111800205ba087c0010235043600081fa80130004004408580020212085c0010571042600083ea8203000409a40fb80020e8a07bc00103d503d600081c681e700040854029800200a2075c001021d03a600082d281cf00040de40e580020f0a070c0010771037e00083a881bb00040cb40db80021cf206bc00109690356000888c819f000444b40c78002449a062c0010d71030e0008354809f000402740bf8002214205ec00106a102ee000834e816b00042c740b380020aca055c001055102a600081e4814700048ac409f8002403204ec0010f2d026e0008f7a812f000425b409580021c4a049c001062102460008306811b00042a9408b80021b3a044c0010569021e00082a2810300044fc407b80022d2a039c001168901ae0008aee80cb0004111405d8002085a02cc001161d012e0008bd68067000446540278002233a012c0011675008e0008b4c803300045ec40158002067a009c00102f1002e11f800a801f000417a400b801602fc007803d0176059c09b400f801600f409b8ed908460b2414e81091ff1002e005813721e2128c24f8239001e179414e400f8186021c18d83e1062600042f282c901260f0c0fc828080171f0c11e90f1094603ac55f400780021e5c4f383fb06ad0006003800f1e82002c007800700020ed400a87a70232))) (q (q (ReplayFast.packedGroup 6 0xbc0008027000e0bdc35180631f25003615d802305e201643a8874b0eb21d3c3aa8721060a00a405c8009047e010c11b82fb1db23ce409180050a52109c211847d080606cc00d80310f0610340068129005a02641be80ab0176030c00f8141003a09bc7fe86e71ebd0076074819a801b002415d802305e201643aa8721059214a40ee8e69001a006200dc005016a022c2118427059202a43b8801d007e00ac00d804a805700fc12c401d822a0de416c801d0055002619b8008802703b40094031a2a2004a013d12b0025005600a8d54803f005410c4017802a355a006c0150425002e00a821480130024010800c8013002c0048003056200e455f8023002e0bf43dc82f90cea1e1200bc0230b0a206a006c003026d002e001801e8013000c1bd801300aa005c03e80090ffa0402004c375004639a40c1805b01660b0c04940078026089c17686a501cd000e01d8003000e0024167800f0172004c005808f047209440068031007a00d42f28015053a439c07f82e1004e126c20088f9018900f602680850a66042201ac0b900060b3c00380090026002c018822701aa00e2018c0151ad900be1d5829c801702e412088c1007a00c4005802e8063030405e402f918202e40178287007201043e5814d01a100be00a88c1053a140c0e480411ab500261648e6906ea0192003c0150006019c05c82bb05e20a44181802300b21d543908211043207740188009002a02e40038d68801300546b84007859e183c0484003802a02e400180091909000e05c802f000600e4120803501820a1c76c82e70f86001a01ac02f00060a1c2f28034807300546ad4035802a02e432582cf031a3b64173837b002a02141d9805d1ac638642b780c4800700bc00980b90a06000c14e402f81720a0c148823f046e004c121802f002a313c230805118de31b4630877d18bd00be05c802f007200d437380151a86351c67a900f1a7500e600a8d7f0dce351201ac0151af2352c0b08cfa805f00546528cbf196e32f48078cba802b00e416780530472011c01a802f00ea001402b8015039601b4486807312060e842dd402f802a05d4029802f063601141649160808b011c029803500f2011401785e50636003c11c8057002a0b2476c83790d61014e023803503960904004806f00e9011e00a81cb047e3134148813b1d1e1c443938013048608dc01a805f002a014c0ff804680bf01ac03882cb00be004a038c1cb00d600d41488015047e313409d8e8f0e221c9c0098243046e023402981ff008e005416486aa80d7004c1218015039608fc6268237052200d40b48e8f0e221c9c0354035816600be01c8035005e08fc037c005008b015c14e402f802a04dc167802f00ae00d4002829c805f0054017835f046e072c0098243189a0a4409d8e8f0e221c9c029802305e20aec18180590eaa1d143a882fb059201bc02286ab008f00542dd8db9210e331a022c06f0616032480d8071008a011c0d78cb10dba28ec09f89c0806b00bc00a837a805f00d4017823f00ae072c14b402f806a08e4164802e806b00e41cf81cb00ee090403d82cf0012086c04680750026089c0118085002a06ec42d80c9045e2bac52489c7191a3864195863f0c7a00d427a852b0c763a546d84077846e01dc04682cb005d01de0e582370026090c00a8291189a05a474787110e4e01ec035807680f70b3c0074077818e0b2447f405f84aa146c8b0805f003a04e202bc0770092004c02b8015039600e41648ed91e720eac23a82272256090435186a501ca3b04157844505ed01e600a81d480d70054029820d00d501de009803903960a1c281801500070b2479c8ed921d6108c0658ff9000611d40c380e7083214940f888d880eb01d40ff82da80eb00544854073802a326c0ff8db880db005442e4057850600e2029cc531936421c6404039802a04da01bc2570025005600a80b3002a04aa012c0db06e600660878012802b019c0e580250046014c0098039032a015c29480fb0092023405f804f07760ed409d860908fa0df401b8571053e025405082f106060bec18290b10b2e3ebc34f81b31d1e1164199858d0e321acc214878906461d543ac87690f421d3c00a805d08ae0cc403b8b74802b0dc406e801908aa3cac1fa83f70029015e029807d00720cdc03040398026014c01280670072082c02b8243039601cc069405780ce00e4009803306e63ebc0804053825e00940e58013059201b4120829100a6015c0fc87ed04a60034119819508d1014e16781cb004a01b4120829100460c1401482830026090c096812f1182014c07d80a9026a2092029c1cb0276066402987c680db004c01281cb006e093c11b8075053a01243c7845d225e44cc896806d0e320eb405340758026089c1648287075501ce127806b9c9e038c67340538046072c2ad8ecb0c5a33c40a3879901e216a438887170f0e1c9c3d582210fb63ff2020c02306ae02741f38040804b00940338053007200f403a812d00e6014c0128067007212a420080ef00f2012411c823f073e0b24011806b03961e3c897806d0f8e44cc3c382f9028501ae0098067007212a4200812d025e094c3f080fd00d6107a03cc053004a019c01c84a9080208fc875829c80e701fc1e6801301b202f2036c8791c9d01ae1ba83af0c85016618e903b0215014e832805303ae) (ReplayFast.packedGroup 2 0x4c0338195004a00dc85881dd08b2002c35987230dd9001e001800120de003c0088085000b00542ce80168007000c051800180120004019800500fa0dcc0798100800b04dc000c2cf001200040bd81b306e6019c15d85290046035c00c87550e42007a000c00902f60b3c79c8ed9001a0024002829d0592)) (q (ReplayFast.packedGroup 1 0xc09b40018006001c14f85df0002003c0428003000e0a7c02480610009001e00380490002013c0468529060606cc011823705e2000c3b2813700d2) (ReplayFast.packedGroup 0 0x10042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23649 : (runProg 6 (evenMask 217) (s23649,get4 s23649 0) p23649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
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
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h40 h76 h84 h86 h88 h90 h96 h98 h104 h106 h108 h112 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u106 (R u90 (R u76 Z501 76) 90) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3915,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z974,Z5149,Z974,Z974⟩,⟨(R u40 Z2055 40),Z6283,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u127 Z3061 127),(R (R Z7646 u34 34) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4366,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,(R Z5289 u84 84),Z1287,Z1287⟩,⟨Z2351,(R (R Z6783 u34 34) u98 98),Z2351,Z2351⟩,(R Z3228 u118 118)⟩,⟨⟨(R u65 Z450 65),(R Z4636 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1535 86),Z5677,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2576 113),(R Z7064 u74 74),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3427⟩,⟨⟨(R u15 Z728 15),Z4859,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1894,(R Z5785 u112 112),Z1894,Z1894⟩,⟨(R u63 Z2821 63),Z7291,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4034 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1045 u22 22),Z5169,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R Z6538 u34 34) u98 98),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨Z3099,Z7708,Z3099,Z3099⟩⟩,⟨⟨(R Z268 u22 22),Z4482,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1343,Z5446,Z1343,Z1343⟩,⟨(R u106 Z2392 106),Z6878,(R u106 Z2392 106),(R u106 Z2392 106)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4720 u112 112),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1629,(R Z5715 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2634 113),(R (R Z7163 u74 74) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3510⟩,⟨⟨(R u79 Z753 79),(R Z4879 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1926 40),(R Z5812 u112 112),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u88 Z2892 88),Z7332,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4155,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u86 Z1127 86) u118 118),(R (R Z5243 u84 84) u112 112),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R Z2237 u108 108),(R (R (R Z6564 u34 34) u98 98) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),(R (R (R Z7757 u34 34) u98 98) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4532 u96 96),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1403,(R Z5600 u96 96),Z1403,Z1403⟩,⟨Z2477,Z6919,Z2477,Z2477⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z622 15),(R Z4775 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1789,(R Z5744 u96 96),Z1789,Z1789⟩,⟨Z2679,(R (R Z7192 u34 34) u98 98),Z2679,Z2679⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5060 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1980 40),(R Z5853 u112 112),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u113 Z2958 113),(R Z7395 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4234 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5267 u84 84) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2319,Z6751,Z2319,Z2319⟩,Z3195⟩,⟨⟨(R u40 Z366 40),Z4571,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1490,(R Z5647 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2533 113),(R (R Z6993 u34 34) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3328⟩,⟨⟨Z690,Z4837,Z690,Z690⟩,⟨(R u40 Z1823 40),Z5763,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2738 113),Z7245,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3644⟩,⟨⟨Z923,Z5128,Z923,Z923⟩,⟨(R u40 Z2037 40),(R (R Z5915 u34 34) u98 98),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u106 Z3008 106),(R (R Z7578 u34 34) u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3959 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z984,Z5154,Z984,Z984⟩,⟨(R Z2107 u42 42),(R (R Z6410 u34 34) u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3071,(R (R (R Z7650 u34 34) u98 98) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z225 65),Z4430,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1319 90),(R Z5301 u84 84),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2358,(R (R Z6819 u34 34) u98 98),Z2358,Z2358⟩,(R u63 Z3234 63)⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4678 u112 112),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1553,Z5684,Z1553,Z1553⟩,⟨(R u49 Z2598 49),(R (R (R Z7097 u34 34) u74 74) u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3458⟩,⟨⟨(R u15 Z741 15),Z4865,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1901,Z5790,Z1901,Z1901⟩,⟨(R u127 Z2837 127),Z7296,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4044,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1052 86),(R Z5183 u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2189,(R (R Z6547 u34 34) u98 98),Z2189,Z2189⟩,⟨Z3115,Z7727,Z3115,Z3115⟩⟩,⟨⟨(R Z273 u22 22),Z4502,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1363,Z5468,Z1363,Z1363⟩,⟨Z2401,(R Z6886 u74 74),Z2401,Z2401⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z556 79),(R Z4751 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5722 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,Z7175,Z2647,Z2647⟩,Z3521⟩,⟨⟨(R u15 Z760 15),Z4889,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1938 40),Z5823,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u49 Z2921 49),(R (R Z7343 u34 34) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4174 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1145,(R Z5248 u84 84),Z1145,Z1145⟩,⟨Z2247,(R Z6583 u108 108),Z2247,Z2247⟩,⟨(R u127 Z3154 127),(R (R (R Z7762 u34 34) u98 98) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4540 u96 96) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5608,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u49 Z2515 49),Z6929,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z4780 u84 84) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1798,(R (R Z5749 u96 96) u112 112),Z1798,Z1798⟩,⟨Z2687,Z7216,Z2687,Z2687⟩,Z3585⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5064 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2019,(R Z5859 u112 112),Z2019,Z2019⟩,⟨(R (R Z2988 u26 26) u42 42),Z7426,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3843⟩⟩,⟨⟨⟨Z147,(R Z4250 u84 84),Z147,Z147⟩,⟨(R Z1256 u26 26),(R Z5272 u84 84),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2328,(R Z6759 u108 108),Z2328,Z2328⟩,Z3199⟩,⟨⟨Z390,Z4582,Z390,Z390⟩,⟨Z1495,(R Z5654 u96 96),Z1495,Z1495⟩,⟨(R u113 Z2538 113),(R (R (R Z6999 u34 34) u98 98) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3375⟩,⟨⟨Z694,Z4841,Z694,Z694⟩,⟨Z1828,Z5767,Z1828,Z1828⟩,⟨(R u113 Z2745 113),(R (R (R Z7252 u34 34) u98 98) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3654⟩,⟨⟨Z936,Z5135,Z936,Z936⟩,⟨(R u40 Z2041 40),(R (R Z6063 u34 34) u98 98),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3018,(R (R (R Z7592 u34 34) u98 98) u108 108),Z3018,Z3018⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3998,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z991 u24 24),Z5159,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u106 Z2113 106),(R (R Z6455 u34 34) u98 98),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3086,(R (R Z7689 u34 34) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z233 65),(R Z4454 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1327 90),(R (R Z5307 u84 84) u112 112),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2368,Z6836,Z2368,Z2368⟩,(R u63 Z3239 63)⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z4688,(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5704 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R (R (R Z7118 u34 34) u74 74) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3488⟩,⟨⟨(R u79 Z745 79),Z4870,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1913,Z5794,Z1913,Z1913⟩,⟨(R u127 Z2847 127),Z7304,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4130,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1059 86),(R Z5188 u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2197,(R (R Z6554 u34 34) u98 98),Z2197,Z2197⟩,⟨(R Z3121 u108 108),(R (R (R Z7739 u34 34) u98 98) u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4514 u96 96),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1388,(R Z5477 u112 112),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6896 u74 74) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4759,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5728 u96 96) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,(R Z7183 u108 108),Z2664,Z2664⟩,Z3536⟩,⟨⟨(R u15 Z767 15),Z4896,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z5828 u112 112),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2940 113),(R Z7351 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3800⟩⟩,⟨⟨⟨Z113,Z4186,Z113,Z113⟩,⟨(R u88 Z1158 88),(R Z5256 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2263 u42 42),Z6715,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3165 127),(R (R Z7767 u34 34) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4544 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,Z5615,Z1447,Z1447⟩,⟨(R u113 Z2525 113),Z6968,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3317⟩,⟨⟨(R u79 Z658 79),Z4804,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1809,Z5753,Z1809,Z1809⟩,⟨(R Z2697 u84 84),(R (R Z7228 u34 34) u98 98),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3614⟩,⟨⟨(R Z887 u22 22),(R Z5071 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2028 u104 104),(R Z5864 u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u90 Z2995 90),(R (R Z7444 u34 34) u98 98),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3854⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4326 u96 96),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u90 Z1262 90),(R Z5276 u84 84),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2339,Z6763,Z2339,Z2339⟩,Z3210⟩,⟨⟨(R u1 Z414 1),Z4598,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1500,(R Z5661 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2542 49),Z7035,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3393⟩,⟨⟨Z712,(R Z4849 u96 96),Z712,Z712⟩,⟨(R Z1842 u34 34),Z5777,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R Z2775 u22 22),(R (R Z7256 u34 34) u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3668⟩,⟨⟨Z962,(R Z5140 u96 96),Z962,Z962⟩,⟨(R u40 Z2045 40),(R (R (R Z6132 u34 34) u74 74) u98 98),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u63 Z3036 63),(R (R Z7625 u108 108) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4014,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z996 u24 24),Z5163,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2135,(R (R Z6496 u34 34) u98 98),Z2135,Z2135⟩,⟨Z3094,(R (R Z7694 u34 34) u98 98),Z3094,Z3094⟩⟩,⟨⟨Z244,(R Z4470 u96 96),Z244,Z244⟩,⟨(R u90 (R Z1337 u74 74) 90),(R Z5311 u84 84),(R u90 (R Z1337 u74 74) 90),(R u90 (R Z1337 u74 74) 90)⟩,⟨(R u106 Z2381 106),(R (R Z6845 u34 34) u98 98),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z536 u12 12),(R Z4710 u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1618,(R Z5709 u96 96),Z1618,Z1618⟩,⟨(R u113 Z2623 113),(R (R (R (R Z7132 u34 34) u74 74) u98 98) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3495⟩,⟨⟨(R u79 Z749 79),Z4874,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1920,(R Z5807 u112 112),Z1920,Z1920⟩,⟨Z2859,Z7324,Z2859,Z2859⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4148 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5210 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2229,(R (R Z6559 u34 34) u98 98),Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R (R Z7745 u34 34) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4520 u96 96),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1393,Z5589,Z1393,Z1393⟩,⟨(R u40 Z2465 40),(R (R Z6907 u34 34) u98 98),(R u40 Z2465 40),(R u40 Z2465 40)⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4767,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1785,(R (R Z5739 u96 96) u112 112),Z1785,Z1785⟩,⟨Z2668,Z7187,Z2668,Z2668⟩,Z3543⟩,⟨⟨Z811,(R Z4900 u112 112),Z811,Z811⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z5834 u112 112),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2952 113),(R (R (R Z7360 u34 34) u98 98) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4211 u84 84) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5262 u84 84) u96 96),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6731 u74 74),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3182⟩,⟨⟨(R u79 Z346 79),(R Z4552 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1465,Z5623,Z1465,Z1465⟩,⟨(R u113 Z2529 113),(R (R Z6982 u34 34) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3323⟩,⟨⟨Z671,Z4829,Z671,Z671⟩,⟨Z1814,Z5758,Z1814,Z1814⟩,⟨(R u49 Z2706 49),Z7237,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3618⟩,⟨⟨(R u90 (R u86 Z908 86) 90),Z5094,(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨(R u40 Z2033 40),(R Z5870 u112 112),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u106 Z3003 106),(R (R (R Z7451 u34 34) u98 98) u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3864⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4354 u112 112),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u90 Z1268 90),(R Z5283 u84 84),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2345,(R (R Z6769 u34 34) u98 98),Z2345,Z2345⟩,(R Z3224 u118 118)⟩,⟨⟨(R u1 Z426 1),Z4610,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1516,(R Z5668 u112 112),Z1516,Z1516⟩,⟨(R u49 Z2548 49),(R (R Z7048 u74 74) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3415⟩,⟨⟨(R Z720 u74 74),(R (R Z4855 u96 96) u112 112),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5781,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2779 u22 22),(R (R Z7285 u108 108) u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3697⟩,⟨⟨(R Z967 u84 84),(R Z5145 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z2049 40),Z6243,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3050 127),Z7639,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3923,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z978,Z5151,Z978,Z978⟩,⟨Z2083,(R (R Z6310 u34 34) u98 98),Z2083,Z2083⟩,⟨(R u127 Z3062 127),(R (R (R Z7647 u34 34) u98 98) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4422,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1315 90),(R Z5290 u84 84),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2352,(R Z6788 u108 108),Z2352,Z2352⟩,(R Z3229 u118 118)⟩,⟨⟨(R u65 Z452 65),Z4638,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5678,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z7066 u74 74) u118 118),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3451⟩,⟨⟨(R u15 Z730 15),Z4860,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1896,Z5786,Z1896,Z1896⟩,⟨(R u63 Z2824 63),(R Z7292 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4036 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1046 u22 22),Z5170,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108),(R (R Z6539 u34 34) u98 98),(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108)⟩,⟨Z3106,(R Z7710 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R Z270 u22 22),Z4490,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1355,(R Z5454 u96 96),Z1355,Z1355⟩,⟨(R u106 Z2393 106),(R Z6881 u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z550 79),Z4722,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1630 u24 24),(R Z5716 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2635 113),(R (R (R Z7165 u74 74) u108 108) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3512⟩,⟨⟨(R u79 Z754 79),Z4880,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1927 40),(R Z5813 u112 112),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u88 Z2903 88),(R (R Z7333 u34 34) u98 98),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4158,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1129,(R Z5244 u84 84),Z1129,Z1129⟩,⟨(R Z2238 u108 108),(R (R Z6566 u34 34) u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),(R (R (R Z7759 u34 34) u98 98) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z295,(R Z4534 u96 96),Z295,Z295⟩,⟨Z1412,(R (R Z5604 u96 96) u112 112),Z1412,Z1412⟩,⟨(R u49 Z2510 49),Z6920,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z634 15),(R Z4776 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1791,(R Z5746 u96 96),Z1791,Z1791⟩,⟨Z2681,(R Z7197 u108 108),Z2681,Z2681⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5061 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 Z1983 40),Z5855,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2965,(R Z7397 u118 118),Z2965,Z2965⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4238 u84 84) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,(R Z5268 u84 84),Z1235,Z1235⟩,⟨Z2321,Z6752,Z2321,Z2321⟩,Z3196⟩,⟨⟨(R u40 Z368 40),(R Z4574 u112 112),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1491,(R Z5648 u112 112),Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R (R (R Z6996 u34 34) u98 98) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3342⟩,⟨⟨Z691,(R Z4838 u96 96),Z691,Z691⟩,⟨(R u40 Z1824 40),(R Z5764 u112 112),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2739 113),(R Z7246 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3645⟩,⟨⟨Z926,Z5129,Z926,Z926⟩,⟨(R u40 Z2038 40),(R (R Z5990 u34 34) u98 98),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u90 Z3009 90),(R Z7583 u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3978,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z985,Z5155,Z985,Z985⟩,⟨(R Z2108 u42 42),(R (R Z6411 u34 34) u98 98),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3074,(R (R Z7651 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z226 65),Z4434,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1321 90),(R (R Z5303 u84 84) u112 112),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2362,Z6826,Z2362,Z2362⟩,(R u63 Z3235 63)⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),(R Z4680 u112 112),(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5686,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2606 49),(R Z7107 u74 74),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3460⟩,⟨⟨(R u79 Z742 79),Z4866,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1907,Z5791,Z1907,Z1907⟩,⟨(R u127 Z2840 127),(R (R Z7297 u34 34) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4046,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1053 86),Z5185,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2191,(R (R Z6548 u34 34) u98 98),Z2191,Z2191⟩,⟨(R Z3118 u108 108),(R (R Z7735 u34 34) u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u86 Z276 86),Z4506,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1366,(R Z5469 u112 112),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6888 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z557 79),Z4756,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5723 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2652,Z7176,Z2652,Z2652⟩,Z3522⟩,⟨⟨(R u15 Z761 15),(R Z4890 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1939 40),(R Z5824 u112 112),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u49 Z2927 49),Z7345,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4176 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1150 u24 24),(R Z5249 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2248,Z6670,Z2248,Z2248⟩,⟨(R u127 Z3162 127),(R (R Z7763 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4541 u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1424 90),Z5611,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2518 49),Z6931,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z648 79),(R Z4781 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1799,(R Z5750 u96 96),Z1799,Z1799⟩,⟨Z2690,(R (R Z7217 u34 34) u98 98),Z2690,Z2690⟩,Z3589⟩,⟨⟨Z864,(R Z5067 u84 84),Z864,Z864⟩,⟨(R Z2024 u104 104),Z5860,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z7434 u34 34) u98 98),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3847⟩⟩,⟨⟨⟨Z153,(R Z4251 u84 84),Z153,Z153⟩,⟨(R Z1257 u26 26),(R (R Z5273 u84 84) u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2329,Z6760,Z2329,Z2329⟩,Z3200⟩,⟨⟨(R u88 Z391 88),Z4584,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1496,(R Z5655 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2539 113),(R (R Z7000 u34 34) u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3378⟩,⟨⟨Z695,Z4844,Z695,Z695⟩,⟨(R u40 Z1835 40),Z5774,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2750 u118 118),(R (R Z7253 u34 34) u98 98),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3661⟩,⟨⟨Z941,Z5136,Z941,Z941⟩,⟨(R u40 Z2042 40),(R (R Z6064 u34 34) u98 98),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u63 Z3024 63),(R (R Z7594 u34 34) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4002,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z992 u24 24),Z5160,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u106 Z2115 106),(R (R Z6456 u34 34) u98 98),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3087,(R (R Z7691 u34 34) u98 98),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z237 65),Z4458,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1329 90),(R (R Z5308 u84 84) u112 112),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R Z2369 u42 42),(R Z6837 u118 118),(R Z2369 u42 42),(R Z2369 u42 42)⟩,(R u63 Z3241 63)⟩,⟨⟨Z512,(R Z4694 u112 112),Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5706,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2619,(R (R Z7123 u74 74) u108 108),Z2619,Z2619⟩,Z3489⟩,⟨⟨(R u79 Z746 79),Z4871,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1917,Z5795,Z1917,Z1917⟩,⟨(R u127 Z2849 127),(R Z7305 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4138,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1075,(R Z5189 u112 112),Z1075,Z1075⟩,⟨Z2199,(R (R Z6555 u34 34) u98 98),Z2199,Z2199⟩,⟨(R Z3122 u108 108),(R (R Z7742 u34 34) u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4515 u96 96),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1389,(R Z5484 u112 112),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6898 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3264⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4760,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1765,(R Z5729 u96 96),Z1765,Z1765⟩,⟨Z2665,Z7184,Z2665,Z2665⟩,Z3538⟩,⟨⟨(R u15 Z768 15),Z4897,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5830,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u113 Z2943 113),(R (R (R Z7357 u34 34) u98 98) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4194 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1161 88),(R Z5257 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z6721 u34 34) u98 98),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3166 127),(R (R (R Z7768 u34 34) u98 98) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4546 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1452,Z5616,Z1452,Z1452⟩,⟨(R u113 Z2526 113),Z6971,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3318⟩,⟨⟨(R u79 Z659 79),Z4805,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1810,Z5755,Z1810,Z1810⟩,⟨(R Z2698 u84 84),(R Z7233 u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3615⟩,⟨⟨(R Z888 u26 26),(R Z5072 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2029,(R Z5865 u112 112),Z2029,Z2029⟩,⟨(R u106 Z2997 106),(R (R Z7445 u34 34) u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3860⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4328 u96 96),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u90 Z1264 90),(R Z5277 u84 84),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2342,Z6764,Z2342,Z2342⟩,Z3213⟩,⟨⟨(R u1 Z415 1),Z4602,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1503,Z5663,Z1503,Z1503⟩,⟨(R u49 Z2543 49),(R Z7036 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3395⟩,⟨⟨Z717,(R Z4850 u96 96),Z717,Z717⟩,⟨Z1854,Z5778,Z1854,Z1854⟩,⟨(R Z2776 u22 22),(R Z7267 u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3689⟩,⟨⟨(R Z964 u84 84),(R Z5142 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z2046 40),(R (R Z6194 u34 34) u98 98),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u63 Z3037 63),(R (R Z7633 u34 34) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4018,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z5164,Z1023,Z1023⟩,⟨(R u106 Z2168 106),(R (R Z6534 u34 34) u98 98),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3095,(R (R (R Z7695 u34 34) u98 98) u118 118),Z3095,Z3095⟩⟩,⟨⟨Z247,(R Z4472 u96 96),Z247,Z247⟩,⟨(R u90 (R Z1338 u74 74) 90),(R Z5312 u84 84),(R u90 (R Z1338 u74 74) 90),(R u90 (R Z1338 u74 74) 90)⟩,⟨Z2382,(R (R (R Z6846 u34 34) u98 98) u118 118),Z2382,Z2382⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4714 u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1619,(R Z5711 u96 96),Z1619,Z1619⟩,⟨(R u113 Z2624 113),(R (R (R Z7134 u34 34) u74 74) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3496⟩,⟨⟨(R u79 Z750 79),Z4875,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1922,Z5808,Z1922,Z1922⟩,⟨(R u40 Z2862 40),Z7328,(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4150,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R Z5235 u84 84),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨Z2230,(R (R Z6560 u34 34) u98 98),Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R (R (R Z7746 u34 34) u98 98) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4522 u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1394,Z5596,Z1394,Z1394⟩,⟨(R u40 Z2468 40),(R Z6912 u108 108),(R u40 Z2468 40),(R u40 Z2468 40)⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R Z4771 u84 84),(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1786,(R Z5740 u96 96),Z1786,Z1786⟩,⟨Z2670,Z7189,Z2670,Z2670⟩,Z3553⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4901,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),Z5835,(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2953 113),(R (R Z7361 u34 34) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4215 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5264 u84 84) u96 96) u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2295,(R (R (R Z6738 u34 34) u74 74) u98 98),Z2295,Z2295⟩,Z3183⟩,⟨⟨Z349,Z4554,Z349,Z349⟩,⟨Z1467,Z5630,Z1467,Z1467⟩,⟨(R u113 Z2530 113),(R Z6987 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3324⟩,⟨⟨Z682,(R Z4834 u112 112),Z682,Z682⟩,⟨Z1815,Z5759,Z1815,Z1815⟩,⟨(R u49 Z2707 49),(R (R Z7238 u34 34) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3619⟩,⟨⟨(R u90 Z910 90),(R Z5116 u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u40 Z2034 40),(R Z5871 u112 112),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u90 Z3004 90),(R (R Z7452 u34 34) u98 98),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3866⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4356 u112 112),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u90 Z1271 90),(R Z5284 u84 84),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2347,Z6775,Z2347,Z2347⟩,(R Z3225 u118 118)⟩,⟨⟨(R u65 Z446 65),Z4618,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5671,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2550 49),(R (R Z7051 u74 74) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3417⟩,⟨⟨(R Z722 u74 74),(R Z4856 u96 96),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5782,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2806,(R Z7286 u108 108),Z2806,Z2806⟩,Z3699⟩,⟨⟨Z969,(R Z5146 u96 96),Z969,Z969⟩,⟨(R u40 Z2050 40),(R (R Z6254 u34 34) u98 98),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3051 127),Z7640,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3931 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z979,Z5152,Z979,Z979⟩,⟨(R Z2104 u42 42),(R (R Z6311 u34 34) u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3063 127),(R (R Z7648 u34 34) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4426 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1316 90),(R Z5291 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2356,Z6790,Z2356,Z2356⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z455 u74 74),Z4644,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5679,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2594,(R Z7067 u74 74),Z2594,Z2594⟩,Z3452⟩,⟨⟨(R u15 Z732 15),Z4863,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1899,Z5787,Z1899,Z1899⟩,⟨(R u63 Z2826 63),Z7294,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4038,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1048 u22 22),Z5171,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 (R (R Z2187 u74 74) u98 98) 106),(R (R Z6540 u34 34) u98 98),(R u106 (R (R Z2187 u74 74) u98 98) 106),(R u106 (R (R Z2187 u74 74) u98 98) 106)⟩,⟨Z3108,(R Z7723 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R Z271 u22 22),Z4494,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1356,(R (R Z5460 u96 96) u112 112),Z1356,Z1356⟩,⟨Z2394,(R Z6884 u74 74),Z2394,Z2394⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z551 79),Z4726,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1631 u24 24),(R Z5717 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2636 113),(R Z7167 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3514⟩,⟨⟨(R u79 Z757 79),Z4881,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1928 40),Z5814,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R Z2906 u104 104) u118 118),Z7340,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4166,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1141,(R Z5246 u84 84),Z1141,Z1141⟩,⟨(R Z2240 u108 108),(R (R Z6567 u34 34) u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),(R (R (R Z7760 u34 34) u98 98) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4536 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z5605 u96 96),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u49 Z2511 49),Z6921,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z645 79),(R Z4778 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1796,(R (R Z5747 u96 96) u112 112),Z1796,Z1796⟩,⟨Z2684,Z7199,Z2684,Z2684⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5062 u84 84) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,(R Z5857 u112 112),Z2015,Z2015⟩,⟨Z2966,(R (R Z7413 u34 34) u98 98),Z2966,Z2966⟩,Z3830⟩⟩,⟨⟨⟨Z139,(R Z4242 u84 84),Z139,Z139⟩,⟨Z1247,(R Z5269 u84 84),Z1247,Z1247⟩,⟨Z2326,Z6753,Z2326,Z2326⟩,Z3197⟩,⟨⟨(R Z374 u24 24),(R Z4576 u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1492,Z5652,Z1492,Z1492⟩,⟨(R u113 Z2536 113),(R (R Z6997 u34 34) u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3352⟩,⟨⟨Z692,Z4839,Z692,Z692⟩,⟨(R u40 Z1825 40),Z5765,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2743 113),(R (R Z7248 u34 34) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3647⟩,⟨⟨Z934,Z5130,Z934,Z934⟩,⟨(R u40 Z2039 40),(R (R Z5991 u34 34) u98 98),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7586 u118 118),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3982 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z986,Z5156,Z986,Z986⟩,⟨(R u106 Z2110 106),(R (R Z6412 u34 34) u98 98),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3083,(R (R Z7680 u108 108) u118 118),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z227 65),Z4438,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1323 90),(R Z5304 u84 84),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2363,(R (R Z6829 u34 34) u98 98),Z2363,Z2363⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z4684,(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5698 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2608 49),(R (R (R Z7108 u34 34) u74 74) u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3462⟩,⟨⟨(R u79 Z743 79),Z4867,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,(R Z5792 u112 112),Z1911,Z1911⟩,⟨(R u127 Z2841 127),Z7299,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4122 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1057 86),Z5186,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2192,(R (R (R Z6551 u34 34) u98 98) u108 108),Z2192,Z2192⟩,⟨Z3119,(R (R (R Z7736 u34 34) u98 98) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u86 Z281 86),Z4510,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1369,Z5472,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6889 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u76 Z599 76),(R Z4757 u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5724 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2656,Z7177,Z2656,Z2656⟩,Z3524⟩,⟨⟨(R u15 Z762 15),(R Z4894 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 Z1940 40),Z5826,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u49 Z2930 49),Z7349,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4178,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1154 u24 24),(R Z5252 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2250,(R Z6713 u74 74),Z2250,Z2250⟩,⟨(R u127 Z3163 127),(R (R (R Z7764 u34 34) u98 98) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4542 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u76 Z1430 76),Z5612,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2521 49),(R (R Z6936 u34 34) u98 98),(R u49 Z2521 49),(R u49 Z2521 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z656 79),(R Z4782 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1800,(R Z5751 u96 96),Z1800,Z1800⟩,⟨(R Z2695 u84 84),(R Z7222 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3591⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z5069 u84 84) u112 112),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2025 u104 104),Z5862,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7439 u108 108),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3848⟩⟩,⟨⟨⟨Z160,Z4318,Z160,Z160⟩,⟨(R Z1259 u26 26),(R Z5274 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2330,Z6761,Z2330,Z2330⟩,Z3201⟩,⟨⟨(R Z401 u104 104),Z4590,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1497,(R (R Z5659 u96 96) u112 112),Z1497,Z1497⟩,⟨(R u113 Z2540 113),(R Z7027 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3380⟩,⟨⟨Z706,(R Z4845 u112 112),Z706,Z706⟩,⟨(R u40 Z1836 40),(R Z5775 u112 112),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2755,(R (R Z7254 u34 34) u98 98),Z2755,Z2755⟩,Z3663⟩,⟨⟨Z960,(R Z5138 u96 96),Z960,Z960⟩,⟨(R u40 Z2043 40),(R (R (R Z6130 u34 34) u74 74) u98 98),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u63 Z3025 63),(R (R (R Z7595 u34 34) u98 98) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4006 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z993 u24 24),(R Z5161 u112 112),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u106 Z2116 106),(R (R Z6494 u34 34) u98 98),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3091,(R (R (R Z7692 u34 34) u98 98) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z238 65),Z4462,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1332 90),(R (R Z5309 u84 84) u112 112),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u106 Z2379 106),(R (R Z6839 u34 34) u98 98),(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z530 15),(R Z4696 u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5707,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),(R (R (R Z7128 u34 34) u74 74) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3491⟩,⟨⟨(R u79 Z747 79),(R Z4872 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1918,(R Z5803 u112 112),Z1918,Z1918⟩,⟨(R u127 Z2850 127),Z7321,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4142,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z5191,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2210,(R (R Z6556 u34 34) u98 98),Z2210,Z2210⟩,⟨(R Z3123 u108 108),(R (R (R Z7743 u34 34) u98 98) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4516 u96 96),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1390,(R Z5499 u112 112),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6901,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R Z4764 u112 112),(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1782,(R Z5730 u96 96),Z1782,Z1782⟩,⟨Z2666,Z7185,Z2666,Z2666⟩,Z3540⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4898 u112 112),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R Z5832 u112 112),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2946 113),(R (R Z7358 u34 34) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4206 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1162 88),(R (R Z5258 u84 84) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6726 u108 108),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3175,(R Z7843 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z343 79),(R Z4548 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1454,Z5617,Z1454,Z1454⟩,⟨(R u113 Z2527 113),(R (R Z6972 u34 34) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3320⟩,⟨⟨(R u79 Z660 79),(R Z4809 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1812,Z5756,Z1812,Z1812⟩,⟨(R Z2699 u84 84),Z7235,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3616⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5090,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u40 Z2031 40),Z5868,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u90 Z2998 90),(R (R (R Z7448 u34 34) u98 98) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3861⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4334,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u90 Z1265 90),(R (R Z5281 u84 84) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2343,Z6767,Z2343,Z2343⟩,Z3215⟩,⟨⟨(R u1 Z420 1),(R Z4606 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1504,Z5664,Z1504,Z1504⟩,⟨(R u49 Z2545 49),(R Z7038 u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3397⟩,⟨⟨(R Z718 u74 74),(R Z4851 u96 96),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5779 u112 112),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R Z2777 u22 22),(R Z7278 u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3690⟩,⟨⟨(R Z965 u84 84),(R Z5143 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z2047 40),(R (R Z6195 u34 34) u98 98),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u127 Z3045 127),Z7634,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1037,Z5166,Z1037,Z1037⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R Z6535 u34 34) u98 98),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3096,(R (R Z7696 u34 34) u98 98),Z3096,Z3096⟩⟩,⟨⟨Z249,Z4474,Z249,Z249⟩,⟨(R u90 (R Z1339 u74 74) 90),Z5431,(R u90 (R Z1339 u74 74) 90),(R u90 (R Z1339 u74 74) 90)⟩,⟨Z2384,(R (R Z6847 u34 34) u98 98),Z2384,Z2384⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4716 u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1627 u24 24),(R (R Z5713 u96 96) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),(R (R (R (R Z7135 u34 34) u74 74) u98 98) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3506⟩,⟨⟨(R u79 Z751 79),Z4877,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,Z5810,Z1923,Z1923⟩,⟨(R u40 Z2871 40),(R Z7330 u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4153,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z5237 u84 84),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2235,(R (R (R Z6562 u34 34) u98 98) u118 118),Z2235,Z2235⟩,⟨(R u63 Z3137 63),(R (R (R Z7754 u34 34) u98 98) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z291,(R Z4524 u96 96),Z291,Z291⟩,⟨Z1399,(R Z5598 u96 96),Z1399,Z1399⟩,⟨(R u40 Z2469 40),Z6914,(R u40 Z2469 40),(R u40 Z2469 40)⟩,(R u63 Z3269 63)⟩,⟨⟨Z618,(R (R Z4773 u84 84) u96 96),Z618,Z618⟩,⟨Z1787,(R Z5741 u96 96),Z1787,Z1787⟩,⟨Z2671,Z7190,Z2671,Z2671⟩,Z3557⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4902,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z5836,Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R Z7389 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4218 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1218 88),(R (R Z5265 u84 84) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2317,Z6748,Z2317,Z2317⟩,Z3188⟩,⟨⟨Z353,Z4566,Z353,Z353⟩,⟨Z1470,Z5641,Z1470,Z1470⟩,⟨(R u113 Z2531 113),Z6989,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3325⟩,⟨⟨Z688,Z4835,Z688,Z688⟩,⟨Z1817,Z5760,Z1817,Z1817⟩,⟨(R u49 Z2713 49),(R Z7243 u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3620⟩,⟨⟨Z917,Z5118,Z917,Z917⟩,⟨(R u40 Z2035 40),Z5872,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u106 Z3005 106),(R Z7488 u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3868⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4358,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1277,(R Z5286 u84 84),Z1277,Z1277⟩,⟨Z2348,Z6776,Z2348,Z2348⟩,Z3226⟩,⟨⟨(R u65 Z447 65),Z4628,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1532 90),Z5672,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2569 113),(R Z7055 u74 74),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3418⟩,⟨⟨(R Z723 u74 74),(R Z4857 u96 96),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1871,(R Z5783 u112 112),Z1871,Z1871⟩,⟨(R u63 Z2811 63),Z7287,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3703⟩,⟨⟨Z972,(R Z5147 u96 96),Z972,Z972⟩,⟨(R u40 Z2051 40),(R (R Z6255 u34 34) u98 98),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u127 Z3056 127),(R (R Z7643 u34 34) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3939,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z980,(R Z5153 u112 112),Z980,Z980⟩,⟨(R Z2105 u42 42),(R (R Z6312 u34 34) u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3068,(R (R Z7649 u34 34) u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z221 65),(R Z4428 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1318 90),(R (R Z5299 u84 84) u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2357,(R (R Z6808 u34 34) u98 98),Z2357,Z2357⟩,(R u63 Z3233 63)⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4646,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u86 Z1546 86),(R Z5683 u112 112),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2597 49),(R (R (R Z7072 u34 34) u74 74) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3456⟩,⟨⟨(R u15 Z734 15),(R Z4864 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1900,Z5788,Z1900,Z1900⟩,⟨(R u127 Z2834 127),Z7295,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4042,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1051 86),(R Z5179 u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108),(R (R Z6546 u34 34) u98 98),(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108)⟩,⟨Z3112,(R (R Z7725 u108 108) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R Z272 u22 22),(R Z4498 u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1357,Z5467,Z1357,Z1357⟩,⟨(R Z2398 u112 112),(R Z6885 u74 74),(R Z2398 u112 112),(R Z2398 u112 112)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z555 79),Z4730,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5721 u96 96) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,Z7173,Z2645,Z2645⟩,Z3517⟩,⟨⟨Z758,Z4882,Z758,Z758⟩,⟨Z1934,Z5815,Z1934,Z1934⟩,⟨(R u49 Z2920 49),(R Z7341 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4170,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1142,(R (R Z5247 u84 84) u96 96),Z1142,Z1142⟩,⟨Z2241,(R (R Z6568 u34 34) u98 98),Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R (R (R (R Z7761 u34 34) u98 98) u108 108) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4538 u96 96) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1416 u26 26),(R Z5607 u96 96),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2514 49),(R (R Z6922 u34 34) u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z646 79),(R Z4779 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1797,(R (R Z5748 u96 96) u112 112),Z1797,Z1797⟩,⟨Z2685,Z7201,Z2685,Z2685⟩,Z3577⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5063 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,(R Z5858 u112 112),Z2016,Z2016⟩,⟨Z2976,(R (R Z7424 u34 34) u98 98),Z2976,Z2976⟩,Z3842⟩⟩,⟨⟨⟨Z141,(R Z4246 u84 84),Z141,Z141⟩,⟨Z1248,(R Z5271 u84 84),Z1248,Z1248⟩,⟨Z2327,(R (R Z6754 u34 34) u98 98),Z2327,Z2327⟩,Z3198⟩,⟨⟨(R u88 Z385 88),Z4578,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1494,(R Z5653 u96 96),Z1494,Z1494⟩,⟨(R u113 Z2537 113),(R (R Z6998 u34 34) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3372⟩,⟨⟨Z693,Z4840,Z693,Z693⟩,⟨Z1826,Z5766,Z1826,Z1826⟩,⟨(R u113 Z2744 113),(R (R Z7249 u34 34) u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3651⟩,⟨⟨Z935,(R Z5134 u112 112),Z935,Z935⟩,⟨(R u40 Z2040 40),(R (R Z6062 u34 34) u98 98),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R (R Z7588 u34 34) u98 98),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3990,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z990,Z5157,Z990,Z990⟩,⟨(R u106 Z2112 106),(R (R Z6454 u34 34) u98 98),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3085,(R (R Z7688 u34 34) u98 98),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z232 65),Z4450,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1325 90),(R Z5305 u84 84),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2364,Z6835,Z2364,Z2364⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4686,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5702 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2609 49),(R Z7114 u74 74),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3465⟩,⟨⟨(R u79 Z744 79),Z4868,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1912,Z5793,Z1912,Z1912⟩,⟨(R u127 Z2846 127),Z7303,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3739⟩⟩,⟨⟨⟨Z35,(R Z4123 u84 84),Z35,Z35⟩,⟨(R u86 Z1058 86),(R Z5187 u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2193,(R (R (R Z6552 u34 34) u98 98) u108 108),Z2193,Z2193⟩,⟨(R Z3120 u108 108),(R (R Z7738 u34 34) u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z282,(R Z4513 u96 96),Z282,Z282⟩,⟨Z1375,Z5473,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6891 u34 34) u74 74) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u76 Z608 76),Z4758,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5726 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2662,(R (R Z7178 u34 34) u98 98),Z2662,Z2662⟩,Z3525⟩,⟨⟨(R u15 Z766 15),Z4895,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1959,Z5827,Z1959,Z1959⟩,⟨(R u49 Z2932 49),Z7350,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4182,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1156 88),(R (R Z5254 u84 84) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2259,Z6714,Z2259,Z2259⟩,⟨(R u127 Z3164 127),(R (R (R Z7766 u34 34) u98 98) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4543 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5613 u112 112),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u49 Z2524 49),(R (R Z6961 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u79 Z657 79),(R Z4783 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1808,(R Z5752 u96 96),Z1808,Z1808⟩,⟨(R Z2696 u84 84),Z7227,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3613⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5070 u84 84),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z2027 u104 104),(R Z5863 u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z2994 106),Z7440,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3849⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4322,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1260 u26 26),(R Z5275 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2338,(R Z6762 u118 118),Z2338,Z2338⟩,Z3209⟩,⟨⟨Z406,Z4591,Z406,Z406⟩,⟨Z1499,(R Z5660 u96 96),Z1499,Z1499⟩,⟨Z2541,Z7031,Z2541,Z2541⟩,Z3392⟩,⟨⟨Z707,Z4848,Z707,Z707⟩,⟨(R u40 Z1837 40),Z5776,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2767,(R (R (R Z7255 u34 34) u98 98) u118 118),Z2767,Z2767⟩,Z3665⟩,⟨⟨Z961,(R Z5139 u96 96),Z961,Z961⟩,⟨(R u40 Z2044 40),(R (R (R Z6131 u34 34) u74 74) u98 98),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u63 Z3031 63),(R (R Z7596 u34 34) u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4008 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z995 u24 24),Z5162,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2119 106),(R (R Z6495 u34 34) u98 98),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3093,(R (R Z7693 u34 34) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z239 65),Z4466,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 (R Z1335 u74 74) 90),(R Z5310 u84 84),(R u90 (R Z1335 u74 74) 90),(R u90 (R Z1335 u74 74) 90)⟩,⟨(R u106 Z2380 106),(R (R (R Z6843 u34 34) u98 98) u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z531 15),Z4706,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5708 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),(R (R (R Z7129 u34 34) u74 74) u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3493⟩,⟨⟨(R u79 Z748 79),Z4873,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1919,Z5805,Z1919,Z1919⟩,⟨(R u127 Z2852 127),(R (R Z7322 u34 34) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4146 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z5192,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2214,(R (R Z6558 u34 34) u98 98),Z2214,Z2214⟩,⟨Z3124,(R (R Z7744 u34 34) u98 98),Z3124,Z3124⟩⟩,⟨⟨Z288,(R Z4518 u96 96),Z288,Z288⟩,⟨Z1392,(R Z5587 u96 96),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6904,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4765,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1784,(R Z5731 u96 96),Z1784,Z1784⟩,⟨Z2667,(R Z7186 u118 118),Z2667,Z2667⟩,Z3542⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4899 u112 112),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5833 u112 112),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2947 113),(R (R Z7359 u34 34) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4210 u84 84) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,(R (R Z5259 u84 84) u96 96),Z1181,Z1181⟩,⟨(R (R Z2266 u12 12) u42 42),Z6728,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3177,(R Z7852 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z344 79),(R Z4550 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1464,(R Z5621 u112 112),Z1464,Z1464⟩,⟨(R u113 Z2528 113),Z6978,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3321⟩,⟨⟨Z669,(R Z4827 u96 96),Z669,Z669⟩,⟨Z1813,(R Z5757 u112 112),Z1813,Z1813⟩,⟨Z2700,(R Z7236 u118 118),Z2700,Z2700⟩,Z3617⟩,⟨⟨(R u90 (R u86 Z907 86) 90),Z5093,(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨(R u40 Z2032 40),(R Z5869 u112 112),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R Z7450 u34 34) u98 98),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z3863⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4350,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u90 Z1267 90),(R Z5282 u84 84),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2344,Z6768,Z2344,Z2344⟩,Z3219⟩,⟨⟨(R u1 Z423 1),(R Z4608 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1510,Z5667,Z1510,Z1510⟩,⟨(R u49 Z2546 49),(R (R (R Z7043 u34 34) u74 74) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3412⟩,⟨⟨(R Z719 u74 74),(R Z4853 u96 96),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5780,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R Z2778 u22 22),(R Z7284 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3692⟩,⟨⟨(R Z966 u84 84),(R (R Z5144 u96 96) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z2048 40),(R (R Z6196 u34 34) u98 98),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u127 Z3049 127),Z7637,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R Z5168 u112 112),Z1038,Z1038⟩,⟨(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108),(R (R Z6536 u34 34) u98 98),(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108)⟩,⟨Z3097,(R Z7707 u108 108),Z3097,Z3097⟩⟩,⟨⟨Z262,Z4478,Z262,Z262⟩,⟨(R u90 (R Z1340 u74 74) 90),(R Z5443 u96 96),(R u90 (R Z1340 u74 74) 90),(R u90 (R Z1340 u74 74) 90)⟩,⟨(R u106 Z2391 106),(R (R Z6876 u108 108) u118 118),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4718 u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1628 u24 24),(R Z5714 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2633 113),(R (R (R Z7136 u34 34) u74 74) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3508⟩,⟨⟨(R u79 Z752 79),Z4878,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1924,(R Z5811 u112 112),Z1924,Z1924⟩,⟨(R Z2881 u24 24),Z7331,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4154,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5238 u84 84),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2236 u108 108),(R (R (R Z6563 u34 34) u98 98) u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3139 63),(R (R Z7756 u34 34) u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4530 u96 96),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1401,(R Z5599 u96 96),Z1401,Z1401⟩,⟨(R u40 Z2471 40),Z6916,(R u40 Z2471 40),(R u40 Z2471 40)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z621 15),(R Z4774 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1788,(R (R Z5743 u96 96) u112 112),Z1788,Z1788⟩,⟨Z2678,Z7191,Z2678,Z2678⟩,Z3559⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4903,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1978 40),Z5837,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2956 113),Z7392,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4222 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5266 u84 84) u96 96),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2318,Z6749,Z2318,Z2318⟩,Z3194⟩,⟨⟨(R u40 Z357 40),Z4568,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1471,(R Z5643 u112 112),Z1471,Z1471⟩,⟨(R u113 Z2532 113),(R (R Z6992 u34 34) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3326⟩,⟨⟨Z689,Z4836,Z689,Z689⟩,⟨Z1818,Z5762,Z1818,Z1818⟩,⟨(R u49 Z2719 49),Z7244,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3642⟩,⟨⟨Z922,Z5125,Z922,Z922⟩,⟨(R u40 Z2036 40),(R (R Z5914 u34 34) u98 98),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u106 (R u90 Z3007 90) 106),Z7567,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,Z3873⟩⟩,⟨⟨⟨Z194,Z4362,Z194,Z194⟩,⟨Z1280,(R (R Z5288 u84 84) u112 112),Z1280,Z1280⟩,⟨Z2350,(R Z6777 u118 118),Z2350,Z2350⟩,(R Z3227 u118 118)⟩,⟨⟨(R u65 Z449 65),(R Z4634 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1534 86),(R Z5676 u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2571 113),(R (R (R Z7058 u34 34) u74 74) u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3420⟩,⟨⟨(R u15 Z727 15),(R Z4858 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1892,(R Z5784 u112 112),Z1892,Z1892⟩,⟨(R u63 Z2815 63),(R Z7290 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3706⟩,⟨⟨Z973,Z5148,Z973,Z973⟩,⟨(R u40 Z2052 40),(R (R Z6256 u34 34) u98 98),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u127 Z3057 127),(R (R Z7644 u34 34) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3907 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23649 ok23649)
