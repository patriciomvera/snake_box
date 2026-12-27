import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s39350 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 9002983966861419020308) (lf 57349)) (node (lf 127005875298439) (lf 837765192095219736) (lf 127005875298439) (lf 127005875298439)) (node (lf 13490512009) (lf 138551351017536) (lf 13490512009) (lf 13490512009)) (node (lf 110016824881924623630630988) (lf 1062972121699680338) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1138699) (lf 3228009) (lf 120953259130916) (lf 1138699)) (node (lf 16107552912) (lf 900805692213231644) (lf 16107552912) (lf 16107552912)) (node (lf 7583899665) (lf 122608834625599) (lf 7583899665) (lf 7583899665)) (node (lf 138554908754100) (lf 6272640657369000624136) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 46732801187861) (lf 327715) (lf 97863514685490) (lf 46732801187861)) (node (lf 100617327796375) (lf 12482723880) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 122605478903828) (lf 66526426865737) (lf 66526426865737)) (node (lf 68727329235005) (lf 1098953083654569992) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736230924) (lf 918813493921382416) (lf 972892975212986450) (lf 85837127663781805736230924)) (node (lf 4362575901) (lf 109963242962996) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 1004411580500721714) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 1098987168514752524) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3260743) (lf 909820588183601188) (lf 1335435)) (node (lf 10920724715757726105608) (lf 12214255640) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 120410282221707) (lf 9298086866831360507980) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194319) (lf 1098999263142838335) (lf 16175194319) (lf 16175194319))) (node (node (lf 1946263557) (lf 3277173) (lf 828753597881057318) (lf 1946263557)) (node (lf 8929061901273753084066) (lf 7084387479601361141788) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 120410953375891) (lf 891787499385962504) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 8117333079141820743688) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 981884785264377910) (lf 8117459206319666413624) (lf 12282159251)) (node (lf 31339772715033) (lf 1117002666804314152) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357961290) (lf 81370840555540) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606975724) (lf 4026826764) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 778263) (lf 7527172381168909221904) (lf 778263) (lf 778263)) (node (lf 11806208975238779568160) (lf 131953475846196) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693605) (lf 1004423675531460664) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 129749620686860) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764852231) (lf 3162451) (lf 909828284765110308) (lf 4764852231)) (node (lf 8633913991695749628042) (lf 109956800512024) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928551710733) (lf 117661569302606) (lf 59928551710733) (lf 59928551710733)) (node (lf 140753663541484) (lf 891787497707765768) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7600842263877932630150) (lf 3506557) (lf 828755793951522858) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 10469670940) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610133) (lf 1099000913752653832) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445145505848) (lf 8707691939896383438856) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210760) (lf 1080977167783411747) (lf 1062950674377801784) (lf 84628054252200188107210760)) (node (lf 136902151184565) (lf 16107044904) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224371956382669815962) (lf 111057050353700) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 1062940778772611084) (lf 2105595) (lf 2105595))) (node (node (lf 1826959) (lf 119856431841296) (lf 1826959) (lf 1826959)) (node (lf 1671300) (lf 119858981978166) (lf 1671300) (lf 1671300)) (node (lf 66528037642313) (lf 909835982755938374) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 6567806583544469602324) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 972886377069330468) (lf 22541666230281)) (node (lf 11142328850567594819598) (lf 131948912214040) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532717199) (lf 131955757547606) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 8117233999950018412552) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 89620666974236) (lf 8707755008982864412714) (lf 10403094675)) (node (lf 101167217918100) (lf 864790088797028392) (lf 101167217918100) (lf 101167217918100)) (node (lf 135804250415255) (lf 122608834625548) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389615707) (lf 7748542312855034740744) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 900799095143333904) (lf 1098997064119550012) (lf 14698111115)) (node (lf 1126004372998078634) (lf 7379517383576880857140) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 121510733389981) (lf 1004403883113906214) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067577) (lf 990893079265738764) (lf 8658067577) (lf 8658067577))) (node (node (lf 417827) (lf 1116978477548142616) (lf 417827) (lf 417827)) (node (lf 963883583378350214) (lf 131953878499386) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16846266603) (lf 972888576562495562) (lf 16846266603) (lf 16846266603)) (node (lf 3522857) (lf 909808493555843092) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 90119) (lf 3506491) (lf 801731996492808228) (lf 90119)) (node (lf 1035927981061849222) (lf 837768490630152216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 113263120072776) (lf 1663051) (lf 1663051)) (node (lf 139104396091597) (lf 1004423677678944344) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5033517067) (lf 3178861) (lf 134148204068900) (lf 5033517067)) (node (lf 1466419) (lf 1116978477548240924) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 666607518017028104) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 7969741112153366380552) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626131) (lf 138549404860456) (lf 9003001997752602951730) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 927847081589604392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900403601495457864) (lf 1004403881905946644) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 114852675792889672658288700) (lf 828743699054886924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990879889489084564) (lf 1116971880478474256) (lf 990910672257384536) (lf 990879889489084564)) (node (lf 8389107765) (lf 918833285667848244) (lf 8389107765) (lf 8389107765)) (node (lf 106994141370981130044981282) (lf 97863514972210) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 1098989367538040844) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3195211) (lf 1062942977795899428) (lf 872488965)) (node (lf 1400875) (lf 900822184887795736) (lf 1400875) (lf 1400875)) (node (lf 129206509461643) (lf 8043744298613848326220) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911055) (lf 129757338239080) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 3408249) (lf 972868784883204134) (lf 3154255887)) (node (lf 1482805) (lf 7379562406379015110684) (lf 1482805) (lf 1482805)) (node (lf 119861130453138) (lf 945830694914506760) (lf 119861130453138) (lf 119861130453138)) (node (lf 66528440393785) (lf 6789203534629336137736) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14429905047) (lf 864793393975787578) (lf 7969903268128231079992) (lf 14429905047)) (node (lf 35737953542169) (lf 1080976068271767592) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733439179) (lf 1098959680724262932) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609204256988) (lf 118753161674764) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1319063) (lf 918813494458548240) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705568800) (lf 102266795671606) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986815079) (lf 122608834625596) (lf 7986815079) (lf 7986815079)) (node (lf 3277077) (lf 801722100888141844) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3293523) (lf 101162049536036) (lf 10134560903)) (node (lf 4093992973) (lf 1117002666804314136) (lf 4093992973) (lf 4093992973)) (node (lf 12249124504285601153036) (lf 131955220676686) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8255332435) (lf 990866690986311688) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140957193) (lf 3408255) (lf 828755796904312874) (lf 1140957193)) (node (lf 64325255864341) (lf 119857237147676) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262711230484) (lf 14965571596) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 136905775325369) (lf 945830694041911304) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3959660571) (lf 1335380) (lf 108858631045180) (lf 3959660571)) (node (lf 136351858475188) (lf 1135043453861691432) (lf 136351858475188) (lf 136351858475188)) (node (lf 51133398294557) (lf 118760074313764) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 891806189405683724) (lf 2105535) (lf 2105535))) (node (node (lf 2214830097) (lf 138548129792016) (lf 2214830097) (lf 2214830097)) (node (lf 98530627489893313900199942) (lf 7379562422871689527354) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487820872) (lf 972886377539240006) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522847) (lf 7969795161945964691476) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760533807327459983364) (lf 3539291) (lf 945866977925742628) (lf 79791760533807327459983364)) (node (lf 11745419407) (lf 1080981565829988376) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998050958) (lf 136354072559706) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528305913909) (lf 765686706262540296) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161207443) (lf 864780749122306076) (lf 8707854088174666743850) (lf 14161207443)) (node (lf 134152566751380) (lf 98961684070440) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061571270) (lf 122609640030220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599019) (lf 9002920909869565952008) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944730714125) (lf 1116971880478343184) (lf 129749620686908) (lf 15944730714125)) (node (lf 4362575931) (lf 9150404814656219037748) (lf 4362575931) (lf 4362575931)) (node (lf 121510666272924) (lf 1004418176765280294) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658034753) (lf 108856349261836) (lf 8658034753) (lf 8658034753))) (node (node (lf 3557105701) (lf 100059182333976) (lf 3557105701) (lf 3557105701)) (node (lf 1646665) (lf 9150485886046581620800) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 111057654505546) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 81370840268820) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 972868784883023908) (lf 1106053)) (node (lf 57727112241189) (lf 98961684070424) (lf 57727112241189) (lf 57727112241189)) (node (lf 99739700883462732043010058) (lf 119860189937736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 138554371817676) (lf 1062968266563772504) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 13624369291) (lf 3285391) (lf 7969759143044550311974) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 6862999529118679597084) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 63228026216531) (lf 74773166325768) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 9002758780282980319240) (lf 7986667575) (lf 7986667575))) (node (node (lf 98966516703378) (lf 963869287243235380) (lf 945857082320977976) (lf 98966516703378)) (node (lf 1515577) (lf 12885426216) (lf 1515577) (lf 1515577)) (node (lf 16644776150) (lf 909808494965243924) (lf 16644776150) (lf 16644776150)) (node (lf 139105067245805) (lf 990873288056143884) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 120957017759892) (lf 7379517363785671557136) (lf 1098997064119681112) (lf 120957017759892)) (node (lf 516155) (lf 113261777895476) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 122607895019576) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 1098993765584617484) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 909824986230177828) (lf 2483134469)) (node (lf 102816082649227) (lf 1135009369000722456) (lf 102816082649227) (lf 102816082649227)) (node (lf 1053955576194228362) (lf 136353133035596) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1974385) (lf 1099008066416705644) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 3506553) (lf 1098969576328626214) (lf 9731956871)) (node (lf 64325255864371) (lf 7527172387765978988572) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133264076883) (lf 990866690986729480) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528306077785) (lf 9002812823478508863496) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48929945329673) (lf 918839888039215168) (lf 9002920936257845018680) (lf 48929945329673)) (node (lf 66524279119897) (lf 13825065000) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003407855819) (lf 122606955348004) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 134148203511820) (lf 1056863) (lf 1056863))) (node (node (lf 1269911) (lf 7896134284241535614992) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 109963377180726) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 122610042732604) (lf 16040911047) (lf 16040911047)) (node (lf 3408153) (lf 972858889278357524) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 111055640952868) (lf 13355835527)) (node (lf 7315365925) (lf 13690830872) (lf 7315365925) (lf 7315365925)) (node (lf 15906611405) (lf 14362001492) (lf 15906611405) (lf 15906611405)) (node (lf 16443662547) (lf 666607514057605128) (lf 16443662547) (lf 16443662547))) (node (node (lf 10805715081) (lf 810737552788455440) (lf 909820588183748650) (lf 10805715081)) (node (lf 64324987297813) (lf 9150666010240467468316) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 122606955347980) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303956054201) (lf 1062924286098374664) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6107389979) (lf 16107462768) (lf 1062960569982206012) (lf 6107389979)) (node (lf 33539064487979) (lf 102266258800686) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556749) (lf 122610311200804) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056383) (lf 93465468026892) (lf 2056383) (lf 2056383))) (node (node (lf 4362346513) (lf 864776894657298456) (lf 4362346513) (lf 4362346513)) (node (lf 127007486189767) (lf 109963645616186) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807751488355205487591464) (lf 108858631249990) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309861) (lf 828743699323617300) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605869320014209028) (lf 3318163) (lf 1062960569982205988) (lf 79791760605869320014209028)) (node (lf 131403384971407) (lf 16643981336) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583948877) (lf 138555109113976) (lf 7583948877) (lf 7583948877)) (node (lf 112434676543674628493180980) (lf 891787497707962376) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7748434236364146507923) (lf 1134996726765027356) (lf 828760191998033970) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 1135006070465789992) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 122610311200780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 8117540244724680163336) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237020685) (lf 702640712344371216) (lf 8707854103567829532742) (lf 51129237020685)) (node (lf 33539064504349) (lf 9297996781644673400884) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553297830044) (lf 1062972118746890278) (lf 138553297830044) (lf 138553297830044)) (node (lf 17249050817) (lf 120952453562380) (lf 17249050817) (lf 17249050817))) (node (node (lf 30239724216359) (lf 112155286634520) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 9150512907644345892928) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234301610) (lf 1099000918181838922) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162419) (lf 8707754996888236507156) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1098969576328445988) (lf 1138823)) (node (lf 31338833158153) (lf 1116991671687872536) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410416455883) (lf 9298276015816687157320) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584210991) (lf 120953259155548) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140957189) (lf 3482023) (lf 828753594928267302) (lf 1140957189)) (node (lf 133603213615283) (lf 98966515908636) (lf 133603213615283) (lf 133603213615283)) (node (lf 102158438002440724053245970) (lf 1004403881100640264) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 7305676339897124077576) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 12080144436) (lf 1062950674377441336) (lf 1237015)) (node (lf 66524279136309) (lf 927851479636181032) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 972858889748545556) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 91262015537164) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 221207) (lf 9297996761853464100880) (lf 221207) (lf 221207)) (node (lf 1564859) (lf 1080962874132299828) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 1004413779926663224) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 1098997064119549964) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1220741) (lf 3244369) (lf 1062947375842476068) (lf 1220741)) (node (lf 837765199679471754) (lf 12885426200) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241755211) (lf 963883575726997582) (lf 6241755211) (lf 6241755211)) (node (lf 8657969257) (lf 765686706262343688) (lf 8657969257) (lf 8657969257))) (node (node (lf 13892706443) (lf 3375485) (lf 8707836071577133973542) (lf 13892706443)) (node (lf 29140480991253) (lf 918820091528314908) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995624981) (lf 122604674154504) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950943320) (lf 7748461248061741924360) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84626873552489231146975240) (lf 1135012670153392192) (lf 9002983986652628320312) (lf 84626873552489231146975240)) (node (lf 66524279021593) (lf 138546787287080) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675210) (lf 12818284580) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 891803990382395404) (lf 974959) (lf 974959))) (node (node (lf 1237135) (lf 9298086833846011674640) (lf 1237135) (lf 1237135)) (node (lf 1671368) (lf 113261912113206) (lf 1671368) (lf 1671368)) (node (lf 15503777959) (lf 129749620613180) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 1098959680723779604) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7305658333200028598407) (lf 3211609) (lf 6979813412) (lf 7305658333200028598407)) (node (lf 1351139265865875468) (lf 13825064984) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 7449731147) (lf 16107044948) (lf 7449731147) (lf 7449731147)) (node (lf 16846315731) (lf 666607515668217864) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 89620666875928) (lf 1062942977796046890) (lf 3422724115)) (node (lf 101716973740181) (lf 11677319208) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415315) (lf 122607894986764) (lf 135804250415315) (lf 135804250415315)) (node (lf 1121531563521802424) (lf 8117459179931387346952) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14698127515) (lf 702640708586242064) (lf 1098993765584617532) (lf 14698127515)) (node (lf 138001260109995) (lf 1116988373153251374) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839492372788973043788) (lf 134148203995172) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1958111) (lf 101159096745996) (lf 1958111) (lf 1958111))) (node (node (lf 105563922071696) (lf 85767544340504) (lf 105563922071696) (lf 105563922071696)) (node (lf 127007083520135) (lf 113262180548666) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449960523) (lf 1098987168514957382) (lf 7449960523) (lf 7449960523)) (node (lf 3309863) (lf 828743702276407316) (lf 3309863) (lf 3309863)))) (node (node (node (lf 900799099506311300) (lf 3260771) (lf 990910671452045348) (lf 900799099506311300)) (node (lf 16174669969) (lf 810733698323644444) (lf 16174669969) (lf 16174669969)) (node (lf 7583948817) (lf 105014769737770) (lf 7583948817) (lf 7583948817)) (node (lf 139104933028021) (lf 990866690986508296) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29139004497941) (lf 105564055535656) (lf 891810587452342322) (lf 29139004497941)) (node (lf 101717107957911) (lf 12214255656) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 129757338238988) (lf 48934106603545) (lf 48934106603545)) (node (lf 9298289549712696230074) (lf 990866691792273416) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127537679366701088780) (lf 9150287701274697891856) (lf 8707836091368343273546) (lf 85837127537679366701088780)) (node (lf 68723570860061) (lf 105565196386356) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 1004421475568648234) (lf 778319) (lf 778319)) (node (lf 1157563659344281792) (lf 972886377069330444) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 88859811120685952352403462) (lf 327704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973286921) (lf 117660629778496) (lf 5973286921) (lf 5973286921)) (node (lf 68727060930637) (lf 1004423677276291154) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522869) (lf 8117513229723985657876) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 8707854076080038838292) (lf 90117)) (node (lf 819750800901554310) (lf 11677319192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125705) (lf 7600977402648716738632) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091627) (lf 1098993765584724050) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885787659) (lf 3260777) (lf 1062970465587003428) (lf 2885787659)) (node (lf 131954281660560) (lf 918820090991149084) (lf 131954281660560) (lf 131954281660560)) (node (lf 1513271052682756168) (lf 120959097626716) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 138555110105268) (lf 6789149491433807593480) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 83417800140907063963435012) (lf 1335336) (lf 1062947375842558002) (lf 83417800140907063963435012)) (node (lf 135801968418983) (lf 1135009369000722472) (lf 135801968418983) (lf 135801968418983)) (node (lf 48933972287513) (lf 1004393986301149204) (lf 48933972287513) (lf 48933972287513)) (node (lf 68726792364093) (lf 9003074032256896827400) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230805) (lf 79170474672144) (lf 9002984000946279481426) (lf 121506572230805)) (node (lf 8389140541) (lf 8855337974269622157364) (lf 8389140541) (lf 8389140541)) (node (lf 876647) (lf 1004413779524010034) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 972888576092618764) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3293511) (lf 972870983906312228) (lf 1335443)) (node (lf 10920940896786378440740) (lf 1080963973643681816) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 129206375243915) (lf 13690896460) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175194287) (lf 1098999263142862940) (lf 16175194287) (lf 16175194287))) (node (node (lf 5167620109) (lf 3309941) (lf 8707691956389057855526) (lf 5167620109)) (node (lf 8929043885775664726162) (lf 7379535384781250838556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 133605092909203) (lf 1004411577682149384) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 765686710423339016) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 12215148598) (lf 891813888269008952) (lf 14429642899)) (node (lf 66524279136297) (lf 927853678659469352) (lf 66524279136297) (lf 66524279136297)) (node (lf 104575551798932480008470554) (lf 122605479460884) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609606975708) (lf 108856349065228) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 516111) (lf 8043681215233716191248) (lf 516111) (lf 516111)) (node (lf 11806492703664705601592) (lf 136351522422836) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564517) (lf 101162049855544) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 134148204068876) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764917767) (lf 3195219) (lf 945857082320945188) (lf 4764917767)) (node (lf 4093992997) (lf 963880277192015896) (lf 4093992997) (lf 4093992997)) (node (lf 7315628109) (lf 8855401038958056620110) (lf 7315628109) (lf 7315628109)) (node (lf 1990771) (lf 909801896485683208) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 3539325) (lf 7305739408983605051434) (lf 1187857)) (node (lf 64325524332597) (lf 1080949679992766492) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045589) (lf 81370235961356) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955257345633878072) (lf 9002839845076273135624) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252200188107194376) (lf 117653516222499) (lf 1098979471933636664) (lf 84628054252200188107194376)) (node (lf 105565532897460) (lf 16643981352) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810525) (lf 122609103093796) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 1098969576328445964) (lf 2105591) (lf 2105591))) (node (node (lf 8191210140627507527822) (lf 8855419019271705673744) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 131953610063926) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 1004413780866187334) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 6789167512429386874900) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40133852274697) (lf 3440987) (lf 990900775847247908) (lf 40133852274697)) (node (lf 11745452199) (lf 136347495596056) (lf 11745452199) (lf 11745452199)) (node (lf 131405532684431) (lf 136353804124246) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528306159701) (lf 666607518621007880) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12013707411) (lf 810737553593761820) (lf 8117477213021594533930) (lf 12013707411)) (node (lf 134152768102578) (lf 900818886352863272) (lf 134152768102578) (lf 134152768102578)) (node (lf 135804116164807) (lf 111057050353676) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 8117477194329896861704) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 918813493921251344) (lf 120953259130940) (lf 14698373275)) (node (lf 1126004372998078618) (lf 7527091336166825705524) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053766813) (lf 105014501015590) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 101162049536012) (lf 8658067569) (lf 8658067569))) (node (node (lf 1368227) (lf 1134992876326060056) (lf 1368227) (lf 1368227)) (node (lf 1035941177416278150) (lf 136351925076026) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906726091) (lf 1004421477716131914) (lf 15906726091) (lf 15906726091)) (node (lf 3375405) (lf 945837291111677972) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 828753594659684388) (lf 155655)) (node (lf 8486322024707295297670) (lf 864790088797028376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 963880277192114248) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063399416012) (lf 118754235899992) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 11476787339) (lf 3195245) (lf 1099008059235991588) (lf 11476787339)) (node (lf 32439284441139) (lf 1134992876326158364) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 1004384089891045384) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 8117315064743311228936) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626117) (lf 11678277678) (lf 1098976173398753330) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 105558753935400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691760790363645214744) (lf 122605479100436) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 114852675792889672121417788) (lf 81367887151116) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990879889489084564) (lf 7379508356586416799760) (lf 8707854113463434182744) (lf 990879889489084564)) (node (lf 68723570810909) (lf 112162266251316) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925351) (lf 122607492726834) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 972892974139195404) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 1098971775351734308) (lf 1409359877)) (node (lf 3959808043) (lf 102260219002904) (lf 3959808043) (lf 3959808043)) (node (lf 129207314768011) (lf 117661435084876) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911023) (lf 134148204068959) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 3424633) (lf 990883183661121574) (lf 5301739535)) (node (lf 33538930286643) (lf 864776895999770652) (lf 33538930286643) (lf 33538930286643)) (node (lf 133055269986450) (lf 1004418174752014344) (lf 133055269986450) (lf 133055269986450)) (node (lf 66528440295481) (lf 7453286321284087955464) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 963870385950048390) (lf 12483584058) (lf 8117477220718175928376) (lf 963870385950048390)) (node (lf 66524816023605) (lf 1117004865827602472) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439131) (lf 1099000914557960212) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 120952453365772) (lf 1056891) (lf 1056891))) (node (node (lf 1319055) (lf 112159850332176) (lf 1319055) (lf 1319055)) (node (lf 12953526433) (lf 105565330604086) (lf 12953526433) (lf 12953526433)) (node (lf 7047274567) (lf 122609103093820) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 828743699055018004) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208302727) (lf 3342675) (lf 1062950674377408548) (lf 11208302727)) (node (lf 7315365931) (lf 1135017065582231576) (lf 7315365931) (lf 7315365931)) (node (lf 14832738507) (lf 136353267253326) (lf 14832738507) (lf 14832738507)) (node (lf 7718199347) (lf 74773770108936) (lf 7718199347) (lf 7718199347))) (node (node (lf 2214731789) (lf 3441023) (lf 8707691958588081111082) (lf 2214731789)) (node (lf 33538661720085) (lf 131951865233436) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 91265840758796) (lf 1761367) (lf 1761367)) (node (lf 141303956283609) (lf 972852292208787464) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6107144219) (lf 688195) (lf 1062958370958917692) (lf 6107144219)) (node (lf 136352328261814) (lf 7527082325669036064814) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725718605901) (lf 118753631862820) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056439) (lf 909820588183601164) (lf 2056439) (lf 2056439))) (node (node (lf 4362346525) (lf 85764591550488) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 864793388674187322) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820840) (lf 1004421477447696454) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178789) (lf 801722104512135188) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605864921497911300) (lf 3244381) (lf 972888576092618788) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 14630469656) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998018190) (lf 138553095848026) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727329169461) (lf 801715503818375176) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013756563) (lf 10940022812) (lf 9003001993354556440618) (lf 12013756563)) (node (lf 134152768102548) (lf 963869282075574312) (lf 134152768102548) (lf 134152768102548)) (node (lf 8191327264458147414166) (lf 118753631862796) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599003) (lf 8117513223126915891208) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569883) (lf 702640709391581200) (lf 134148204068924) (lf 51131384569883)) (node (lf 35738222026781) (lf 7084387492795500675124) (lf 35738222026781) (lf 35738222026781)) (node (lf 138553297944732) (lf 1004421475300212774) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657969217) (lf 111055640952844) (lf 8657969217) (lf 8657969217))) (node (node (lf 6778331173) (lf 102258474024984) (lf 6778331173) (lf 6778331173)) (node (lf 5973286983) (lf 9298059838636526469184) (lf 5973286983) (lf 5973286983)) (node (lf 16846250187) (lf 122609103339594) (lf 16846250187) (lf 16846250187)) (node (lf 3408175) (lf 1062930883168141332) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 990883183660941348) (lf 1138821)) (node (lf 31338833174537) (lf 963869282075574296) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291179273090748661770) (lf 131954818023496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 138554573168844) (lf 1062972122102333528) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 13624500363) (lf 3375473) (lf 765703203097755686) (lf 13624500363)) (node (lf 102816619602099) (lf 7084360458003596869660) (lf 102816619602099) (lf 102816619602099)) (node (lf 63228026183699) (lf 122604673597448) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130803) (lf 6567806576947399835656) (lf 16712130803) (lf 16712130803))) (node (node (lf 98966046916740) (lf 981883685752750132) (lf 972878680487854136) (lf 98966046916740)) (node (lf 35737953558581) (lf 1116998268757737512) (lf 35737953558581) (lf 35737953558581)) (node (lf 136354006221000) (lf 1004413777510744084) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067245789) (lf 81370839941132) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270363) (lf 100065222246416) (lf 1062970465587101788) (lf 270363)) (node (lf 516151) (lf 9298086853637220974644) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 891817741928415288) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 990910671452045324) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 972875381952888868) (lf 2483200005)) (node (lf 129205167055019) (lf 900825483422728216) (lf 129205167055019) (lf 129205167055019)) (node (lf 1053962173263995018) (lf 138552156323916) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 7584211053) (lf 666607512983797768) (lf 7584211053) (lf 7584211053))) (node (node (lf 11745239183) (lf 3539321) (lf 8707755006783841157158) (lf 11745239183)) (node (lf 33538661834789) (lf 900805693018800156) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327403610195) (lf 990866691188293640) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306077753) (lf 828737102253850632) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48932092846101) (lf 927847087293972544) (lf 8117513249515194957880) (lf 48932092846101)) (node (lf 35737953443865) (lf 1117005965339246632) (lf 35737953443865) (lf 35737953443865)) (node (lf 120410684874907) (lf 122607492284452) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 765703198936973324) (lf 1007735) (lf 1007735))) (node (node (lf 1269903) (lf 8043708236831480463376) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 918834385179476022) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 120952655151164) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 990873288056274964) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 115454224334884) (lf 11208417415)) (node (lf 7315169293) (lf 1080976068271767576) (lf 7315169293) (lf 7315169293)) (node (lf 129757137707210) (lf 14630469716) (lf 129757137707210) (lf 129757137707210)) (node (lf 16443662515) (lf 6124985639985762959368) (lf 16443662515) (lf 16443662515))) (node (node (lf 87970662170760) (lf 819744752043212816) (lf 972870983906459690) (lf 87970662170760)) (node (lf 93091568025198314593337380) (lf 9298275991627431346204) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 97862910623756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284696) (lf 1098953083654209544) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10537361555) (lf 16644333688) (lf 972892974139195452) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 109962840309806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51132995575837) (lf 6980100132) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023663) (lf 1062942977795899404) (lf 2023663) (lf 2023663))) (node (node (lf 10805813393) (lf 900805692213133336) (lf 10805813393) (lf 10805813393)) (node (lf 113812943986823) (lf 9298059835337991585850) (lf 113812943986823) (lf 113812943986823)) (node (lf 108807751488355205353373736) (lf 122608834904134) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326245) (lf 7305739396888977145876) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110510650499207) (lf 3514795) (lf 1098989367538040868) (lf 110510650499207)) (node (lf 8781505959233624260750) (lf 16912449560) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302231057) (lf 9298276037806919712880) (lf 5302231057) (lf 5302231057)) (node (lf 139104933028083) (lf 909801896485879816) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 98966985670696) (lf 7969822200036403380274) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 864791188308672552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 6980100108) (lf 1777753) (lf 1777753)) (node (lf 16846250203) (lf 972852293282758664) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569877) (lf 7895909104260166680592) (lf 1062958370959196230) (lf 51131384569877)) (node (lf 68723570860085) (lf 7379562419573154644020) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 1099000915765919782) (lf 1826911) (lf 1826911)) (node (lf 17249018097) (lf 6979813388) (lf 17249018097) (lf 17249018097))) (node (node (lf 30239724199943) (lf 113254932480024) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166964745) (lf 12885590080) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 972892974609006674) (lf 1941613) (lf 1941613)) (node (lf 3309875) (lf 8117477200926966628372) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 828755793682972708) (lf 1204359)) (node (lf 57728185999397) (lf 1135006070465789976) (lf 57728185999397) (lf 57728185999397)) (node (lf 129206509478091) (lf 113263388508236) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449731119) (lf 122610311299164) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946296333) (lf 3539313) (lf 7305739406784581795878) (lf 1946296333)) (node (lf 102816619585683) (lf 8855247889082935050268) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438020455122562727954) (lf 105012487749640) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 7453250292487068925960) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 1135006073083625524) (lf 1098979471933276216) (lf 3691192343)) (node (lf 35737953558569) (lf 109956800512040) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398278219) (lf 1004421474092253204) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653533) (lf 93461307228172) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 221199) (lf 105562780467216) (lf 221199) (lf 221199)) (node (lf 1564855) (lf 1135006070466052148) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 1004418177973239864) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 120953259130892) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3260753) (lf 1098976173398310948) (lf 1105927)) (node (lf 1053944579064422562) (lf 1116998268757737496) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7315497035) (lf 13825114190) (lf 7315497035) (lf 7315497035)) (node (lf 13577380161132323242088) (lf 801715503818178568) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 3391869) (lf 990883184466690086) (lf 11745222791)) (node (lf 64324987412517) (lf 112160655638556) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 1062924286098661384) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943288) (lf 7969822176946659196936) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84628054144109948558278664) (lf 13423108168) (lf 990893080071340088) (lf 84628054144109948558278664)) (node (lf 106115288719541) (lf 14362001448) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191345281055680184474) (lf 14965768228) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974943) (lf 972868784883023884) (lf 974943) (lf 974943))) (node (node (lf 1564823) (lf 9664364560) (lf 1564823) (lf 1564823)) (node (lf 13691846788) (lf 12214501430) (lf 13691846788) (lf 13691846788)) (node (lf 1108016365720617126) (lf 129757338239036) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391773) (lf 6789149498030877360148) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3227993) (lf 129749620326436) (lf 1122313)) (node (lf 1433647) (lf 1080977167783411736) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 16643981396) (lf 5302181903) (lf 5302181903)) (node (lf 16846315699) (lf 7305577260705321746440) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 98966985670680) (lf 1098971775351881770) (lf 5570207763)) (node (lf 134702591025331) (lf 1116988373152940072) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441748119) (lf 12818284556) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410315055288) (lf 891787499989942280) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12550627475) (lf 79167521751056) (lf 990910671452045372) (lf 12550627475)) (node (lf 138001260109979) (lf 119858445107246) (lf 138001260109979) (lf 138001260109979)) (node (lf 12839352759550854397980) (lf 134155384815652) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1958079) (lf 891813885987192844) (lf 1958079) (lf 1958079))) (node (node (lf 303139) (lf 981870486713761816) (lf 303139) (lf 303139)) (node (lf 127008023109831) (lf 12482936890) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 1099000917913403462) (lf 8255266891) (lf 8255266891)) (node (lf 3326247) (lf 8707691946493453205524) (lf 3326247) (lf 3326247)))) (node (node (node (lf 109960357789828) (lf 3309923) (lf 118754235842596) (lf 109960357789828)) (node (lf 16174817425) (lf 819740897712603164) (lf 16174817425) (lf 16174817425)) (node (lf 7583932489) (lf 105015306608690) (lf 7583932489) (lf 7583932489)) (node (lf 138555110105330) (lf 74773770305544) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 46731190542357) (lf 109955995164712) (lf 909824986230259762) (lf 46731190542357)) (node (lf 135802102669491) (lf 1116992771199516712) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426882121) (lf 134148203995148) (lf 66526426882121) (lf 66526426882121)) (node (lf 2072701) (lf 8707854069482969071624) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 810727101253877776) (lf 1062960569982451786) (lf 85837127663781805736280084)) (node (lf 4362575925) (lf 9150449850652492824628) (lf 4362575925) (lf 4362575925)) (node (lf 1827035) (lf 1062972119015325738) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 990900775847247884) (lf 3162371) (lf 3162371))) (node (node (lf 100617059360903) (lf 136347495235608) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028745) (lf 119859653066816) (lf 7047028745) (lf 7047028745)) (node (lf 8389533805) (lf 115455701016658) (lf 8389533805) (lf 8389533805)) (node (lf 3359031) (lf 9002956945263654748180) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 1062930883168501780) (lf 155653)) (node (lf 1035927981531652258) (lf 1080959575597105176) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14564270217) (lf 112163608428616) (lf 14564270217) (lf 14564270217)) (node (lf 132507057873101) (lf 1099000918718709842) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5033271307) (lf 3309929) (lf 1098999263142838308) (lf 5033271307)) (node (lf 131954281660560) (lf 85767544438812) (lf 131954281660560) (lf 131954281660560)) (node (lf 1513252360850833424) (lf 74773166129160) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 2023543) (lf 747672308961034248) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840614172431630340) (lf 548904) (lf 1098976173398392882) (lf 83418980840614172431630340)) (node (lf 135801968320663) (lf 900825483422728232) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865689) (lf 1004400583371014164) (lf 66526426865689) (lf 66526426865689)) (node (lf 114852675792889672658419804) (lf 81366276538380) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506840682645) (lf 963849490866176016) (lf 9003002015344788996178) (lf 121506840682645)) (node (lf 68723839311901) (lf 9298059832039456702516) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 972875382422962226) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 990902974870536204) (lf 3285391) (lf 3285391)))) (node (node (node (lf 729663413244969092) (lf 3342663) (lf 990885382684229668) (lf 729663413244969092)) (node (lf 10920940896786378440712) (lf 1116992771199516696) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 129207314800843) (lf 1117004865827668044) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 1099000919389798492) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 9002839861568947552294) (lf 81000833945388945089052676)) (node (lf 8929061900174174208146) (lf 102265050841116) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 133605361344659) (lf 909801897895477256) (lf 133605361344659) (lf 133605361344659)) (node (lf 9150697582724241866934) (lf 8707628889501600137224) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159239) (lf 1080963977066709046) (lf 8707755016679445807160) (lf 12282159239)) (node (lf 66524279136281) (lf 963882476215304232) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 1062930883168428052) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606910172) (lf 111055640756236) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 86441664369572614215221262) (lf 109960827043856) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 138550545711156) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 122607895380024) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 1099008059235991564) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4765048839) (lf 3227987) (lf 972878680487821348) (lf 4765048839)) (node (lf 2885984269) (lf 13422362648) (lf 2885984269) (lf 2885984269)) (node (lf 6241755149) (lf 119860592590926) (lf 6241755149) (lf 6241755149)) (node (lf 7852679251) (lf 945830694041518088) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973581) (lf 3359103) (lf 7969822195638356869162) (lf 1140973581)) (node (lf 31339638464533) (lf 1134992876326518812) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262711230546) (lf 122605478772748) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905775554777) (lf 891787497708158984) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1946378259) (lf 117653516222531) (lf 972886377069330492) (lf 1946378259)) (node (lf 1116998273120780468) (lf 16912449576) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 51133398294605) (lf 115455096930340) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105583) (lf 828755793682972684) (lf 2105583) (lf 2105583))) (node (node (lf 1318945) (lf 131951059927056) (lf 1318945) (lf 1318945)) (node (lf 47834057990151) (lf 136351656640566) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129453998121) (lf 945864779774967878) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440927) (lf 765693304540315668) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40134926016521) (lf 3473755) (lf 108858631045156) (lf 40134926016521)) (node (lf 11745452175) (lf 138546787287064) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998051014) (lf 138552827412566) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867093) (lf 8707529810309797806088) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161191059) (lf 819744752848519196) (lf 8117540263416377835562) (lf 14161191059)) (node (lf 1098979476296319124) (lf 918833285130780712) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 118211661586583) (lf 122609103093772) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 909801898499457032) (lf 8255135803) (lf 8255135803))) (node (node (lf 8043618171440365453450) (lf 927820693310210064) (lf 1062970465587003452) (lf 8043618171440365453450)) (node (lf 1126004372998013082) (lf 7896026217641687826484) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139103053652125) (lf 122606687060006) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658067521) (lf 1062950674377408524) (lf 8658067521) (lf 8658067521))) (node (node (lf 1400995) (lf 95660598951960) (lf 1400995) (lf 1400995)) (node (lf 1035945575462789254) (lf 138550948364346) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906726059) (lf 990902975072010314) (lf 15906726059) (lf 15906726059)) (node (lf 3391789) (lf 972858889278554132) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 91263491948580) (lf 155659)) (node (lf 31338833174565) (lf 900818886352863256) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829174300683) (lf 13422461000) (lf 58829174300683) (lf 58829174300683)) (node (lf 138554573168874) (lf 122610042863704) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 13624270987) (lf 3244397) (lf 6789167522324991524902) (lf 13624270987)) (node (lf 63225610018867) (lf 783712102706954268) (lf 63225610018867) (lf 63225610018867)) (node (lf 63227757764691) (lf 74771018842120) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147447) (lf 747672311913824264) (lf 8121147447) (lf 8121147447))) (node (node (lf 810733704834072708) (lf 819754099167117364) (lf 891813885987225656) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 963875879145439272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043081) (lf 891794096455729172) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852565098911132447113276) (lf 945837291111350284) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 120957017759898) (lf 7527082309176361648144) (lf 9003002018643323879512) (lf 120957017759898)) (node (lf 8389107741) (lf 9298077846437966217268) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 1062972119552196658) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 990907372917112844) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3260747) (lf 828760191729549348) (lf 2483101701)) (node (lf 3154468875) (lf 12482723864) (lf 3154468875) (lf 3154468875)) (node (lf 1053962173398221003) (lf 119860458373196) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16040714415) (lf 134155384815720) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 3449251) (lf 91266444918822) (lf 5301985295)) (node (lf 31339638579237) (lf 105563585773596) (lf 31339638579237) (lf 31339638579237)) (node (lf 133055538421906) (lf 972852292678778888) (lf 133055538421906) (lf 133055538421906)) (node (lf 70926621122665) (lf 8117369107938839773192) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 48929945346057) (lf 1080966176089964602) (lf 909828286778523704) (lf 48929945346057)) (node (lf 31339638497305) (lf 1135019264605519912) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003542139083) (lf 105014500835364) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 6979616780) (lf 1056887) (lf 1056887))) (node (node (lf 1564833) (lf 9150503874056812068880) (lf 1564833) (lf 1564833)) (node (lf 17248559289) (lf 9150449851752004452406) (lf 17248559289) (lf 17248559289)) (node (lf 7047274535) (lf 118760074313788) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 81367887282196) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 1098979471933243428) (lf 13355786375)) (node (lf 7315218445) (lf 112155823800344) (lf 7315218445) (lf 7315218445)) (node (lf 15906480331) (lf 138552290541646) (lf 15906480331) (lf 15906480331)) (node (lf 16577896691) (lf 1062924286097981448) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035172900632860393480) (lf 3506559) (lf 9002839863767970807850) (lf 10035172900632860393480)) (node (lf 64325524299813) (lf 136349911810076) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106587207) (lf 122606686879756) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283577) (lf 990866690986704904) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107127827) (lf 14362632278) (lf 972888576092618812) (lf 6107127827)) (node (lf 136352328261812) (lf 98967723868206) (lf 136352328261812) (lf 136352328261812)) (node (lf 51133398229021) (lf 122610042732580) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056431) (lf 972870983906312204) (lf 2056431) (lf 2056431))) (node (node (lf 2214797329) (lf 810733698323546136) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821732469624815622) (lf 105565599039546) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 990900776048754758) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195173) (lf 8707664924895688933396) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869319544422404) (lf 3277149) (lf 990902974870536228) (lf 79791760605869319544422404)) (node (lf 96218744414351) (lf 1135026961187029016) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092016033906830) (lf 136355548954736) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389300) (lf 828737101985251336) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161240211) (lf 1080953531236483100) (lf 1062942977796407338) (lf 14161240211)) (node (lf 1499191) (lf 12080021544) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 122610042732556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980598971) (lf 945830695518486536) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143888187405) (lf 6641530507245635469328) (lf 1099008059235991612) (lf 18143888187405)) (node (lf 68723839311931) (lf 837768492375031860) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616763637916) (lf 91266445205542) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249050873) (lf 115454224334860) (lf 17249050873) (lf 17249050873))) (node (node (lf 88255274414891845003001860) (lf 105557411561496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 112163071557696) (lf 7047028807) (lf 7047028807)) (node (lf 16846250155) (lf 1062960569982378058) (lf 16846250155) (lf 16846250155)) (node (lf 3457327) (lf 1098959680723976212) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 91266444738596) (lf 1204357)) (node (lf 57728185999399) (lf 12080021528) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291233316286277107722) (lf 136352864600136) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1957999) (lf 1098997064119607384) (lf 1957999) (lf 1957999))) (node (node (lf 909820593553129611) (lf 3408241) (lf 8707628905994274553894) (lf 909820593553129611)) (node (lf 100617462112403) (lf 7379508363183486566428) (lf 100617462112403) (lf 100617462112403)) (node (lf 102158438020456222141603906) (lf 1004393985495842824) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 6789167505832317108232) (lf 16712130791) (lf 16712130791))) (node (node (lf 810733704834072708) (lf 12080021539) (lf 990893079265771576) (lf 810733704834072708)) (node (lf 31339772813353) (lf 1135012667535654952) (lf 31339772813353) (lf 31339772813353)) (node (lf 136354006221000) (lf 945837291984273428) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067180253) (lf 1062930883167813644) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270359) (lf 7084387473004291375120) (lf 270359) (lf 270359)) (node (lf 516143) (lf 963869282075836468) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 891813887665029176) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 118754235842572) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3178833) (lf 990889780730806308) (lf 10000343173)) (node (lf 129204361715851) (lf 927847081589604376) (lf 129204361715851) (lf 129204361715851)) (node (lf 1053962173398212746) (lf 9150666036628746534988) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7584211049) (lf 74769206706184) (lf 7584211049) (lf 7584211049))) (node (node (lf 13892722831) (lf 3187075) (lf 8117540261217354580006) (lf 13892722831)) (node (lf 33538661834773) (lf 109961632350236) (lf 33538661834773) (lf 33538661834773)) (node (lf 48933972369429) (lf 1004423672310235144) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528305946681) (lf 7305739390291907379208) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 48930482233353) (lf 981890282822516800) (lf 972878681561825336) (lf 48930482233353)) (node (lf 66524816023593) (lf 688168) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407855771) (lf 105015708942372) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007727) (lf 828753594659684364) (lf 1007727) (lf 1007727))) (node (node (lf 1564827) (lf 113259361976336) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 112162400469046) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 122610311200828) (lf 16577781959) (lf 16577781959)) (node (lf 3473689) (lf 81370840072212) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355901063) (lf 3539287) (lf 118753161871396) (lf 13355901063)) (node (lf 7315365901) (lf 1117004865827602456) (lf 7315365901) (lf 7315365901)) (node (lf 1695823) (lf 1117012562409111636) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 6272559592575707807752) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 918823943845543952) (lf 990885382684377130) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 810743593928343592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215052822) (lf 122607492284428) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315284664) (lf 7453376393276635529224) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361547) (lf 16912769148) (lf 990907372917112892) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 9150503890549486485550) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 129749620613156) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023647) (lf 1098971775351734284) (lf 2023647) (lf 2023647))) (node (node (lf 12953329821) (lf 918820090991050776) (lf 12953329821) (lf 12953329821)) (node (lf 127008023060679) (lf 112162668904506) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 1062958370959122502) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 7969822183543728963604) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110510650499205) (lf 3162467) (lf 972892974139195428) (lf 110510650499205)) (node (lf 12953444497) (lf 1117024657037197336) (lf 12953444497) (lf 12953444497)) (node (lf 7583948873) (lf 105013293342740) (lf 7583948873) (lf 7583948873)) (node (lf 136905641320629) (lf 945830694041714696) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 46730922074131) (lf 100066497314856) (lf 8707691962986127622194) (lf 46730922074131)) (node (lf 93696104730989123407757334) (lf 900819985864507432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603593) (lf 14966128652) (lf 48934106603593) (lf 48934106603593)) (node (lf 16846250171) (lf 8707836055084459556872) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569869) (lf 8043483056850111528976) (lf 945866979402203210) (lf 51131384569869)) (node (lf 4094124061) (lf 864790090139303988) (lf 4094124061) (lf 4094124061)) (node (lf 778331) (lf 105014769451050) (lf 778331) (lf 778331)) (node (lf 17249018049) (lf 129749620326412) (lf 17249018049) (lf 17249018049))) (node (node (lf 88859811084653856798556166) (lf 5637472280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 1116998268757901376) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584194667) (lf 1004421478253002834) (lf 7584194667) (lf 7584194667)) (node (lf 3326259) (lf 909808495569223700) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 93462515236900) (lf 1335431)) (node (lf 57727112224777) (lf 864791188308672536) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813212455051) (lf 8855365009061525962828) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194347) (lf 1062970465587028060) (lf 16175194347) (lf 16175194347))) (node (node (lf 42333143965709) (lf 3178869) (lf 7969822193439333613606) (lf 42333143965709)) (node (lf 133603213631667) (lf 9297969746852769595420) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020456222074355730) (lf 74773166522376) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 7748398197666958622728) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 837769597188259894) (lf 7748524324844804292664) (lf 5838675991)) (node (lf 35737953558553) (lf 963880277192015912) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626072694859) (lf 990873288258060308) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104664527069) (lf 97859890610188) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 778267) (lf 9150449830861283524624) (lf 778267) (lf 778267)) (node (lf 1564847) (lf 117659824472116) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 972882535221231672) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 1062970465587003404) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3293521) (lf 101159096746020) (lf 2617319431)) (node (lf 1053937981793255562) (lf 1135012667535654936) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5167996941) (lf 1080977167783460942) (lf 5167996941) (lf 5167996941)) (node (lf 16175194349) (lf 828737101985054728) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892706439) (lf 3416479) (lf 1062940778773151782) (lf 13892706439)) (node (lf 64324987412501) (lf 113260167282716) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672078421) (lf 1062972116733624328) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955258445950812216) (lf 8117396129536604045320) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107210772) (lf 13691543628) (lf 8707854095871248138296) (lf 84628054252200188107210772)) (node (lf 136901614297269) (lf 1135024762163740712) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956933029675162) (lf 108858027065380) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 909407) (lf 990883183660941324) (lf 909407) (lf 909407))) (node (node (lf 1826967) (lf 1116971880478834704) (lf 1826967) (lf 1826967)) (node (lf 13691846788) (lf 1116992771199762486) (lf 13691846788) (lf 13691846788)) (node (lf 66527500754985) (lf 134148203995196) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440925) (lf 747678906030800916) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13745036271623) (lf 3277145) (lf 134148203708452) (lf 13745036271623)) (node (lf 11142328850567594852390) (lf 1117005965339246616) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131405532717255) (lf 16912449620) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 7453151213295266594824) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 100066497314840) (lf 8117459198623085019178) (lf 5570453523)) (node (lf 134702322573461) (lf 819754091852234792) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415303) (lf 14965768204) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410180837560) (lf 8707754990291166740488) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14698111123) (lf 810727101253746704) (lf 118754235842620) (lf 14698111123)) (node (lf 138001260044443) (lf 9150666020136072118318) (lf 138001260044443) (lf 138001260044443)) (node (lf 12839492372788972978204) (lf 860280998456541222) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 9445859000902036996286) (lf 909828284765110284) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 319523) (lf 10469212184) (lf 319523) (lf 319523)) (node (lf 118211393151111) (lf 117660227125306) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 945866978798223434) (lf 7181262891) (lf 7181262891)) (node (lf 3424553) (lf 9002839851673342902292) (lf 3424553) (lf 3424553)))) (node (node (node (lf 109960827576454) (lf 3178857) (lf 1062968266563715108) (lf 109960827576454)) (node (lf 12886327440) (lf 837755296490520604) (lf 12886327440) (lf 12886327440)) (node (lf 5167980561) (lf 105015709261880) (lf 5167980561) (lf 5167980561)) (node (lf 1135043461982863540) (lf 1062924286098178056) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 46730922074117) (lf 112161125400616) (lf 972875381952970802) (lf 46730922074117)) (node (lf 101717107859607) (lf 864793387331960872) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106505241) (lf 134155384815628) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727329366109) (lf 9003001974662858768392) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280076) (lf 864770297587630096) (lf 1098989367538286666) (lf 85837127663781805736280076)) (node (lf 35738221977629) (lf 9298023803242437673012) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827031) (lf 1004403883919212594) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 108858631045132) (lf 3187075) (lf 3187075))) (node (node (lf 127005875364007) (lf 138546786926616) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 131954281152576) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584194637) (lf 122609640210514) (lf 7584194637) (lf 7584194637)) (node (lf 3424567) (lf 8117540251321749930004) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 765703198936973348) (lf 548869)) (node (lf 1035923583015338118) (lf 819754091852234776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118760746303624) (lf 8043708267617806041160) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104127639757) (lf 990910671653404760) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5033287691) (lf 3342697) (lf 129749620686884) (lf 5033287691)) (node (lf 16107700368) (lf 10469310492) (lf 16107700368) (lf 16107700368)) (node (lf 12396716463577138528272) (lf 122604673400840) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 8121147507) (lf 7748380183268449107976) (lf 8121147507) (lf 8121147507))) (node (node (lf 83418980840616371454885892) (lf 131952334995496) (lf 9002983983354093436978) (lf 83418980840616371454885892)) (node (lf 7010591510958326464662) (lf 918839882200645672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426767385) (lf 828743701672427540) (lf 66526426767385) (lf 66526426767385)) (node (lf 114852675792889672658419772) (lf 747678904554258444) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 87971467575444) (lf 9664004112) (lf 1062964968028962898) (lf 87971467575444)) (node (lf 4094074909) (lf 7600977391653600460852) (lf 4094074909) (lf 4094074909)) (node (lf 942187) (lf 1004423675128807474) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 111057654333452) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3162443) (lf 93465468026916) (lf 1089541)) (node (lf 10920940896786378424328) (lf 864793387331960856) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 120410416439435) (lf 1135019264605585484) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 129749620686943) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 3375481) (lf 891803990382575654) (lf 1171471)) (node (lf 8929061901273685835922) (lf 8855274910680699322396) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133055538446547) (lf 1004413776705437704) (lf 133055538446547) (lf 133055538446547)) (node (lf 2039929) (lf 9002776794681489833992) (lf 2039929) (lf 2039929))) (node (node (lf 14429642887) (lf 1135007172595253302) (lf 9002902921859335503928) (lf 14429642887)) (node (lf 35737953542185) (lf 13690830888) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608357357895706) (lf 1062972117538930708) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548161054703836) (lf 115454224138252) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1319067) (lf 7600977371862391160848) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705601568) (lf 837769591886659638) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449944167) (lf 108858027065404) (lf 7449944167) (lf 7449944167)) (node (lf 3227925) (lf 747678904554389524) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9597689991) (lf 3277139) (lf 990893079265738788) (lf 9597689991)) (node (lf 7315218469) (lf 1080973869248479256) (lf 7315218469) (lf 7315218469)) (node (lf 7315496973) (lf 8855419053356566134862) (lf 7315496973) (lf 7315496973)) (node (lf 7852679219) (lf 972852292208394248) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973577) (lf 3383707) (lf 8117396148228301717546) (lf 1140973577)) (node (lf 64325255864357) (lf 117658213859356) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544200349672429731860) (lf 6375637004) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 136905775554745) (lf 909801896486076424) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1946378251) (lf 688163) (lf 990900775847247932) (lf 1946378251)) (node (lf 1116998273120780468) (lf 1117024657037197352) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725718605909) (lf 122609640030244) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105567) (lf 93462515236876) (lf 2105567) (lf 2105567))) (node (node (lf 2214830105) (lf 136349106503696) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768226848834) (lf 9150666024534118629430) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500509225) (lf 1004418178912763974) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490079) (lf 801722101559345172) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926082057) (lf 3490139) (lf 1062958370958917668) (lf 40134926082057)) (node (lf 16040452267) (lf 14362001432) (lf 16040452267) (lf 16040452267)) (node (lf 999912930287337614) (lf 131956025983066) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867061) (lf 747672307484622856) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013723795) (lf 837759151358033948) (lf 8707836073776157229098) (lf 12013723795)) (node (lf 1098979476296319124) (lf 927840484519739432) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804116164759) (lf 115455096930316) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599027) (lf 8707773004689676255240) (lf 16980599027) (lf 16980599027))) (node (node (lf 1286173) (lf 9663873040) (lf 1098999263142838332) (lf 1286173)) (node (lf 9224227823600260169882) (lf 100067638165556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553297944780) (lf 1004411579695415334) (lf 138553297944780) (lf 138553297944780)) (node (lf 8658034801) (lf 1098979471933243404) (lf 8658034801) (lf 8658034801))) (node (node (lf 1466531) (lf 98959536488472) (lf 1466531) (lf 1466531)) (node (lf 1035945575865442438) (lf 109964048269376) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040943819) (lf 1004423676739420234) (lf 16040943819) (lf 16040943819)) (node (lf 3457325) (lf 990873288056471572) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 909818389160312868) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 918833285130780696) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385855918146) (lf 117661166649416) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 131957302051020) (lf 1062968272133914712) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 11476885643) (lf 3260781) (lf 765703200144965670) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 9150368772665060474908) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 63227623530515) (lf 105012487553032) (lf 63227623530515) (lf 63227623530515)) (node (lf 7986798679) (lf 8707610875103090622472) (lf 7986798679) (lf 7986798679))) (node (node (lf 85771907383428) (lf 837768497676632116) (lf 909828284765143096) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 981890277923356712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564376776) (lf 1004411578487455764) (lf 14564376776) (lf 14564376776)) (node (lf 114852675792886373586534460) (lf 972858889278226444) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 120956816408724) (lf 98965710602256) (lf 1062968266563846232) (lf 120956816408724)) (node (lf 532543) (lf 927840484922605620) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 1099000916571226162) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 115455700910092) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 97860561813540) (lf 1409392645)) (node (lf 7181033515) (lf 1080966172666970136) (lf 7181033515) (lf 7181033515)) (node (lf 981897982156300426) (lf 131955086458956) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8855513644349823500462) (lf 1099008059235991647) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956875) (lf 3473785) (lf 1062940778772791334) (lf 9731956875)) (node (lf 31339638579221) (lf 9298023790048298139676) (lf 31339638579221) (lf 31339638579221)) (node (lf 1089990970954113170) (lf 1004421473286946824) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 70926621122617) (lf 801715507442368520) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 31337759285257) (lf 1135009371618508858) (lf 8707773031077955321912) (lf 31337759285257)) (node (lf 66524279119913) (lf 963883575726948392) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733373595) (lf 122606686879780) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 129749620129804) (lf 1056879) (lf 1056879))) (node (node (lf 1826977) (lf 927820693713305616) (lf 1826977) (lf 1826977)) (node (lf 1153027620231119008) (lf 7896107283534492270646) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 118753631862844) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 909808493555646484) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3490133) (lf 108856349261860) (lf 11208351879)) (node (lf 4093943821) (lf 981896874993221656) (lf 4093943821) (lf 4093943821)) (node (lf 130306960629963) (lf 9150666037728258162766) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846332147) (lf 1098953083653816328) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956873) (lf 89619861667856) (lf 891806189405831210) (lf 9731956873)) (node (lf 64325524299797) (lf 138548935098396) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215151174) (lf 93464864047116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641107641) (lf 74773770502152) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6107127819) (lf 14631067738) (lf 111057654333500) (lf 6107127819)) (node (lf 1531963) (lf 837765193840148526) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 120952655151140) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 990885382684229644) (lf 2056415) (lf 2056415))) (node (node (lf 4362346521) (lf 837755296490422296) (lf 4362346521) (lf 4362346521)) (node (lf 118211393167559) (lf 9298023806540972556346) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751456828358694338600) (lf 1004423676470984774) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260709) (lf 9002812830075578630164) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605869320014209030) (lf 3293533) (lf 111057654333476) (lf 79791760605869320014209030)) (node (lf 131403384971431) (lf 16107044888) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302231113) (lf 138554572243056) (lf 5302231113) (lf 5302231113)) (node (lf 112434528969722038816768052) (lf 74770817515528) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161436819) (lf 1116982328255512604) (lf 9003074050948594499626) (lf 14161436819)) (node (lf 31339772796967) (lf 1080962874132037672) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 120952655151116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315739) (lf 9002956938666584981512) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537050976269) (lf 7379400270195359711248) (lf 972886378143219782) (lf 33537050976269)) (node (lf 4094124085) (lf 102266661453876) (lf 4094124085) (lf 4094124085)) (node (lf 1135028616763637916) (lf 1062954526560845862) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249050865) (lf 118753161871372) (lf 17249050865) (lf 17249050865))) (node (node (lf 1368103) (lf 109955994943512) (lf 1368103) (lf 1368103)) (node (lf 4899528713) (lf 113262583201856) (lf 4899528713) (lf 4899528713)) (node (lf 15772246187) (lf 1098989367538212938) (lf 15772246187) (lf 15772246187)) (node (lf 3506479) (lf 8117459186528457113620) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1062940778772611108) (lf 1335429)) (node (lf 57727112241161) (lf 1080962874132037656) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 138551887888456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 1099000919121363032) (lf 7584211023) (lf 7584211023))) (node (node (lf 1946263563) (lf 3457393) (lf 801731997163995174) (lf 1946263563)) (node (lf 133602945179827) (lf 810733700471226396) (lf 133602945179827) (lf 133602945179827)) (node (lf 102157552558725185994768402) (lf 860288693024784392) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130775) (lf 765686707470549000) (lf 16712130775) (lf 16712130775))) (node (node (lf 98966516703364) (lf 12080930868) (lf 101162049568824) (lf 98966516703364)) (node (lf 31339772813337) (lf 918844280247222312) (lf 31339772813337) (lf 31339772813337)) (node (lf 16644776136) (lf 1004418175557320724) (lf 16644776136) (lf 16644776136)) (node (lf 141304224719085) (lf 1098959680723648524) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778273) (lf 102264245534736) (lf 778273) (lf 778273)) (node (lf 1581247) (lf 12080283700) (lf 1581247) (lf 1581247)) (node (lf 133056612319394) (lf 1004411580903374904) (lf 133056612319394) (lf 133056612319394)) (node (lf 3326217) (lf 1062968266563715084) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122437) (lf 3211601) (lf 97863514603556) (lf 1122437)) (node (lf 129205167022219) (lf 105558753935384) (lf 129205167022219) (lf 129205167022219)) (node (lf 1679437) (lf 9298276018015710412876) (lf 1679437) (lf 1679437)) (node (lf 7584194665) (lf 747672307484426248) (lf 7584194665) (lf 7584194665))) (node (node (lf 11745222795) (lf 3219847) (lf 972868785957175334) (lf 11745222795)) (node (lf 64325524299827) (lf 9298059818845317169180) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045651) (lf 74773770788872) (lf 64327672045651) (lf 64327672045651)) (node (lf 66527500640313) (lf 7453313342881852227592) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 48932092846089) (lf 12886237248) (lf 8707836081472738623544) (lf 48932092846089)) (node (lf 66524816023577) (lf 136347495596072) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407790235) (lf 122607894986788) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007711) (lf 91263491948556) (lf 1007711) (lf 1007711))) (node (node (lf 1826971) (lf 8855364976076177129488) (lf 1826971) (lf 1826971)) (node (lf 13758963845) (lf 9150503894947532996662) (lf 13758963845) (lf 13758963845)) (node (lf 16577781927) (lf 14966128700) (lf 16577781927) (lf 16577781927)) (node (lf 3490073) (lf 1062930883167944724) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3178841) (lf 120952453562404) (lf 13356032135)) (node (lf 1351139265865924620) (lf 113255335444504) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 5302214727) (lf 1135026961187029076) (lf 5302214727) (lf 5302214727)) (node (lf 16577880243) (lf 6789068426640514777096) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812111379) (lf 10939924496) (lf 93465468174378) (lf 1812111379)) (node (lf 93091568025198314593222676) (lf 927837185984806952) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748167) (lf 105015708942348) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 7969885227341442498568) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12550643867) (lf 1135039058432458864) (lf 1062964968028782652) (lf 12550643867)) (node (lf 102816351084699) (lf 11677630510) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718491165) (lf 129757338239012) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023615) (lf 97860561813516) (lf 2023615) (lf 2023615))) (node (node (lf 12953329809) (lf 927827290380009496) (lf 12953329809) (lf 12953329809)) (node (lf 118210990497927) (lf 9298077849736501100602) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742795) (lf 1062972120894373958) (lf 7315742795) (lf 7315742795)) (node (lf 3211559) (lf 8117396136133673811988) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79174032212100) (lf 3195235) (lf 1062964968028782628) (lf 79174032212100)) (node (lf 16174817455) (lf 1135043453861691416) (lf 16174817455) (lf 16174817455)) (node (lf 5302198289) (lf 122606687084582) (lf 5302198289) (lf 5302198289)) (node (lf 139104664576181) (lf 972852292208590856) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46732801122323) (lf 102265520603176) (lf 9002839868166017318962) (lf 46732801122323)) (node (lf 101717107957927) (lf 918834384642424872) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882133) (lf 129749620613132) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846119099) (lf 9002983960264349253640) (lf 16846119099) (lf 16846119099))) (node (node (lf 85835946946058649289785356) (lf 85771570872336) (lf 972888577166475338) (lf 85835946946058649289785356)) (node (lf 8389107771) (lf 7896071253637961613364) (lf 8389107771) (lf 8389107771)) (node (lf 778327) (lf 972882534281707562) (lf 778327) (lf 778327)) (node (lf 17248952513) (lf 134148203708428) (lf 17248952513) (lf 17248952513))) (node (node (lf 88859811120682653817520134) (lf 119852807553048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047159881) (lf 1135012667535818816) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 990907373118521426) (lf 7584194661) (lf 7584194661)) (node (lf 3424565) (lf 7969939277134040809492) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 891806189405683748) (lf 1204363)) (node (lf 57728185999369) (lf 900819985864507416) (lf 57728185999369) (lf 57728185999369)) (node (lf 129207314784459) (lf 9150512914241415659596) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194343) (lf 1062972122370768988) (lf 16175194343) (lf 16175194343))) (node (node (lf 5167521805) (lf 3195253) (lf 8117396146029278461990) (lf 5167521805)) (node (lf 6863008549520194945170) (lf 819740899725983772) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 133605361377491) (lf 122604673794056) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 7969759126551875895304) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 864791194952532022) (lf 7969885253729721565240) (lf 5838921751)) (node (lf 66524816023607) (lf 13422362664) (lf 66524816023607) (lf 66524816023607)) (node (lf 50033349713947) (lf 1004423673115541524) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345131228) (lf 101158828146700) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 188431) (lf 9298023783451228373008) (lf 188431) (lf 188431)) (node (lf 1581121) (lf 119858847760436) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1004421476508172344) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 1098999263142838284) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764803079) (lf 3342673) (lf 891813885987192868) (lf 4764803079)) (node (lf 1053944578863022218) (lf 918844280247222296) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458688525) (lf 1117005965339295822) (lf 51132458688525) (lf 51132458688525)) (node (lf 17248952557) (lf 74770817318920) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892968591) (lf 3441021) (lf 1098969576328986662) (lf 13892968591)) (node (lf 33538930286629) (lf 981870486714220572) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076821) (lf 1098953083654496264) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643491687329514818043960) (lf 828737105206640648) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84628054252196339615170568) (lf 13825761358) (lf 9003002001051137835064) (lf 84628054252196339615170568)) (node (lf 136902151184567) (lf 14630469672) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 122608834625572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 91266444738572) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564815) (lf 117657408552976) (lf 1564815) (lf 1564815)) (node (lf 1638532) (lf 117659958689846) (lf 1638532) (lf 1638532)) (node (lf 62129454227497) (lf 134155384815676) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473693) (lf 8117315071340380995604) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13745036271621) (lf 3342681) (lf 909835981346619428) (lf 13745036271621)) (node (lf 11142328850567594852366) (lf 688152) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 113813078204559) (lf 119861129461846) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 7748299118475156291592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 1335320) (lf 891806191687614506) (lf 10134659219)) (node (lf 134702591025301) (lf 837768490630152232) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 108858027065356) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 9002902895471056437256) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 864770297587499024) (lf 1062968266563715132) (lf 12550627467)) (node (lf 855786745484361882) (lf 7084369478396991160372) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103053766861) (lf 1004400584578973734) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105473) (lf 972878680487821324) (lf 2105473) (lf 2105473))) (node (node (lf 352291) (lf 1080949679992307736) (lf 352291) (lf 352291)) (node (lf 1035945575865450695) (lf 119859250413626) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040960235) (lf 1004418179181199434) (lf 16040960235) (lf 16040960235)) (node (lf 3457321) (lf 891794094777925652) (lf 3457321) (lf 3457321)))) (node (node (node (lf 109960827576452) (lf 3211625) (lf 1098997064119549988) (lf 109960827576452)) (node (lf 16107700398) (lf 864776894657396764) (lf 16107700398) (lf 16107700398)) (node (lf 7583932433) (lf 12818571324) (lf 7583932433) (lf 7583932433)) (node (lf 136355885498548) (lf 1098953083654012936) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 46732801155093) (lf 119857706909736) (lf 990889780730888242) (lf 46732801155093)) (node (lf 135802102669479) (lf 981886979388424232) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882073) (lf 81370236092436) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329366077) (lf 1062924286098735112) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663780156267462668) (lf 900799095143464976) (lf 8117540285406610391122) (lf 85837127663780156267462668)) (node (lf 68723839311925) (lf 900818887158333492) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827023) (lf 122607492366386) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 1062958370958917644) (lf 3195139) (lf 3195139))) (node (node (lf 127005338427527) (lf 810743593928343576) (lf 127005338427527) (lf 127005338427527)) (node (lf 14564270279) (lf 136352327729216) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 1062964968028889170) (lf 8389501005) (lf 8389501005)) (node (lf 3473719) (lf 8707836061681529323540) (lf 3473719) (lf 3473719)))))))
set_option maxRecDepth 524288 in
private def p39350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe641b3436187320d821afc39906bd08260f18208840b078c102420b83c6082a11fc1e5047d0a7e0f3829e8547079c151420383c6080a278c57d09e113be2be84ee89db15f4276430787360c1a185c39b06150a9e0f382a68543079c15042a583ce0a92120c1e5048113a62be84e889d715f427543af872e0eba2a0c57b0a8114f62bd853c8a7715ec29d453f8af614fa91cc1e5247147762be91dca403079c90051e78736479a953c03907811ece45687b282ef072404d91ad033605da103c5b9040d1f7645687dca54b0184736485390e6214a3fec8ad0ff94a8e0ab8186a54339940b78e4ca53f0994045823ca53b1eac451529b8c06165a94cc16102214a5e02b85b907cd4a560f386ed0dce0a9a949c0bb016e0092948d27f0c814a3e37585630e454a360b080af03851f0e40c87c2a5170544372848b0a494a263768360a50f08cc1b0528589ee2cea941c037077d4a0628284f714cd49fe30f861d0b2d22ae45688aaa4fb49f493f89ed063e27a293fc337064a2bca93ec33906460cd450e527b9d9e392c0b78e62a4f349e493d817302ea38ca93dce6102de392293cce591c7e05c47665277809649d601a8076a4e3098c11d52658cba49c25d6cbad24c949ce2be869f07aa13ba938c0ef095549be2a48c68a4db1dbc902926ba4a6165a291c14b0916148a7dfc5ef0b2d3cf67df8f3d02de42aa934ca71168601844e3436387320d8a933c44b07812eb65d68333063a2bea5d6cb1306422eb2729ce851ca605bc71b5265944a27ec18d8a3aa32f465c2458c62a4c703942565261806a043c92fc01b00ed497625a84051a99496e2be8510a4b30a9c012823102be0d9292bc04b041149562bd857d094d494e2db85b30eb90a3e0f0828ea4a303942554fe39fc605d478684b1080a3c3a7f1cfe3080a12c47f2524f8dda0d8a902c76f240949363b883aea49716ac01f85cf249301b4923c8850f2b21c43ca5245806a01ea921c30d024a01ea7c4cf8108ae3e22920c0a904c148fe0e9856524750d961cc8364a47b0e643768364a477055c0c652398bde024c11f41f983ba00f40fc51ab8c56189c2cb4ab19342026c5584fc38a0e303a5bdc4ff09fa30525b4cb69026e04c47844b699ebe04bc7874b5f9d2a3f0c09890c4943346ac50c8b7b16be0cdc5b44b7b863a0c945bd4a19a3562864503831f141548de3a587410db548d61cc864f0ca60d823d5c8710f551eb640587aca46748cc26184b91ddd48ce77584bb1df948c62c5858d0df146c62dc91b0a45f04040bd522d8ea21d343a581fd061e06e413941ff8ea21d340ff8272a4571dc439252298c320e54054825ea44f22ec45e8894a44b1d941d25223a4221db43ae52218afe15f41f3521f84e6023405f84308fe322d43f8521d8bf617f4619521b816a034a90cc0ef095d0bce1c982f2a42f014405f83e6840f078c02b826b040d485617b91b08fd3231c3f45213835a06fc06947bb917a1eea908c6e9241f1b9c2cb520d83c6081a8d8c1e32361482e37585630e4911a62bf80bf08d148261c981f10c3209840cf82f4a40f0e6437a92058c3a1d72901c57b07321bdc3ae52018cba03bc15141918c9a165c34a867e831f063c0d38190a3ff16740f651fd8b5e01141e651fb811e163c2c5824123f3056c01251f780d647d63e68791916e1e428f9c1670a321bec2b746dd8dda1d7236cc6dd0e861b628f8c76f0e3d47be10e806aa3db038c012488d914a22328f5c6310501478e8f190448dff1bfc33851e98c6e17328f1d1e3226d479e35181290615479629484aca3c7094c7af51e180260efa8efc4bb01b6041a8eec6a3025213b28edc10723b31f3c3d4c8910f51475e08e868b02821b048eac7b710e622c28e9c5e50b2d045e1c9811b0d1a0bd436087fb118e229a088c6eb0a7901fe08b8015022101f603f801100f9000e21d8002a3a3472408647898bde024c21847818b361e443ca87810f12227c442866f0b0a173a8e5c6f506c1472607080df038547062e787d5a3961f528d3c5ab2392471a234c62d08d111b62bf862d08d91ca612590248e4f1c9c3a08728800f079c16e91a68007001c00191c08fb715fc234478d8f1a1f6a8e7c7d9104721c4411482784c60a0240dc8b5104d1df63be881aa39b206c8e5c8b510f9472641185cf0f122212423c81d10511e163c28846a38f001c00091c58b560f2a8e1c451078121fe3c0887e903b1e0440e51c18bae104a8dfc82b114a21123ebc8b70fad20be3c4882ea37b1d9c35e51bb916a1f528dcc5ad0b9d1e8644c87a0a36f048c0938024a36b04940908024a3671bac0ac853ca363015c10441a38346066c37183550e16200c46388b8874f0e3c1d351af85b2038c15151ad813603328d5d1ab235a0cc418c8a1ca35b46ac5d68317147546ae1958313065228928d4c37b06de2f325e5c36f1795469e0718653054546960d481b1031946860aa81590865467e0d581b3031943de87b91a1233d3d5e7ab8f2105763dda8d0d1a120ba0ab488250f7a1ee0b0c15582bf2075468e3a4874102ae0d8a8d0c2b1058e40ba8cfd19f21ef43dc15b82cd205943de82682b321ed467e81e90f10576446a8cec4751835466e23e846f1369466623d84711811465e63484f718bd46568ca9197005200b47825197a32a39440188e32a32b00ac01780331c69) (q (ReplayFast.packedGroup 6 0x4b461bc92d0a6ff46d4012829506154df676081311fb54dee2a7854918b9487690e8c6f0bfe30ba7e1c4ff0a0a31425bdc5c3022d13ee5bd8a71148a13ec5334b7b96f63f0c631537982e605d478753778bf61c3a9bac12909e14dce0a9818681d303b407481c2a6e3063491d8155047d4dbe0e7837f0eca0ca41d2536d938e11cc625536b8eca1b842a592e8a6d30e640ab81c2a63302f43109318a6cf055c1b2536582b2107c29f5327847a1894993536398da271c23c8c4aa6c318b405f846aa6970aa49a590f6a6bf00e40894805900a203a3f1c5e504791cbe115836904ae1f8c3f387e91026097c39783a6a6bb271c625847718294d6e0ab924ea6b3194c33f53578296152491752d3a692058c9698364a6ab047c34881a510020bca9a9c03d03ed4d46370870a901320240bd534f959a155c618534d82420c1a3fcc7f911854d2e071829ea45304a427741a38456068a3f5c22b24521fac1aa53498842058429f534388324d0a9a3d33d02814d160ae81c2a6871d043a293418a7e4cfe0d987da82fb1f0c0be48098f8220223f5c8050fd54b460a486e325a205f299ec7b30f154cee3e18708a67306cc29f533790fe21d2991c76f26454cd60c7919f031a034c01a807326194cce8e48112a5ff0e6497f5331806a4894012532f9e0239fc10d8ec2a65b489403b532b815a08a430d43bb806e0eea994c7b310220ea2993c5ef0fb54c563b7860926294ae637592b8a64b3b44857820f20b54c8e31093218c12190298fd1b1080d4c7601a8112a637164433f52d3847a08e42f792d2a6330f4c23553178dd208fa98ac7250e9a19020bcc0fb02f1149e4058526a627122c2905311874e05f43e08814a61f195c352530d82a60554012530b82b20632984c65124a14c1e0e1830104e54c160ab923ca6071d0c3a58724a6031a6c3ae52ff8de20d8c97ec6570eb9186e30d825ea5f7075491d52f98b9e4bde43f87cca5eb05241b5817ca58b0e1496252f38ea609ca978c22924514bbe0a486e306a94bb62f2823aa5d71d94974c3a70e164b9e450880ea5cb08ac1aa52e390f2214426a52e182b24ae296fc6e50816149a96ed27102814b6e8da830ca5b31bdc2a052d783de0bd296ac5710a7d4b4e0b1853ea5a31c2c3e1c7c311854b3e0a886e506a94b367a6825321cd4b2e1e88596a593012c90652c7823a0502962c765074d4b0e0ac853ea58316e41f252bf8366034a95ec14b0a9e1b8429352bb9016230295cc4190a7d4ade20c84688337224c3f488030336097a0d1c6e30e16068c45c87e904bd4ad60b186f70a7d4ace1e78466a56303ec0bd52af879e11ac956c75309dd4aae0e592a98ed60e9a946c6230c814a2e3d18814a50f0e9c12c87e7102549f623482809137205c44d52718f6e20520cdc19b06a949b60a586e10916149292cc61b04c1492e3708524a487047409e52418116024c3ed5225808e01240e15205834a21ea8ffc62108d516264488588a3af188432051d3879e13ba8e2c80306a546b6077865d05490456008801b0229465e0f1926c975b079c92c48cd8736490a465d281232d23261fa924a918f13fc8eb45238aea148a08bc325022d23160f291d2917b07248d648bb8af64a3245bc575251522d61ce9286915b1ba490248a583c649c244cc395248121ce93e8bac90e30e3c91248678762471240cc1db23fd0ea61c783a884bf0e5412f44178766105a1e3c3b1078d0f361d883cc85eb0e4c17a41f783ba07da0fac1dd03e909861ca826088270ecc209425d872a09720f6c1db03d90a460f08290874b0e3c1d243a3871e0e8a1d0c38f074112661da849887930ec41e443cb87620f2a24ac3b5092912761da849c892f0ed424b45278aea149a290c5750a411f1640c87c4902f206440b47f990321fe23f0c8190fc1069643981a4909f21cc42747c190e61f02419c8731065202e43988668f4721cc3d147b790e61eda007c80b001d1f4e40587d28f3f202c3cf479790161e5a3fac80b0fe91e1e438878690df21c4437483d90e220f23cec8710f3921264388848912f226444b47ed91321fb23f3c8990fcd1f7e44c87de909b22b442647f7915a1fda428c8ad10a1228645e88ba90c322f44304805917a20123f2c8bd0fc921de46388769007231c40147fb918e1fea448c891114121b6448886c90bb224442e486b914a21aa41cc8a5107120ae452882a8f3722943cd4859916e216241bc8b7106d1f2645a87c88ef722d43bd4841916a210239fc8c90e7d21ee466873e90f3232c39f4877918a1cfa2c4c8790b1121d643b85888f9321d42c447c790f616220d2c7c703491f163e481a48f171f140d2400f8f16003a3c3c787001d1e0e3c1800e8eff1dfc007477b8ef6003a1a9c39106a50d561c883548a4b15d429244cf8aee133a269c57709a513462bb84d089ab15dc26a519d88f64672208c3b3082110561d98414881f0ecc207449b876a126a94fc1e5253d4a662bd9298a5130e6494441118af60442926c3972499495e0f192569f7f07947df524f8732493a90ac5b9242907fe05d81fea433197490c51fd876247f28e5c399239546ce2b191b284e70e74139423983ca08e211ec1e5047908ee0f2823a8a7315ec29c51af83ce46ba233c57f08cd11962bf846488d715fc235430987360c22186c39b06190c3e1cd830e86cf) (ReplayFast.packedGroup 6 0x297a4edcdb71a4606bc0db857b0afe33d40c3816f13aa276c20589d6a8fb1144a38547ba5ce1c1aa3cc57d0af64862a3ac0e3022551c63a7874728e21c8c70d947528ef15ec53554719c3615eca388a1528de51dc4ee8a6b0a9e29caa3bc57d0cf219dc92a85111bfa38342588a5ea8eb29cc2a38a5ea8e7194c34054719c3651bc1548cf500fe348c0b889dca8df06bc0db818c8c3702b430d546da8b637f2a35c79b0f2551a63b583a2a8cf15f4533546588f23102a31c8911105518627f8b9ca8bf15f42bd9456a8bb1b5492d545b8ca24952a2cc1870ad1515e07284a8a8a71b3c288544f85da0a3aa26c2d103d95126353925a999b338494b8ccca86b15ec2bf94098bc610b29eac04d07c14d5637b816306c94ba63b286e125d14b0602b92c0a57f1dcc36d46dd8ede1b7293dc6b7042a173a781c0e909553b1e0d392be9d4b4f544e34d63808a07d2646c085087e50225d9c2451d4921262c3849a818b00dc062944c8197164411f40c58196031421b8037004e191425d8849089a11445d982d11ac632341278ec69ac7093c7664c8d8976191406d81710a36477c24d88410f492ece06d8e731cf205c428d849b108a21ac2ad4849819603141db8037004e004c00888491cfa3bfc2d182d10976191406d94490f961f3c4208891093219bc6b184cb0d4e144c77a484984a600dc013859f286a032a3f9d38b08691e9e42487f2818b031406545bd8ee61b4c28fc7530c81032e01b80391ca2093c72c40c5806e00e4013801301b63c0ca278645097616f46488c8d28a639cc04294571cde0b3c93d87a50f4e21043cd84990936147c21e8b89014a0bac1748249018a032c18882891cd24d542f2823f05262ecaa2bc0370b7a05bc73754558d621422a29c4bb0c8a036c2f184330a32126c42587ad1cde49ee167816f23bd16f625d864501b600dc01382d10b4616f493d91df0f4a1eac42088a3093619c412286fb0c2217942f18ea10a363a6a93dc5bd006e00e493c4e538bca18422dec5a305a212ec01b8039004e004c12285bd1ca649ec8ef51f38bca183a729c645006e1eac45186710df618442f28ea28b7b076c8f98245049e0b442d181ed097619141da82111ca6477c3d287ab114619c433786fb0b7a18442ea87c89ca7394c74b945184c61f8a8f9c5a305a212ec32280db23e5513e01b944da88639faa25c5e30861510e1278ed29e0700dc013801300223c0ca218e7b1cfa166ca1a5443a886094c77f54438b460b4425d864501b6094ca218efb289247ce3e587d10f9e21043d588910936477c8f98670a8930b4440c824504223a94747944784c6511611e858b2419510e16884bb0c8a036c0b891df0f4a210424d85190a3609147738ea5285717bc2194f03806e50ac781544184a23ddaa1cc51728721dcc3ae543f8ace05642b8543d8ace15c4a1dc1590a8150e628b86970a1d50a604285d7285150d6a1a8e6ea86f16ac1fa803f0795471e2d583f5238d50d616786ff02de228c3d591dea8670bdc10454318dda1c82a17c5ad26a550b62d583f50b9d47a61fd91e8a857094c73f54298882104aa13c2f7054550968c7907b04a63e52a11ceff1cf6094c72553758d464dd29acc2dd26b150862d1864703da0a3c3f887caa623072c988541f826201b2a0ec5e30c21506e3678682a833205c45954178ed20ea2a0ac0e5021d504e2c8867aa8231dec3d246ff8976191437f540f8b221842a06c6b30cdd502e1ce83970509502628d841490cf1f2c3e887cd0efa1e5443f83fb0b5600fc43351c7807e471aa03c5ab0c6e0fb42e6540580d6491c2e651c788ae0f2a423c1330209000e22b8003108e471a9e4c82b110134b6696939f24264f22a01c5ab0b9950064238412a7ff00441df53fd8ca212aa9fdc6510b2d4fe62c58610a7ef19ec2c8860aa7eb162c30753f381c60a9a9f8d1d502794fbe38e867aa7db00fc03653eb8b2219f29f4c0110036044a9f3c39907360e74101801b054e163410253e5807e04bc036486790ce01ac23c85cca7c70e641ce93e18bde024c12053df805a0aec40c5337a66e173a97bd2f70b994f6e9ed8c2aa7bb177420953db986213fc52853d980220f029ebc3cd0b0a12623c2c78510414be62ce92f910314f5627f89bea7a720743bf53d18782004410153cfa336302423989a4a79b0e6c1ce820b8b72015c10553b780660b1409793b6a797100494153c9873a0e5c13e53c78d4e145a9e2c5ab078d4f0e26b83e5809a0f926b1c6b1098219ba696cd2d1ac54f06328867a9adf03bc32e82a69abb178c3054d2d9a5a09441218d6f1aba4efe1cc839d25d94a76082929d0cdd4ef632982a0a77719449dcc71d0d014ede08291d910314ed63538346a76711441dc53b187ea16ac01f83cca75f00cc08291d903d94eb626b9250a757192c06e8498a753039408953a7880a4a0a9d2c035080a0efa9d1c8910f9d4e863289262a73f0e6c1ce939d8096080a9c1c4ff27054e6e1bf8870a7330e443718876a72f304c604847913494e5625184f0a5fb196c97e53938dc61c2a9c8c1b10a814b2e3ed846b084a4b2a9c7c1d303194e3601682190b460b1c03691f503d94e2e0b186f70a794e2605780b100494a2e45e928b07514e1e0a486e306a54e16348811f05e94bbe1c6822b25dd4e0e08e868b09a54e06144866105d1))) (q (ReplayFast.packedGroup 6 0x16642eb849310fa47a2249c77b09261f223c9c1af036e061c687857b290615a464580fd0eb207043a381af0af611440698d270c82032431b89c28f071e0c3c98d1f1346344a603c457082126be2be857f0b5a16ac68192971a1d268e69580fd0e8e1d544d18d1b0da61ac470649a3935e345c28d81c1035e15ec62a8c071a1e520c64580d307f6268a603c57b0afe0fb422b8c0698ab07040d7857b0afe0ffc2028d0f1916034ca4049af810a0ecc2be857b2432341492a84a903c2163406a801b274e48846458d0f0052115c01f877f103a50da3c9c783038206bc2bf879328be348c6c589af1c520ffc20280d319ea1e0c3c98d231b1626bc7148c55096e386a714c57d0a1d386e0e081af07fe10146ed80d3198226c622b80c9136131563c187931b86348a4d7d45f0e8e1d542bd86d3135e386c28d84b118a9386e7028e0d897a316a6dbccab2906371a4d7c57b1c2e37d425b89ae9b171e4c3c18d2328be51246c549a38192268a6c5c57b1b6e385c70284b11b1536de07e86b11bea12dc6e14d23a8be36dca2f8ddf1be212dc0e081af274e348a6b5c57d0afe35ac94b8dca9bfb00d46c6c04b00f5362e28d8c529ae715f42bf8d73252e376a4d7c51b18a925d607182a48f271e0c712945f1bf2379c0e081af0afe00e41df87931c124e9c1ff80d3135d1e4e25987928f071e0c4ba4abf8af61524616479b8bca18323c1d45b0afa15fc55f8db70f0638246fc87930f36520c6e784cd08ae31023cdc1c10afa06bc2bd80d3196a03246c689c08f2707042be81af18a213346e7948301a6362c65a478380720efc1f492a7086e516c07e81c1035e15fc6fe87831876115c6e3948301a6362c6554783810a07042be81af0afe383422b8dc7252e520c6b480d3195600f410b8029019201ac3c187930a921e6c0524e0d835e06dc2bd857f188a15240c68abc9bfb15ec2bf851b1b8612c470680c91bfa32ba706c1c1035e15ec2bf878301a637f6a418dcb1bd7115c6224dc38a3651da6dbc1c10afa06bc6ef8de31bce12c462884cd1b86520c691c0d31b16329a55fd45b038206bc9d380d31a46377c6538abf019226ec2be8d8d891626fa691c1c1035e4e9c0698039077e0ffca2d857f1a4637e44d7ccb5135e373a691c1c1035e4e9c0698039077e0ffca2d857f157e146c67accab1b8e032422b89b4957f07040d793a701a615ec55f809b13812afe0d781b70af606345644975a8b607040d781b70af6347c68981891a2e146c67a8abf0962346c9d38c8b01a603244ba4cf59a3e05d468549738ca6038c16e82a49197001c6c640fd92e6383407e945b1bfa232c3a381af036e1d5467a8e1b291612c46918dd30db60b7c0c6807e99eb36dc67a8da508a209547144cb9899a115c65c4dd398b615f47e14da5835e06dc2bd92a728b132e62be857f188125ce07e945b1bfa07042be81af0afe4e9c28783ff1b4a32e46e98d23007225cc70d926719ea034c6f589af8192115c4d889ae92e7150c07e93a7197236dca2d8dfd038215f40d781b70af633d40c680d3019205d44b98975091625c2a45c0fd28b637f4465857d0972369470681311972520c6e99471899a31426d2c0fd119615f49d3851119721b3c0978da49c5b01142d783ca81fb03f421b8cf5087a111c6f594351c5103f607e88cb0e8e1d54a3894891c1a1b4c71684ff18b538b671680fd28e2522470687550e8e1b4ca458deb0e9e15f4a46844b089a386c714871f0dfa3192a46c57d1855522ea418dd3119615f42bf8457187e13fc61c54898afa10142875471997233d407e81c1035e034c6c5c0c9137526ce2be857b0952495400d858d24411e0e2bd89c081fb38b4465857d0af626cc69180fd0976130426180f51bfa383470d92190952143ca388d8b002a0ffc2028e2903c2499c67a8dd3197237ac1d8803f010a115c3c19487905650a24d9ce2d038215f40d7945f1bfa12dc2598e1b1c1a143c1ff840519ea034c6e98cb9019226c422b89db1bd526c62be857b0afe26c424589b2a8bb1d1c3aa831128b90106020877a918f0ce44635485809a4882a41c57d0afe013420083e0a903032422b89b2a8ff06bc0db857b01e605c40c4851b09722afaa3ec451254d51de2bd8c52a8e315f42bd84bb1bfa470c00a84a8a8db15ec2bf9467812617bc21a4a4f8ca60a924edc44b14d9275e06489709197519c46589db1bf92596064845712c9232e67a857b24aa16442bf857d0952007c21a8deb0766163400d92211ba6517c69186511c5a49946c582bd03c20354a3889d70df615ac0b388cb1c1a00bc04281030f4a1dec01f93a71971232e465946d28ce276ea3b848b14bd232e27987470eaa51fc3698d231196517c6fe49d793ae276ca3894670e9e1d1c2bd856728fa293c526848b1bfa49543288720a8fb38a45368deb088233d2536c57b0afe10bc52bc0130781275e4ed94710eb21d1c2bf8a571a4629cc2b28641089633d46f58a6d13ae05bc6db4a6d838206bc22b8dd314de11e423a8967148a299620080d294af276ca33857b28be37f452b8a6d0916299252bd45f1bfa232ca38856500fe19e452b48cb8afa15ec2888e0d1196297a52bc74f0e8e1c824edd47108a215ec53594351bd6276ca33857f28be295c2458dfc93b751f4a1a89db1bd5295e526840b14ad51fe7168e0d0982) (q (ReplayFast.packedGroup 6 0xf342e6945909ee1a2c3b382d105960b1407b86bd0ef622c442784c5091a1f242068daa81eb08742ce81db020a04c407f80f503da1f2c3e6877b10fe173c353925b1bc60214676484798ee328c66688470972351c655859d043a00b41fa803f136e01b40978dc31b3526de3c787970efa221ca1b940708ae38044e18dde908f31dc66681050af635446fc8cb50b3a08741fa803f136e1e3c3cb877d110e50dc1e685cd280e122c2388847185926de6e189b6999b333471284bb1bf1333626184b91c09328e2be857b0afe4864a2d84a924aa007c2c88435199a130c6ad8cc11b1e37c42ce821d005a0ae422b8ca303d933366a88e25196a379c6c3821d08ae4f7c651d437192b208c3e84c7798ee516c64a8e250982382264ac4c3097e385a63bcc77190312fc25c8df498ef37e425a8e08936f368465a802b27c926c632089af8192115c31b89b6908f07040d78cb51bf2387c2268cf11bce1e0e06989b089271e0c2be857f09251e0e3c193d48f270ffc71447838afa15fc63b8d6b0f06211c6b484b90f260ffc9ff83e08f27373c6d284510f25211e2be857b28b612a492a8d73002a006c2c684c32442373c8e18793999a094c6eb47838f0631dc6b589af192a00b410e859d190207b43e78891276e35846e18d730f265124337478381b603644238d690cba1e0a640cc771ad60b441628d731b86358263bc9af192a04c410e89f8935f520c6d49483199a093c69f48478afa15ec06a80db095e35a23d4cdd314c51e4e2be857b0c8a191c6b492190f051ab61f483be8b53036c25a88468b4f12ec33741058b4a16b42d581050b4e3254a4287930d5a16a43c146ad8b4a16b42d585a7192a52143569485135d169e2d3821d0f25169e2d685ab0f52359c2d38783020a1e4c15991e88f5316b42d585a70f0604142be857f252e1e4c2d4c2b31b51169e2d493a509e616ac2d687470eaa169c6b086db026e1adc53145a78b5213cc2d585ad0e8e1d542d381310f5235cc36986b113f51ea62d485a70b5a16ac09886530f5203cc0d781b7199a061c0b789ca8f5316b42d58105055216942be857f1aca359c17b82a3003650ca3c1c57d0afe357a2d4c5ab0b5a35ac2d585ad0b4a328c2d486ad9ac204142d58793057e36a22d4c5a70b4a328c08282a90b5616b42d48d730d9e19fc3298d81056a36a22d4c1050b560b3c6d445a78b5616b49ea41058b5616b42d287a91ad6328c6b385a7192a04149ea45a7880a00dc6c641058b5616b4a308d730b4a1ea46b58ca31ace1e0c63b85a90b4e16042c2857d0ae615ec015879328b21f2c3e887cf0fe221043d58891190204146b4944f0951041606d84bb0932041424d866f0ce2047435686e125c551de19e8510a8c316ac2d687a91ad6370c3c15459843a07b2a27c01b0411320617682f71b0203641474c778afa15fc640929718ed4e8e9d181ec8f53513c2d585ad0f5235cc35884f30eaa1d1c36993a514c5513e3aa84f30e8e1ea436993a51ba526be6b3804b28651ea62d585ad0f52516c6b447a9a74a2e5c9d287830b5616b42c085850b4a0b7c16d8793135e00cc06d9459020a1e943d487f10f9e07b410e8c952906359c6c0944f24ad51660988c95290636a41278ccca86b1d643a38640911b223430053a58b5616b49d294351ae54e962d585ad096613049d28d68a86b16ac2d6945b1ad212d49ea47838b5616b43c193d5892233329d2d45f188d357e6c092971abd1e0e3c185ab0b5a35ac6b081330eaa1d1c36d86b714e11e0e2d685ab1ac215f49d38c95043e1e0c097850f07fe0fa42d685ab192a00ac2c0879303da33843e880c90f2a01c26b4c57d0afe35a494b8dc68f071e0c6234ca38afa15fc1ff83de992b15f42bf8ca3252e32523c1c5ad0b5635840798793043615f492d850f0d4e34bc3c193d5005a0ffc9d28ca2a7ab0fa42c081ed0f9a21fc31b85d2a3d315f42bf8d65a52e35926b0c57d0afe365c94b8d60999b15f42bf8ccc9ff70b64a3a4e1ba3761e3a706c211043a32523c9c57d0afe1e4a6e1c6cf24b5362e2be857f27a935ee6bd82ad057e35fa6bdcd91056635f26b8c797104933560718cd49a5f311ca2f849128fa33a46788039254e11341df8ce50a3634c422b8d2f19c134c62bd857f188934be1ff8ced0962370a693d4611429348e43e85c89a3f0ffc1df4d03827a331693883a4988f3314248c4911386311a62ac01f0026043a623cc55188e340c2484d138c82343e31b8c589a0751b41268d3099eb153c6294c55988e355a3c1c57d0afe16b42d58782988f1244a368c4718a9322e154807e98ab094c1228d7a988f12444e1c44d286926ce22b8e2c9347520c69f4941806a497c08941f58b5a00f410b81f48f07375c94b8d70892312443c18dbb049e355a3c1c25504a634ea001c3ed00051246248947d0f0522262f2823e8f2716b42d584939a5e4a5c69f44918f06344c24884928cc706bc0db857b28b112461d980fd135e1d643a3857d0af615fc21e845707da1e4c2288d270c8216642eb8637285225046238c431052206c417887f11121f1c61e85c90c02190c24886630d4e1bec92a867b1ff51e4e2bf8c1a8927344c3c180fd038206bc68787932906322c2498d2708a2034c064843d1355124e2bf857d252e340ca418c8b007a085c01489b31a2e077404283b3135e) (ReplayFast.packedGroup 6 0x49c1f1550783ce19742cb5505852e0c2a18fc31f2919540e167907ea0670af481955018dca0544292472da36e13ba361c6510cfd1afe361872d0d7d53fe0ac84ac9957028c65554fd8abe14faa7dc6690cce2ce2a6bc4ef29ae13a2a7cc08b047953de2558540986f30dc3348b8ca9eb30142838c30a9e715040d884f0950b03fc54254f18e121f0e3e1817aa9df19ac5d154ed8cce199457454eb8aca1c92a74c0fb0285539e2b192c2a9cb4fc435e4b998526479a561c129061d047e08f84d295372e645618a9a973303e407d8b98958703fc56154e38e8a1d4c1a086d4a9c30cfc36a54df839a261aa6ec03f276235c66b8806aa9b701342335499a9320602a6cc48b09a5475608d832523aa5232a6bc12309595356149924ea9a70a4c92794d183620c3aa67c11b05e51dfe03587910efd533629f853902ba12aaa65c68b09a9532608d813c8b13162433854c78ffa0bd2a62c5ab25f1524601f94912805530e8e4812aa98311d45f754bf86ae070aa5ec68d064a1b02a5dc3cf0c5d4cf699e813c998b073c07c837d198a04faa5cc0eb038547568ea8140a96f058c0ad84aca96b05048ea86bc9ac704a4186419591561ae20c9c02d006239320c0c5af1ac505fe430880e82fb052c0be9350828705fc0c98180827f050c0ca813e8f0f06640bd4147828e1e1aa59c053041152c68d6830ea95f27bc07c8a80a94b529463654ad82c60d9aa55c057241952a6367834ca92f014ca4b54a78b5a07d43ea85cca94b29bc2828c58a9471e3c03554a1847a527e009801900f552760258049061d526e40887f705ad52663ec882323f9525e17e8208a92b1ff49c2549381c60a8aa48d24700d5523e3678516a91b1a34360548b85b2061aa42c15706c509be137862ea903039c1514e1b9c3601aaa3fc1d3030d518602683e2a8b3191c06c8290a89f2c541c68a7ea867006411e542f811e08f2293c7650a4d4a2e0e8928aa72f1a6c9cb540d8b36503237fc2cf0dfd508615d9420a6ef1d8c9bb52d38dee4b4a90fc39d243d35969408d64a80f1674a2c49c38066270a36ec3990db94ffe2b292a6a7cb1664a0352df82a24b7a936c54924d9148e2a48522a7bf0e049554abf8aa62afa9cac217285d4e1e34d9394a6cb0de49c352e18ac24d92962c1cb25894ae62af92b8916b158497046f58dea22d29eac0b523fd46ce2bd91b2a76f055c1b353a58a5210ca9cbc595236e00941eb84eea66b074c99a5345883a02e423352f5806a10041df52e3809a100c92252298d4648a292ec65305b619fa179c68d05e547a68f48c10a4ab387c9cb5181a2ee462428d9180a443056429e51e9938211dc62251db858a0b2473f4e258dde38928cdc05507c138960ac849f0ac214f270fce1f08ee12046244e1f936a11d44e24e098ac212b26fcc5b107c537d602881c29bcf466c4d584771835374e6e989c508f626aa6e9c48108fa30ba6e7cbef08ee2f9a6d5cc1718ba140c5394da99b523f241598fb09b530b2c15a90329b43044c0c44d9b83a602c40e14d87867a08126bfc0d9130535ce97e82a49ad715fc05a81c29ad3073c09e4d6783c616e49084959839607440e7895898c721ac4224a378aee318a4e8c9d11ace2dd407c8a369acf040407d8a0a93a3274454980ff1555359653884f918c50b5614582d49abf18942cb4d138ca619ea668c76d0da533362bd93448a4f152c370935126d623040c98526997b074c90d4cb983aa0eba655c1cb25e9328e21d845718390a3e323828e909f0b4415e8d32891b124c0d781b7109e328c676849101e603d46558189092212347044cab8eb21d1c2bf89db1b4a11446f18cb91c25328ea2d84930eb21d1c2bf8ca3195633a46fc849113b6369422880f51bbe380465cc64108ae18dc61e4cab9946124c65580f3092233c44ed8cb919c932ae24984cd0afa311c07a8c509947124c65184b1099a15f46284ca38a86516c0d781b719d212440b880f301ea06245604a6d8c6e115c2668c4293af194c33e49838066476c0f6484f8eb21d1c65580f5109e17cc689484f9956328c9d389d701ea03cc24981c1035e06dc0698cb508ae260c4ed8a6d0312113467c884f1c3d260e4c18ce4996b15fc61d4cab892234bc67c84911946275c2cc8493280e21f43be943708ae3324672946d048e3342651d3a71946329e2488c869947516c9d38cab1926321c1298cbd194e36945368ca2994f11442268c87194732d4a3f8ca6930703244c149d79946275c2488dc319b1275e07a89d7043a4e9c63b49d7835e06dc0798187038234ec66493a702de324c06989d69947086c10f93a7192531de64f824f190d270e16281ec936f164430649af935e34cc1658d7e935f0ae415a8d3a9093146c4248c8c909f05c44eb4847802a0efa331c4510cc512360b88ac081ef11c459840f581ea4e9c941803718ee470c07b84c5098212d4246945b0f0733f41298e30898b33b41298e12891b33a41298e0081ef49746a68d470982516c6ad40f581e6124c0e0857d035e15ec2bf884713b6465407b84a9002a470ca1a80d3091a03d46648d43135e355a246cc93081a321a07bc0f71926321c6d28451081b094c65e40f781e646544ed81c1035e03d46648d430f06351a07ac03f07ea150c1d8810503b6167410e80f527da23243c787970f221df444387cd286e)))) (q (q (ReplayFast.packedGroup 6 0x38d4b0ec2491cd1586e228951283d7424c0f582492c31580e71b82452c0538de71b82111c95586679682171e31585e8408217202507ae84981eb1d3e08741228f3eabc316ccaf0826b03ae09fa746ce8d069558568378217201d584e80b8217210d428617587ff05c540561758e8d85ee0ba2741d0151d0639ec73382151cd93a0e741821b041a3a32741ce831d7d4056850821f0426086480a50a1a142402c10b9048a143087410790a0ac2316cc906560f8e9a1c82b06c5b304d64832741c2111d05582e2d6960984224be2b03c4e50a813a7e1078e9eac0b0c3443956039d46084474056018c8a19c2742d6011d9e39bc1088e84ac03580482c821720195806107821d2159573e10795ceab0b170cac255ff821e0ba2afecebb208a083c84e55fb981e13e452255f988ea2cc2afbc6790a2d57d6554827ea32f1d6c3a687590ea6465aaf9c74d0e8a1c84af8c67724fd57161b595c4abdf24f423d8950abdb3b5c1fb83f907d63b6aaf5c67924d957a63a68745249a523c39055e78046079c9448164a333466460255e593f2141c5a14b7b948a2d4c5d88c15182607c43b38b7aabc719e466855e184d609fc102833b2499424e8498217043a401a849d027041e424aaefcd651291577671c82471c69576eaed8253049a18dc81355dbabb2091caeb8e38abb318dc79655d7ab9e57561238f32a1732ecc85c95d52bae4b369669028abaf1674876c24521d95756797859d1f412ece7268bb31cf942e615490b92baa40a474f9094abab0914966c24920b542e67978f411d3f00f48fb429987d20aa420390b90b623a7c0f285e904760a642cb5091848e4b3274fce9f2122574e794824d20454246ae790909d3f391c1268e9eab9f00f4ae75091a122091479d50b9a31e42e483e8ef5007a57462ce91f69f873f0c62d55cf8b4247daae6cfb1025e41128fbc02d23ee07b2a84cdf92a12006c2564f39807e00f479c55c785b61c82abac65d2ae956362d081ecab0f437c1e68ea31cf6091472550dfa0ca437c1228f7c879b00fc035878f0f221df43e683cd079216040f6845720dd2f26ae38aac95531d343a295870e412a8e5518aa906ea2f22aaad58d2aa957263a687452b921c82ae5c74d0e8a1c92ae4c6771abd571e1ba8bcc95470e041b48aa2ab8b052498855178212545aae1cf65087a44baae0d15f1ede56fe1299054ab7756ec61855bd900e1fb430d554397fe550c51c55bb94a2141461155b99ee6094c82c50d99eea4364122905aab0b1da4ac283a8ab6f1d6c3ac95b581d212a2553c38106d22a9aa84c7530b625424aac55b3839e29128ccd199182556c60e788deaa8b2f9ca60d4c117f91406aa28a4514be140453855af8ed60ea27e1cfc314bd56b627784faab57073c09d55a997860c7453747ff81c6043a14cc2992a41097617a87ff04b9569eaa28a38ab4b1594763938eab471c8cad0c2df031d567e01892f8ab3b06c404a44f78b2a129c4a9894d129223ac4a784f70a92122c8bf559b87020da455255998ed618eaacbc7450ea6565633c86d4a5531dac31d889b2551564e11590c0a5033f0c9408a5eaa434a24a90924eaa8355048c45591835206e406944cf8d16133aac7c5c10c7556360e781cb13b9562eac5836d070a2a92ac5cbe506d62b3a95dc54b25751f0e3e1870aab130a9c17455878cee46aaab8cc6d189611d460a54bb8b6252ea96fc75b0eb217a412095710116070a95dc76506da4b7c95d9392ab0b506435f5583808a07da958c555256156069398596aaff0f3c278557d8cee0ba23ffc7ed0ffd315e2ab854d0aa6315aabdc48b1fed55e62398c48aaef177c30547d99fa243c415c903c828f051c3ec557581de12b2aa3c2932a8e0d8a6e7cdcf13355516aa285070a0a3032ab9c2970cbd53ce3a6875329e51e2e522847514b105ae0b5878aa917055ca458362874b1dac1d25571811e557aab7c58f0b2618baab6c769074955ae5568bcd06f230029a7d34f18e155a66368a6f09fe3182ab3c5b107cd559632982a2aac702d423355618ed22ff276bd56107f60fb476b55619de60fbc8b7555f8bd20902aaed22909f5556e00f82a4aab316c41ef55578202298aa7ad4f514a12ebe08e811b175d555651c81c71559554e5fe8bef08e22fb2aa8c5e70861553e02883e2aa9b17a411e554b811e070aaa4c9dd02022852aa3c1b10615551662d85031829547e30e823b047a023ca8f55438a0a2fcaaa0c6b3231954fe00c83e2aa7b17a411d553b90a62052a9cc78d03e94fc69f886c0aa6f03e407f8a9eaa6b03ec574553385325212a98c753025246ac0f181e7061d54be9aa8568aa5b16342c8862eaa5703e41be8787838e1e1c1d2552981f6073c1c2855510e21e1e40888150f661f043c3552782361a34a72552586522e8aa91c30b06120494906542f86c250bc1b1552182be08f2a8fc74d06c6079c14c927ea9e31554a78522f82920dc4917551d8bbe1832a8dc15705260d8aa8cc1e303ce0c223c3c787027949b63a687450e4121862bb926d0dc21cfe430873eaa2f1d6c3ac818302164e240e155158aaa20269b2837902922022a89c5df0c1d357e3148d5eaa230a641b1550f8ec2199435e550b8252542c9ba550d8eb61d648e4810e9a070ca40e78d02aa171974187431f8b820c7a681c0f906fa340aa84c4ed09d2) (q (ReplayFast.packedGroup 6 0x91c7a850eda10e43b47d0519d84aa092c1288f1aa333466479082471e8d466612995d2a32f57acaea51818c6e56e28bbd0af20b608448b44fe3a50607aa27bc1eb09ee4a0a6f5c04d1bf111be237919889ef46740f5807300ea13dc13a81d706820cec0678deb2c363f8a8b7c37515993f8e31485df0eb61d343ac87450ea61c8cad186770c1e165c462802100463f8c09581c32bce1064a664fe3879e474ca6b81b1257137ae5d385df0e9a1d14317952d2ade183c2d8961b089a1c8cad1959b299a0b6c16f91972a4254f46f58fc39aca3f0a6f5d0e51fc63c0c9378deb0b862b2c1ba8be09bd746048b78deb22ed49be62d926f15993f8e59a8a87253205c47f150e59f2641e412290e48fbf1f7c3da563d879e48a227bd61b09ed58d682c95e99ee6091486b4f03a2ba42a4108905489ef57848ce87450e9a1d4c39186770cf20d2caf481b1035206e4094938f1e0614f413f84f72355467654f95f72c6911be8ce846f185d58ee23d8b40ac6b07ac3a687450e4658ce01b91c2aa1b00d4a86446fa33a11bc6245631828249c41d04ba7809658425a7c74d0ea613c40d8853c8a9b15346294a9f880a07aa546d62b151a0dd45d381f1169d2a3654f81f1151958ae78c8249200d57ae12782431e6608447a855b7a2d642c4108905ca32f1d6c3a687592b6e3c0c07493490b2a0092006c171020e003405250919e863cc41088fa281ef2d0407b8b26a00b579458f4299a1220a620f5c1eb200a564431e8623232e577474195eaa32f1d4ca8291970619585e19a8a70a00b07ac13d863d0e9a1d14b0b90050695439e8738ff0ac2f07ac31e827b2b2257b40f195f2abdb0cf4b1955eb920657ca86ed0dd2c2e087410790baabd358c41a555dd8b660812aedd62b2b5d575e5d5832114710f3616d83ccaba32c14590833713dd571e27c8b3a954f359459a43cd86962b0c288426f8b6609ba0f5c3cd03d6578474143cd879a1d343a2900503d65894b1495e105521d4c55390b901865744aeb83fb2bb52a9e0f596252c5257720f5c1eb0cf21d343a283cd0e4107ae0f59635079a2a9c13a95872bd1439e85c90e72b8e424aaf4c5170a024242553d5eb154e0f340f581d701a6486c0588df92bd257b458f5639849e3d4ab1bc59d07ea00fc8fb55eb879a57acb1ad5e12b220f34b19c74d0e8a1d4c1a587212c630b6c187562f86660c6c510561f81f61e1aaedd0c9049a3d8a0f5d61f03d6589406187532bc258a4aed83e9055258bc73682531c7958beb1795cf211a093479a55d7abae58be80d824d1e3d587e0f596252c3e58a6133827eac2758a482596131cf958a6b149613041a3a3ab14cec1041e428ab0fc1eb2bbb0f34af095dd2195584e10c8213202d432e865904aabbb1d4cb1295dbab2e5742865cf65048a432a873c25321cd3a267798e89042239daaebc2532bad575679782492051561e3a687452b0d574e12682552039571e1269618ab0f17a4a9e95c72a412a9e1e695e11fe107ae3a98aa72bc607aa85cd0b92bb9439e10795d4a1234244ae950b9849a094c7344299a1ce3e5c122907c83d72a9c3a295e11d8e0fa41e682a901861d34390867705b658a492782752a7a07ac1f482a921720a64aed94a4aa2f111c21d8f82a54311c46254aa7879a1d343a28aa7200b19e439044d1823a1342553d5e11d8e0f34ae583e90552030c3a687450e42545c33b82db05be58a4927827503ae54f4069921b0a2202bc26583ff16f62a9c0f5ce8503d6580a7f8cff1217a421c1078efe9fe33fc473e82111d1d3fc610e9612954f46545538b410c6e561a5bdc44b2aa12a9e8ca8a8721b22a9c95094dd1f4205bc8024aa79efe05bc7f843cdac3e2decb128753079a2a9caf195e12ba21404b16cebb07f644d2b0fcb7b2c4a1d4c1e68aa72bc61d3476395172bc209fc13383652ba22c7c5518eb32132085c88b4b7b8ea62a9caf18b7aab471d343a295a2aa2f074cac88ec701a6486ca3f818d016655bca8b4b7bac3e09d40eb833b16f5566e3a687530e5a4d24a6b4b7b954e0f343a9959101a6486c0588df909de13ec76b8b7b163d2f26acd8bc8ac3f1d343a287532b2257841a5830f05b6587ab15c89b2b3158165888381150d5746ac89604954f0f3455395970a2d53060338140954f2a9c1a083cd0a2d2a9e13f8267016618b4af0874d1d8e034c1b281d32c565744a608aa708ea0e0455e55d19d0a5742b15c27f0166034c0e9874d04ce3b1c1b295e1079a2c7c5518e84aba357e45a043cd879a177cb1086770cf258a4203827503ae16c490d862ea7bb02249ee5185896a12fc8c24ff9898212f42598ff8a5333e2c7c984b91e1d3cce12782431e65434e7b79055048a434a71cc2431c71437e94c944aa1bb3a2c73c82111df13c0e3ad87591e050f361f485df0552030c76395e12c4219dc33c871d0c1e4e3cb1481d7249a034c28882df07fe113494f84cb079a49e45438f39ac063a121e6d1951e72465486e83cc9ef73cb41078f3e879b0f3486f4f399ef63ce486ec1eb1d093ce6a6e90dd1e7205d45434f399e463ce4ae850dda09e433e86782451ed13dee7bd821d2c2d3deea6e8f7b20c6091486e5629abc256443a9827f2356079c481830f2c4f0d2c741562583ae493270dc03d1c35588e3a687450e4558863a687452c3f586c3915603ac06) (ReplayFast.packedGroup 6 0x380e16894069bdf007c2564dd98af215d4b414d5999ce330c66f93ad19d534a62ba8c5299f7096c1404b258aea2c9224ac5750aee191424a4c638aea15dc32284b719f6318c24a4cfb8aea1bf425b8558997f006c2554b258dfa156224bd671092e2c94381c4370771125eb398cbf1c561c0c6948def1c06125c70a83ff2cfe3764412803f0f2e356467d821d019259ba24bc577026212d428584971c47210442b4def99f62c9421b8447087a11147178def1c46178c52b93a4acef178c9d25673964a10dc6dec03707812c96b3885790aea36f465f8e2b2ce620d43be881b278a376467d8b252cee5a0c6f75677889a59da592cb25043a3562592c5790aee2c5c59183cf16495a162bc85750bae103ab39cdbd197e59c42bc9672aceb01ac3cb883e9b7b38acb388dbd106a1df4b3a8037278a3764200807aa78b15e42bb93c49b7b38acb388579090600dc3818d290aee18dc71783bf080a10046ac8e151bb216ac1e3882510421f4c42e8dbd0b86142425f91c31c4536f60198819059636f24e1c21b1385302e26b8c0aad0702142085671ad0259c465f568187d24a0ab3bce2f04a6356224bc5750aee036c24b47039c5659dc3818def2d0220d42bc85750aee1ab467d8485010a03242088cbf10524f2c40e93c51bb15a062bc8575103610440428cfa8d5b00e435647038e0651f47178d5904a633ea381c0390e060f02b3fc577080a0ffc65f93b11bb11c0eb3d8e23007215e42bb87030842107c20c893f187631048db967f1c2a12c4701849f2b0230241fb8e2aacff38bcb3b85790aee38ac31b967f07d210141ff8483197e376441a877d276159fe2bc8e2f1c5618dc624851718121dccb3883ed0c8232fc6f58dd8acfb0cdca724703acf638bc71185790aea3114715863718ce1884320876f18d61c0c6de567b807259e622683c0acef33ec22384451c5e51f47115673ace61212b3ac5790aee00ec02683c91bb159ce0648cfaace30fec715566f805201aa920c62124821f8ab36c47917214f3e9e78c04acd754f49f087da8fc31f8445956698ce6357ab33c39b0d321d72b32c1e90bf6412a463c1cd00c2231aa15c0932855597e02b965eacc71a5c36a566192f6018c4f3498b941a01844c5565f8b720f8a4aec06700ca2572b2ec69f09dd596e97e82a0a9df1334a4c4c27950201844e94c258cca53ba32ac6590caa1d7251fc69b0eba1964278498385a2260a4d0cc271712199c61247a7947e26840308b168933193c326875c851f191c06e828f0f4e1262b2cc6e10a8e1c12b2bc1d12cab0e0c1d352598212042c9494d9f98ca0db45ee40ad815a49626cecd9f1b3a070ab29c1f11131594634a86930b2d593e3ba8341197159363b9929b0d2619cc36a564b8d2e59261e791d3037211aab23c11d0d161da41d488110f6621444558d69270612ec35e54cb823a13fca655271a4e256bab22c6eb0dce1d2c28694d707aa4842b21c77106825652922c3cf26c129963b78621264202d49ea8cbd009a299431087db0ede190430191a1248a51fab20c1d301a558fe3398cd094cb074c9ea80b514c912963b7864080e31a5c277406f894a1502000c071000201ba662c329198958a68d284eeac4316d43ae54fba9f62e8c59b866b16912bbe2e08aeeac37078c13952f3a47209ca8ecd2f3061d2fae0e883a6820700cc0f691d902052f2ea09860c96eb19442534b6d96ea0dec1b48b6c96eb2f2c5ba4b8597d62dcc1c18b8497d70dec1c48beaac1f162c30655f580f2011c026846aabdb421caf3d02704964162af1c04d00f1561619a958482fb07241c6809b02f957862f0860cabb31d343a08640a96304a491491dd270e52c2417c34d23cd1f1e24680fc891f0ed42098831105e003c24787c6abab0db453e55d3a87e51fc2b84afd94fe2c541bc8afcaad7562cab5559798ce31bc2a78acaaac32cfc5a2854f150d1bfe60b8be7070a2ad22cfc59f0dfd09be2f4826eaa671d9cab055058d3a5412a67c325299d542e351950aa80f00b4a0354e78de254caa55c6eb29cd358e3518d62a70f16e4a55530782464e1a970c6f325c13f8e1ce930683d707ac7f155318c5a188413f526fa26a4114108909c953f1c7417543cd879a086c10a9010879b41ec10690b683d707ac1e695972c4a1d4c54f88732a3257cc937551f86660cd4531526f8ea621cca8c95f4953f0f34acb8a9f03d6589493786232a3e432a937d6292a6249bca525587888e10ec7ae550d8b62165a865d199219549be865863724dd07ae31e81eb079a565cb1287532c4219dc38e8a9f2bc2033c068827f2c52561ca9884012356079caef82e109de4694a8655a382b24e3aac3c75310e65464184956f852e46aaa98d0451ebe09148625013842a086c80950a5a14a08448265197a13e44ec108904695530844a4c44f7802a006c03d43cd83d613dc3118ba704f654c4ac383cd2ade19e45549196879b13dc31181eb174e09ec3a9956f0cf20f32acdd19921b155be93695318c7a13de27b8fe2955319e433b834b025254c45d395ec89ef2a7c0f5807509ee572c3a995e10802578cab786770782157ca6b8aa904ea561c8cbd19921b2465c553829895531d4caf1827f2c522aa4aef8298aadf1d1427b960ea53311c449f519d844a1f744085199a33a4662937d26f049a094c813526fabb2))) (q (ReplayFast.packedGroup 6 0x17262e485088b3f14242cf85c987da0fec9d38ca08b3f142424b840f0c6e5a142e48dc10896167c1298d3c8b93103c31b8509092e15e49e2881f1072120c21b84470b3f4a9c9d38c948a13125c20786370b3615e4284859f2d0a20dc3c088590b564f1440f8823110a20e42e484830d6220b242ccdc10896499c1dc884b806e101a41bc59f0c6e15e42218483106a20ec3be886d0ab22c9425e8dc88f03166c7038d231b99167e1f683f71b91142624b840f0c6e15e42bb87810b3e20dc2218c631be60fdc35884bd09065a64284459f8f02167c1fd83f71051167e2078637092e5a144258df31bc2112c9538d1909761254420889d0b3e36ba425c40f0c6e5a1424b884b098212cc68a8ddd08964a9a425c4970d62103c31b859b0af2515442b885b10ba216442088391106227c24a84830b9210dc2c292a70cde34541688d44906f381c6fb83f70966388a3c0c497081e18dc2cd85790f020fdc41b848310762174a2a84bd2796212c659888b907e353a425c40f0c6e1e041fb88372d0a222c2ba8577089614a46029697185120de2078447088610dc31b878107ee5a1424b859b19de338c29483b92aea331c66982bb27591e062078781105b111c67547818f0220a69e58cac8f03125c207859b07f620fc6a5455987da4f12242c4191881103e3c084370ab21214228844d081e33ac6f08dd91052207441b884b195a4a0c9e583e92ce5103e24b840f105a20d43be881b193a376467784c3181532769d385771bca329426193b11a223704435c0391a3d20b620793a7092e20b4261886b10522074605884b191200e41df83e907fe4f146504c0ba74e15dc6428cc3276200e468f8cde90d74e9c2bc85751816338c6428cc308225a441fd80390102333c1df83ff19be4f143f19451104a096ca9c8cca905b33bc4258cb2881f125c9d3882d092a210c4228837105621ac2078c0b90963764652440f8af232141fd840e905b4e9c2bc8577105a339c64283fb1816337c9e28821103e21b441c882b081f120c318840e905b4e9c2bb882d1bb2377465283fb109620d43be93b118163702416d3a7105a20a44368837109632a465993a70aea156c0b381711912217e01c9414909715e442f448599ee212c2ac8e110f0210dc24b85790aee4e9c65d83fb0192121441a877d10824ec424a8dd51bfe302e1ff8c0a90bf0fecb49484b99ee156470893a719760fec3c08437092e15e40648485106a1df440d93c51bb237546f683ff08960efc70e8039098634922acc781086e125c2bc83f70ab2217c25e8e1d089633dc6f68dd91052207441b93c5090a212c6ea485f8f0215641fb8437092e15e4a2a885710b61df441c93c5090a375467b884b81924f2c65d4559886e114422683f7092e15e42ac84bd19de37946ec8829103a20dc9e284851b9a03249e58cb28ab30fdc24b857928aa215c42d877d103620e443593c5090a120c318840f1bb203246e093cb1949103e2bc857519de338c2ac840f0df617543064781892e166cb46885f109632741e092a7004e00dc6638ceb19863214168821d0d621304098878100da002c9d74c9d9b7a4a9c64e56999072216a711ce071bee51547118494993b5a3442f884b193a125c1e083b92d325a6c2bb969d2d3f0f3c628569d8af230eab4dc43d00265a6c064969d289637842608d10ad3b5a6c2bb83cf137e486c53381d3158e03ec67f821d16751f0e07d87c2ad3732b42608c88ad3315dc61596978af20f3c60d51ef9a3a13047034e03897a130c68c4dc58bc6165a64ec84b080e0ee2425c49710960f041dc92a7274e009c1ff8c9523de12ec2618c9c992b330c6428cdf198e32547014c9d87720ffc1e08013274e4a9c24b85791b8a32746488d3d01924f14b4ac4852cef20e440f4c9da54e4e9c1e0802707720ffc8f784970af20b4464e93c52d2a380c06487d1107a121264ec8250fa6093ca038c9ca3df15dc6448cff1a1a087406494dc9b8b3714b4c843d278a20943e9969b1a3a3454b3b8d109097125cb4b83c10026009c01c803718460ee41ff884b092a37149e288250f2e1f4cb4c969b19863224064803f23dd5a6e7018c85049e3272b4cccc71a8a353c21e96771a8137166e68cdf1b8a10f4b3b8dc09097212c42187d3103a4f14b4a8d0d1c0634f2b4bc3c1092e00e401b9697184611146638c851c061f2c1dc877d07fe4f1466f569799861114611569587720ffc6505693819212126aac44519ed217eb4684970aee4a9c692958d1c221ac4260850910ae217c3be87d3278a37541e083b90802009c6aa8cbb043a0b4440c558d87724e9c6aa958d19ee032465d53c38c7a1d726accce71ab2337c642858d19d6100c9e156918af215d404485dd082d5a3e2bc85750aee317c1e78c44ad1b0fa41dc568b89ae143a445cd4104a6338a41fc21d0c6e15e4241883f106e20f43e9888b110a501c2e985cd0cce160c30056858af210ecb4284832d1320dc41456878c425a0e3b98640acff1dcc34b86d2ace74f146e455f58c4257d2b38c01b021d578e202807cab1b15dc20283ff19763754016821d29b951562bb9454a75b4eb4642802d043a56343e587cd0efa21fc9e285d319be1ac41ff8ceaa75b10042028cdf19d6348e2d593c50d621df46914e2f806e1004af14e2b8aea15846084e15802601da64acc952789) (q (ReplayFast.packedGroup 6 0x1804276874b0d36117c3ed84250832165c00b83bc88bf06cc22f8540901313ac27481b90ea611aa04ec0fb013a330a300c5750c0230440a0840f14d6314c2818e0a8c0315d462985750af23114b478141092e2024616860118ce11fc4e09563016a11ac2f38a5708651806b4785790aea31142bb8c5f0c4247fc232964b037202342198c6923a617ac2f186650e861802404c5750af23114b47857718be253c9a28809076e46da404d65d23a61d4c34d8465090b106c2cb41418af215d42bb8141090a317c62284691012135c23295630c420a02404c1410af215d42428c450aee317c44f840f092e19a4b4783c99bf612ec1e4466988ca119c3a984dd837213c2242c1411072121426e83ff08ca119c3a681b30a81137641c8141101211940a0883910122c94ab1862109ba157c334849f1abe254446b847f127919a62bb866918c120261ff84848cd315dcab18b25137e157c23f8c2a89bb121441c889f0282125c2bb84dd18ca19943358a37173a0ffc31084692ac6538c14244dd893e14346af89530cca2552242c839028215dc40484dd10b612146328955111d121641c81411012137442d8621090a2c942af86690aba223a242c1411072202426e885b0c42227c20784970aee135c6078c6108f630ac2af848490b715dc3ed8465036602d426b89bf18ca303c23e92b91855137640488390282302c26e87db10da06cc4aa86eb0a81137641c8141101220fc26e8c29182d13760a0874d0a8250ec41c88091816216c26e883f1106318c23d848117aa157c45189c897ab18843a68543113e1cdc0ce81970aba15c455d8bd51ba6357c0f5865f17160a249178371238a1ee2631c14110721884404883f18de30a62af83b8981720fc2bb8c65181e1bac2af8541185606cc23d87db0c423182404c50f028220e4404886d132f005c1df4809828220e4614885b09ba220c44f81970e9a50ec404893b156a2f446af865f148a0a2407d95149013227c41c81411816150c614888310b613743a6943b1012150424088a3132d2026310874d032e25445f08acb1abe202453749978e9a065c46b8977132e357c4b388098cbe03ec4044c29828220e428784d7093e1194ab186211abe24ec46b848112a1302e41f968b164b1194233874d267120fe29c853b0e9a4cfa41cc89f081e125c2bc8577188220e462686651896143441f85790aee310424b889f107231343328c4b14b2143420783b9077e00e42b08abd01f63482441c16325b120e62bc8497081e050444f88390abe220c60d48398af252ac55e86eb0a7e069c2bb8579188213cc52c80fb107e1434625883906220cdc9268bee913f15d4629857918760504445889f129221b244fc6210e9a0504445889f1292303462c8d5f0902127c4dd85411147069c941921a913f15e42ba8c3b1292314c1e7886d29e6223e24f8d5e911715dc62848838282103c679843d1bd12026144880890db11943ed84d707b606cc42ec8590a81216ea79846490b31bbc3798596906f18843ed45598bf238720a0c40f19e605042078e190ab2125c2228c230782130c01c8d208ab315e42bb85590832310441b85590832050420784970af220fc2868c4a906f156420c8141106e125a41fc579090a30ea41bc5791876199441b8c4c90770ce459848398e76065c0d0873127e115660a085750ab231a424b8c530cca31ac41bc44d0e4d20b639d81970e620cdc36094192b5d208e05a846a8ab30504284840f092e15d42868c53090b386426183c99a4205e601c83be828315d42bb814102f2317c2bc8577090905e62078497077205e429484051bf60ffc6e883e90af215dc65b8559007e12543c283c88cd315e42bb8c2b1882303c23d847d18c24f544df41798a12050624b81790282112c2168433002602341de85750a1a0f3c8ff8c53185a159c634846b18ce19a423f89c103d62e7a37ec75308ba13c2300c72118d5172663c8c7b17b60d4463f4141889614a420784970ab205022cfc0170046043a2aed5ef127515669538dfb097634820f9d59109e1050629485c90af230ec279840f092e065c0d0873118b6145c1f483cf14be4dd49b08bbb16ae045ca5e832503e207cc45888a70f6e1fec09e814105e60af46a98cf30b4603248fb41798bd6178c2f385590a52107c212969d0aba167c223854302f2172628683b882f313cc20784970af215cc0ce819703421cc46258665189a46cc55e8a5901f605e43de87b3115604f4a5e833717722fbc1cd86a30ee21d722cfc579183515662f185590abb103c71345598b3e15742ac459f8af215d420d8c448abb15d42fe8c2c8ab3179c2f185790aea319c62286410ede106c2b345098aea15dc62f448384c64e1a207c4830ab21424207849707fe4f2c1dc8437089615742cf83fb04a632422cfc6372d0a094c6a0455d8b36321466383fb107d120e20787810906156420784970b364f2c65983fb1115120e2ac850907fe103c31b84970b3615e42ae83fb107e120c41d886d164a130c1df803919fd15762ac850907fe125c2ae84c327960efc01c8c888abb125c2cd840f0c6e1bf46318559078614242798b2510da21bc44788a30c02161c33893a719220b441298d588ab3103c31b85c90b3e125c2bc85750f02120c41a883b0efa21b42ac8dcd0dfa157466f81751b4d1e06221844719dd) (ReplayFast.packedGroup 6 0x1c0e1c588388c0315dc4a6857518be15cc37596692cce1d745df86c7062e341a2c7c0fb02ce15dc4a6857518be1cdc2b9819d032e1cc42c78c650dd659a433c8b9d00fe0ca463a8d070d8e1d722c7c66107bb0e3441c41bb870a20e204ec1bb037206fc05a809d07ba05042ba8573129e2704634869708ba304423e8481185a319c31084990eba19042f0859707b61134232445d8d2e14348e943dd813a15d41ee850514d50f762ba81bb013a0f7460883cf016a27040a086610e7615d40cb81a10e6229ac2c78bc1064a11722c7c66126ea55d48f3831108bb52d40308b3e87bb02740dd81bf0ae605042ba80b5138212046338621093211f461686a7264219ea04ec1bb07ba1174231809d09b2125c2328529084a1a7c34b81bf0ae6050424c858f0a5e18045ea46298752506435d460192a6141446f452f9c0e1114675409d87ba06ec22e8463092e1194212869f0d2e06fc2b98141093202d433d8597236624f446b88df11d6167c04e449d980a269423f8c12892f1d2c271845e88c702d40df81b90ae61d7424b83db079e118c42c449789e214c42324463927a24ec23e88d688bb0f740dd81b3257206fc2b98141093219ec1ee841908ca0f6c1e781bb037e15cc0a084990d2e1d743798b5287bb06ec0dc81410ea618a4312846309de13c432883dd0a1a2d4a1eec753037606e423184f1028219440d983dd257219ea1eec753037606e423184f10282194405a86250c52125c3108d5f12a211fc46b41bb8282198439d8737032e1cc40dd84f3108a180429783dd0a1a0f3c23391ff08d61064212893d14a230c49fd9375169e2ed42a183252a4e1af407d88a9157622848d98c33243a1c121eec601111e06ec28b86010e9a06ec297870309ae11742a0815d02c2220c41f943b0c4218941ee88450282198439b819d032e1cc442d855f18522c9401293a716a600e42158675093a0fec5378a9b19112c964aa88df11d62c944954c29982e291455a8b2517a1216e49e96690ae11c0e42d84668a5f06ec297850d0e0514be29786010376145c21b83cf08ce11ac6148017078130a60a08c290dfa19446af4c29884e0f3c9b086eb028206c426d853d0e3a57240a0871d07d210dc33f8653249e557c8cc958d1c4d14be21b860103760504381850d079e119c23592a70cf619445a786fd0a5e15c4605c1a9030d2fae2ca867a96b7261c23f8b409073155441c4b258aaa0de441cd33b2561180641c86010fb62c942334b53877e005c2cb4b258c4a15d44a7950c8c0320e42ba8601079e253c44fcd5f08d5180641c8601108b18a41ed846a9087060c087483983760504330873b0aea15cc39886530ca220e44218c110a2e19d43678b9f23ce29ac5e0831718fa368c24c83ed08ba3652421c4f30a1a0f3c5358c6926c247fc9ba8b5b18ce2f0419286bd114e1fa43fd9209167d20e60dd85750fb6119c31083cf182215d424e8c668857050432886530c861c0c215449d82821944329864308f610ac31b83fb093a19449d383bf077211446548039196612e4644449da74e32ea215c5750aee37a46c48dfb01ba1274422882b1bb233ca0ddc1410aea15dc21581bb0c4220e432186530ca220241e7845d1822319c535847b0a0637846f98d8501ba1274422882b1bb233aa41cc7530c4a535c1e783bf002e54320ddc1410ae61f6c23581bb079e0f6c300c3bf0772005c242442b88561f6c2358419079e0ee20ddc4990ca219340dd84ec8b1f194424bc93d0b2d10ae0a084970ca21894314842b0b2d125e3a9889f101110ae00b842b092b10dc1e0442b8e9a10ac0d8893d0832581c233442b802e1d4c8e983be881f1d143a19648879316342c783db17a9050621583c90c0205042bb8839081e5a7c2bb8c51093e25245ea440f828210ac1e4840f1072125c24a85772d3e101a24ac3e90af215dc20093611ba237ec24a8843103a0f1c8fe85a5259235b241ccb53092e0504300842b17d60f2420788391c1613046904839981615dc01c80e5078220e459283cf07a625340128859269120e601c883896a7125c2078b530282103c7054c0b88320f0401c8e0323de14a460584c1097637ca605cd19096634525f5c42b079218040a083d10c52119420c884b90960f02215c579081e050430083c9085630ec1f484971c1637a425e84c11c323484953947d0abe389c62685fb2d092d4e2598dfa885715e42158c3a91470574012442b914615e449f857718820f243008141081e125c705840709660f5c1ea8dfb0942127c29485970856009401c8e0323dd228e24b840f028218042bc80371c1630ec1e084bd098212cc70c8d211bf620e62b0941487d74a0c41c83eb07f2328241ccdc907de32b21e4c5790792228c60443c98c02050420784970e7a15cc0cb8731079220e424f88a3127630346af8bd509c60f6c42c8597084a11a43ed8b53036606fc05a853f0eba26946058c1308fe301471592b9182e199460a877517ce1bfc9548beb0be620342f887e925e1302e2b988ad0ee6305c3328c1497ab357c232846b084a06e452bd65d0b2d228e0a0840f250632dc1fc8e0a907305042078e0b0aee303c1fc840f250632da1e4c5771072103c24b83c918a120e63008141101220e43a9889f8e9a11749c884ec9073180441c81b9111f1f6c42dc419077120e60a0880907b6))))) (q (q (q (ReplayFast.packedGroup 6 0x32140988cea8abb38440988cba88c315e42bb8c4107aa212a22fc141013a15e42ba8c450aee3104212873b032e0684398845f077e00e40c7445f927e20fc97085970d3e0f54b14883f14b21984279850d0cf6312c37594ab089a063c91580f32cfa2fba212d2a7031d0f260a086610e6e065c398836d037f180438341bb90b2371429f409d88be02740dd840f08c206fc3a283c90b1e17242ae8597084a1f6c05a849d9ba612722e4c09d037e14bc0a0458f88be02740dd840f08c206fc3a2874102824d0c20c88b50e321f6c33d86810a5e06cc05a87750b92163c6378c17090227222e4cc0d18b212044dd458f88be02740dd840f0bf21d040a086610e6e06740cb87310b1e03cc16e94f106c655aa2c7c45f013a06ec20785f90b92163a2fccab5159612044bb45c988be02740dd840f0282198439b819d032e1cc441c80fb0dfe34641fb8d208b1f2914537848112cd06ee23081bf013a1d040a086610e6e06740cb87310aee163c9a188b50e322b1c33d8c6518a21dd45fc81bb14cd163e2bb894d08c206fc04e8745028230ac2978c6108fe11ec4df8c0f016a4b2a297c7730ede19ea22fc461013a1d143a081410d9614bc20c846508be135c288452f8282027436584f3037e14bc618867b0ee21dbc5f68c2f14a220b42e18b268a5f050404e86cb037e14bc38c867a8857145c28883cf085514be04e81bf02821e0433d8717164914268f3957523b911862ba84610a1214bc5fd8335167d14be04e84610d4e06fc0a087710cf5142623086a7037e02740a086610e7615d40cb87310aee317c2848c11081e13cc35e88b30cf6205c1d4877117f51426230809d0aea14bc2848c6b0ee21dbc5fd84dd18cd142629784610b1e22cc40b88a70ff602743a08575032e06842e48bfb0a1255b22e4c09d0aea1ddc2fd8c668a5f11842c788af112e02740a086610e7a1cdc2ba819703421cc4297958f18cd14be3b7877718d614bc5fd458f8282198439d87310d7a0fdc35d452f8e82229c45488b30ff6228440b87070a134e6c1c2836d173e2b245ef91a32a360a241798bc089bb0504330873b032e1cc431b862888c3027428481bf0e8a05042ba894f18d21b2c3b9964b18ce304423d8481185a270405a8845090a1f6a0dfc4610282194404e87450e8615d42bb8c5f08560f3c60881bf09da29ac26e857518a6140c41444dd8aea016c0319591138106fe2308575013a1d0c3a281410ca215dc62f81bf085511860a08651013a1d143a087430aee117c20c84610a7a48840d884dd0b1e13b42978c51158e154c6fb84b5254e34722c7c09d0e821d140a0865108be1064230853d0366118c23544dd813a1d043a281410ca2117c20c84610a7a06c40d9846b0e8615dc61581bf09d9118e1ff83b888c302740a087190e821d14328845f08321cdc0cb87310aee11842b884dd08c61b2c28844dd98ca314433087730eee1a0c5fc94e71b3e216a22fc46508be1f6a231c57718c2319462886510b2230ac30585f91c2237fc95384b51a49118604e81410ca21d143a0874308560f3c22f888e837f1b2c0df442b89ba11aa0dfc3cf0a2d02760a0809d0b1e06fc327865108c219a41e78d2908be1f6c3108c0d18b210ac2e28b3488c302742ba8c530832109c0a081bf0ca216542c7809d1846118c31084610dfa31640d491b708fe11ec4dd8c0d00ea034a24bc0f9172d118e32686530ae6126490193e30b9106fe2c7809d101206fc4a48d5f10da109420c85970d3e118c42241bf8b1e202404e85731292357c1e48bd510b2165c21287db037e125c3ae4809813a34a22c7c09d1115156619f8cb8835b0f3c404409d8b1e1a9c04e81410aea15dc62f81ad16761564563867b107f193c32892208ab315dc63285730aaa320c2ac8621093219ea2acc57718ca15d462f8c61107e30ac9fb8558907f10649e0883e967702740d6858f0d4e050459d93ef169e11442b84b4f8c9e16442ba857718be22d430848c382c6220c93288c29677163c3538141035a02742bb8c650aea317c3308737033a065c398867b0ca22cec61584190ac2220c5638bdd06f220e45334b3b835a15dc04e84370ae20f0401b8cbd137e11fc8eb8c60835b15d42bb809d18be05042c786a7035a157c615871d16764a9c51b4b3b8aea15dc04e8c5f0282163c35381ad0ac62cec5634a379a4a111c66141ad8aea15dc62f86eb129a15cc51b8419084a30ac0d68ac70aa636cc5a781112716069c5ee837106d62e745fc83af14ce359428882df01f634625a7c5772612347459dc0fb14cd06b637581592366194498485971abe062c0d581ad2c4211aa592cd551c3928dea668651107d254e0b188c38dee0d8a2c7c09d0aee163c533485b92a618064618817074d163e04e8a370aea15dc62f81410b1e2b1c42d8b9d01fe2c9463291b3261231d43004b258aee02740a08a3710b62e741c486fb0aee02740a08a3710b6163c563857518be1a043278b25116a1884abb8c2b18c217e46dc4b258ae631fc24c485b8aee163c563857518be198439b81970e6219e4b278c6517f2216c4a988c3102e21c41998b3a92a71c2438385430aa217cc615841908a5216e2bb838318c9163e2bb86610e6e06740cb87310b1e2e7433c83dd18c9163e2bb858f17f20e5c07d81670cc21cdc0ce81970e620aa403f860118ca) (q (ReplayFast.packedGroup 6 0x4afa08fc691023d383e3b695949c1706a41d74bb3a1722eca703c1d32475380e34c830c9bff122c2698199249537ee3a587228e7f1a2c39f88b69bef073cad74df38ed20cdcb0f4ded9e6658aa08fc48b023d37ae2fd92ea9bd317cc9754de5865a0ce45d14de18eee32e26eec6990dad376682690cd048a3d9a6eac7650745374e0e5814b02f51c2637087650e11201640293649ba306dc3ae4dcd85be044a6e4c6990611021e0ab835e8083021c0204dc1859a0b2c8004c0585260c24183874b180936d62d79582990b1d2c39041a386ee068a641cc85190536ce17f820897af2f5cb0c4daf8bf64e4a6d6c1a7075d369e0ea924c9b4738fc71c8e34918f1d9c2e188c69b3f0a4c17147298e52459486a824720ad1ca66cf87292105367e121825121d13656310846488db02fc2364d89852617220a9c1530212062a6c2c659094d35de286967e95a7155455d49e395a60ce44f14b99867a2e626b6cd6d059a320a6b6cd6d1f720adc7d44d6d856a0b3c81d45318eba14c46484d658e361c543ae4d599702141c50a4d5585260d326a9c091086935463108dea95e70ca418b8af29a9f0f549fd8cce9a97177c2f0875c9a930cc45704d458ca21a026a0d0011f620aec7e44d3d858e0afc8b04d29860252fa692ca9b13be040450b4d2385be0d32690c76d0db5347623486689a332b0c07791dc9a2b157c0884d118246333a686c651095933ce9e6808f046a33cc0e14d07811602342f84cff8ea61d1436d4429817210a267bc6730b2d33ce094820a99e341ec359907e916b1dd445a4cef873a02dc04881c299d71a5c351834899cf1dc4a184ce3847a08e466fc5ed06c5334e2da869707cd333e34b84ec99973ed415a9036998f11cc5f74cc39a260b8265dc4731661191e05a80af0861128e1ea812309450a463238290894713b42518596996f4124358904c885310a43ed4cb3889e3572656c6212acd32a605a8836994b489c31d4ac38d462b0a650c5ad24f519a63349296993b491c2e74c95812617bc11e4c918caa12b2644c77d286d321615d82cd05a23f1a641cc8305720b2c8824c839fda0acc7e74c7f855253ea63ec77129d531ee11c80b92cd531e62c8868096e32dc41b48b7c98eb35246d682510486383c9df8d7698d315f49804c63a5fa0a9a62fc64501b64a72624c269241930de9ad83630de21a02614c1d3031530265378a5108e22962602c1b106c52f6634e830d061e0a5c1a64bd7843a3dea5eac6f12a212f06376922a977f1dd45dac1d7075d22ce11c823b003e22ca5a9c58d0d012d3e10282030b1650ca59dc775197115663ba8558964b05642b1818c946f159439349a18472022caa5494d8676358a45ac33f0d321b6a459c58b0b220a94a9148afa9da2bc2453c9a1184a30da451d57526e9223e20283ba91170b641a642258b860892436c13f039e4ca242dc753174e0c3241fc6b31f0120ee2f184329073073cb23482da986070a414cf2f04863d4a404cbeb05c51e0612a8f1e8e7b0e0c1b48bd68e7755d49d082e28e6f10f48bd4731aa2e3e5c21e91788e07451422b914c8dfb09cc13f46bb83ca586a334d1dd236118a691493871ac517e61cd81212972172634c830a8b830a54183458fa61a061a2bbc39907360b6414f4573a3924c7226ec1cf03a2259a0d0c1a11aa111860ef80830ef5117e00c8e1487d713349d843dd843a03f21e4c5a3274658020d0cdb5049e33c20cec0db0976191424d41978d2e13a20a0c39d0c561d7204ec4dd0aee15e404e8c410342143434b83c9157a05043308737033a065c3988c3b07ba58fc33a8c4d17221c0c52c43dd8af2027461d84dd0aee31040d0850d0d2e0fac1ea83c9157a24fc0a086610e6e15cc0ce81970e62165c52c80fb08be31d469083dd189a488c45685df189218dc692445f94b230ec55e866100fe19e416f8c4d0db620e43ba838517dd06862bc809d09ba0f2455e814108c229642bc8c3b189615dc62086610e76065c0d0873101f61724282831108be34645dc935923cd14be0b088a289bb02741f5965f0af230241e48abd0aee31042ba8c450282198439b8573033a065c3988c3b077e4a0c00883e31bf2163434f858f242617e426e92030eba2f643758c4d06f220e452c44dd862202740a0873d0af2065c29786cd075a31246258bef0b821374aed45f99d062cc22c7c09d07d60efc00883e30b1a37e40a083b90af230ec1e48abd136a4954297864108a218246268555013633ba1f5c579013a163c60483eb013a15e452c809d0af2163c60483c9157a30ec07d93a7077e00e468683ef1911163e04e857907922af40a084610af215dc6208c3b24522ee455e86610e76065c0d0873114b2163c22f8c4b0b9303ec28294e48b1f15e42bb8c4114b20fa455e893f0aea311434b8071024630ec07d855d1a1a101c4258d21006e10dc9e2872d103e0204210882b082234422aec039021d11862bb85791882198439d819703421cc4279850d1876312c52c80fb1076539222fc32116610f2604e85790aea311422f85610ac615dc620814107720f0400983c90a1a19ec2c8864f0ca210c4a1d43c9813a15e42ba8c4508be15841e080370026050495383b91836158c626893f08c2216452c855d0be6512ca1d8651277619ec2cb964f17de17949aa83c917b1157651b855d088e) (ReplayFast.packedGroup 6 0x1aec115801d03c6079400b807702a236b446e80611d0239a4108835082a31aec0548311072a079c0f1834912262e8c46d8ac30aea05440e68061122213fc08e934691c30974472801d002e239c2ac807711c20dbc48648e18d7608ac1b788e111b523960f381e505e24a2449548e384562352470c6bb03c607940f880611d01236667d86ba84bb09740f381e505e24a2435d822b125509760f381e505e24a24495825d06ea1c2e496890284bb1c2c0f381e505e24a2435d88eb11da1864478836911c623a4473962506762364477831111c223940f8811b0d1a0972478c92d11c123ae0f381e505e24a240f1827b11d249c4847901d21ae2382385c70b11d523560f2963920511c2e17886bb04b607941ba959b1e8e026c05188d50c120a02178c9090d760794178822b203a3d1c8828902874f415c1228f7085e324ac17888f103ce07941af83610dbe055c715890923321d941d3880f114223ac385854f129d0bc61788f39123e242417886bb03c623e40f891d32019242647882f103ce07941c1838d244e021c47448f185e2079c0f2893912120da41c0892f010e23c2484c6bb03ca242449081f1124e3ce4497822b123524860f181e5120f403484782451e6d23fe41593dc91eb096c13e48d7a38a3c821d3d5b1074d202635d825b04fd0bc640489070b26235c13d860d0d76078c0f282f10bf640ec49a81f111e90bc617888090b26235c13d860d0d76078c0f28909125e07c4115908f212a094480342f19012241c2c988d704f6183435d81e303ca0bc448481f11cce1aec40488d70b2609ec306890705e224240f881e503c637b2178c1e703ca0d8436f80871c560bb435d861903c61d8c2fd82f1127a23d680b824321290bc635d839503ce078c6dc90af220607c417888ff11c221dc2a788b926a1202635d89070c32164c46b827b0c1a079c0f181e5101238ac0438f391242239447a89270a9e0e343b185fb215e416c1088ca49013164c46b827b0c1a20244a8903a925b078c0f28925a11e246e86b901c9013164c46b827b0c1a079c81d891b11ce0cec40449078b26235c13d860d0d76079448389571b4207c44928f39125a0ddcacd4f3983ce078c0f2836106be1d2ca684da183ce078c0f28da1125a021c476838d1ccf423c8068247215d368635d81e303ca08ac1bb908e994b32949a8495583aa4c2a4a8c92706ee247249fc1e303ca399c1218e80927b1aec49a838d03e2239249dc1e303ca090c849493583ce07941c6837711ee021c470435183ce07941a848d792aa235c0f381e5071a0ddc495808711d5235e48188d7126a25443bb893b11d6026c8e98f2092771aec0f381e303ca021c495822b211e40740f881e9124636b448b49358d76096c8f54931879a49ba473d64f11cd243e561851091cf079c1a0859f05c1238e471836f070e239a471c90f06ea238a48dc931121e0ddc48d493187120dbc497490b842a086c80b48df9f6e0abc81c440b926a102c49846bb9206242c35d827911ae078c0f2893b11be018479c493b8d76242c13c91f6926f1d94b2b49298ede4c8235dc6bb127a254448591ef25311aee35d895111ae242c8f78479127d1aee2c9893b0d761834485928504ea24dc49485612b45252685191410422412a49bc1e521b11aee49d890b01661aec3a6874504ea07ac2af89490e46198449b890b01661aec3a981e703c625446d08311064e0c6c184890c9b43242c13a892928d220443fb8da1122e07a416b4da191d6245c07c88de9293157c48580b30d7607ac4a4489bab32226ca34494983a605646d0493b921609d449b890b01661aec3a68275250a252490481d301a600842c991ef086a005c49d854308a618340f58da1036248bc1df875303c6101420084ef068633fcaef8a1924dd368601180171b4148260f381e5276d24ee485928504ea25244a89209129e24ac372893b12aa56c4975493b921647bc49f80b303a6034c0108593086a1aec0f58565122e07a4836847508ae24ec2009062a413242c9048369125525264858929126e49ec47589510396242c05986bb255620543e0894f25d225540f5891726ae252293dc94f24f623aa942c1e5233149ee2a489489253482493888e906ea24a2938c3690702239a925c1d12b5d48be0f381e303ca06c40d991d8a44f24e41bb8928a413079c0f2835f06c206cc3a686baa3ef007400b80769c6f2f5c71b8e34a3df02fc31686baa3a7078c8828f37238b08447b9510583c60794122908f21af084486b50ff81f243a6030813e9d5f459c82b82bb21fd3a8e18483070e86382a1a8cea306a23aba6d7c7631b5d4336858905d041e3b4a715c1631c5540ee0f2959a8e57189c139470f9c2a1b6434c83428e1b1c3c395870c9b5b0cec65c419b845618640cd863a86cf1d2c3a18dad06c50a6e14d83668d7b1a3408d87b30ffa22ac09e94cf0d7a03cc9c050018c5a55421aac1510dca0d5412b87e7100d3f3e10b821d2021141e3b99290863f141c18f4fc984c609fa7e3c6c50d961d727c0d2851669304660b8ab50a9e30427bdc5ad0b3a08442e74f538ea61d143694f338d2a16ea03cc03700f138e62a4855518d538ae0f381e50dee0d9a2a0c5410a761bac2b84e27881e475a4acc9590741388e76381869c3b073c9388d689c3340fc22b90409c2b1dcc3694e118d32))) (q (ReplayFast.packedGroup 6 0x213ca034c81892233624d7c6db1f85268e09b8c8091bb0bb49da48cb8da63f0a427d1f500d9124e6808d811a76124c42788cb0596311c2488cd511b9232e465884f1b76094c66e48cb9a760aa43a781a10e3a34bca3989ae909f340469d84931b8635346c1884f1a8e12d42be94711345124e2498c9f19260b2c6534493892634ec68088cb193a12446e18cec993b34ec680857d0596514c6d848cb9a7634042be94531a99124e07e8d3b0f8e085c6c082a90e9e06844658d331b06194c07993b9092616646ab48cb81fa0ff469d87c7042e04146c0859d092603cc6858d2f193a173c43e91bb272a0bb412888ca993b085c2be8f80892703f41fe8493020a15f4623891b2502327269dcd3b1ab636fc165849119f934ee6be8d3a80db00b401e820f00d934ee69d82d11a1535f616682cf1b05213e244945b28be213a684c01f047d340668087550e8e1b54684857d038206f40d781b71f8614446ce4d019a1236046be81bd0eaa1f1c0f7830d000e34026c0cd81056a0acc6c1c4911991360614489af1a151e161f887849a17124466e4d099a12342c6ad82c31a75342e68482c7057e36fa684c7c71a120c446804d0986221d540de81ef061a1d1c68586d524b60c443aa81bd03de0c3468587471a1235ee36b8d178afa3f0a685c311000e35ec69982ab1a75342670b82c71a99212640d8841109134066808d171a120afc6854d17858a0b2c6c84d019a6e34041608d3a8f0b1334682878527552eae18b8baa960b2c14196832714652c164f78329160932060e081bd035e06dc640410d806a0432657c3fb07da36046574d05899a47f2427c57b0afa213c90c8d051a2d36066c58dca99033674657812f1a351d3e803874f190203f455f87c69abb04c40998c988e9f401c07e87c70e9e0844640cc8116691d3e803874f1902516c2be8d47134651c46a64cf59aba30ea55fc1ef1c1a085c649474fa4b6401c71483ff0f8e07bc3ac87550b762afc67a857b1bfe49ec2a1874f0e8e33dc30387249a63360c22b8d8099031d3c67a87470a861c946ff8d31200e516c67a8abf038206bc2bf8609207611346748ddf08ae371c9e5849101a632041ff9254a07712e469750078e8e1d3c2a1872319eb37fc8038cf518b9401e2bd8e39200e151c56750078af63d1e71c8ac89e73151c2a48acf0c122b2a698cf390a9234c279cc57f157933d66ff8ac10af633d2740c0332c11399ea0380fc895315f42bd80d501b612a47024e2b8026007c0894e0b8c125a0a6ffc54328dd37d623c8c3a957f2afc2a181af036e4a9c0c54ded985a30cc2a38c229a0b38141688d46909f213c6958d0105763412427c84f1b1e0ae46ad4de98b22183a249c03d007e124a285c03f0a152afe2bd8abf15822aec2a28ac8957f15ec55f854d1845379e25686510dce1c8a6eacde90c81374619a85c31135241e6f689069b9b230440588bf10a237fa1b3c33b06ce551c18587411c1536e631f93c29b5f3e9412290ee9b4318142cb471f8af607ac33c876d0dd61c7c3ae8d898c0e59426aec47918b1349e33a859699f727e45a185051669329613d887298bf4e1c9144a658a0a312a42bc0e305ba044a285c4cd0262036c28588570efa21049eb49c3859204bc62f4957a6aa0a9a48fc91f024613aa4a8c1630dee4d541b18c95129f480444147359532153c5cf425f84be1cd4972493f849a422a49ec22b2b7a4bba49dc6810da524e602a8df482fb153c0be4189a61a062249ac2a521ed24ce17f86a4925f417415e902e925b02f401249278ca252dc9274923a70e11a4b2f492188f2261a48fc4e924521a6c151449b81b6126a48ec6eb0e41174e3a987450da9174601c93a88b03174c2c085d0923700aca0f49138b625882488c1e9121b349c5d14909823a13fc47748f988320d4247bccff2d0523d60f381e3067a3722479cf19202e093480348f1a12a09147a048ef839e58c2476c2111e8123ae34b850d257d23a679a82111ec5239e0da8dd091cb144420348e386ee36ba470c3831ba9237601a8dcc91b7379c9e748d98a1a592a14dc15b0535235619e8d8891a71baca7e48d18b3a270a2e0c1210b8105762268d5c80df057403746258d2658fa214c625085115de0718576919f096c35d9292801b00bc0064809865254aa385c3f529b915362a9854c88170874b1b42f18982461212ecefb0262400a011c6bb00462394115870a82a31594229402383ca4664178815103ce4a2435d85930046097413d860f11c624aa12ec90300460974178815103ce079494480210b26078c4048a65086252ac49595eb0b26008421886bb03ca08ac1b49021081624ca011c25d05e2054435d825b004600842c980170aca4e3c0c78159119e10d42298609022609fc3b88dad1206078c0f28ded0d7607c449148cf84ba0bc42b281e303ca37b435d825b264609fc46a81f111a2054417881e703ca4a2435d891d04560dbc46788d3121923560a882f103ce079494486bb11ee08ac1b788cf11e6234e0f5844d06a12346178877104ba063c01180171b5a044a467c1e5233223521a8c0b50fb5054635d88f511ca0bc446c876f04ba1aec00e81e303ca005c0a888cf04560dbc4688dad00ee234c0f89007127624fa0a8c90304ba0bc446c876f03aa2c946d388e50d76078c0f288e102a207c46f6415186de) (q (ReplayFast.packedGroup 6 0x14fa698c5a300665132695cd2b24712dde9c593e094272ddc509831d16c934be8db84ea9a574e2ca334d2985a2458268dc6630545346623a8c6e9a2f11d455e4d0f97022e4423a8ba099d333a46878f7f048a4382687c24704a63d2229ac53511cd0d761ae823e9a17313423b89c89093216429f47a586ba0902083c0db02e200bc42487a5020d34161288d01849e3e5a67ec52f0842025267cc15f004933ce6a082d10572441a677c4210a7533b615c82c521e533a67919067049a407a672c15f23f133864c3847716613376048843299b304840784b7d870209ec5be4cd5a712034a664d3552ae9320e0648ed2925f320c4978fac998301840e6833325ba492a65acb41163e11d44c3882316610d9e1498366995f19942aa870c994f233c1394ca384c6325264fc053009e070264ec59b2371326606881c099270d5c0e04c91842242ba643cd6324c9320627681230225123601a848c98ef1bb43914c638c421f6c23494f8988f02fc8ff4c43811e070261ec69929c11afe2e183390d7d30e60ea92a2885f10c421785eb0a792e563408c790c9a193c4d8860c957f1a5c28686da94db1a8c09494b11a3200949c4815f038124e649c8a3f947e04dc0988faa947f39b40998e509273573473b400b801624e24edc00b2659244e00589129363002c6dc49af80163f1a4d1c00b2cb526860058cf292cb002c67748cb8016352a298c00b0a6122b60058c90909f002c6b2482d801634a23e3c00b10591eb600593328f53002c4d047938016318a0a0c00b028115ce00585728bf3002c2fc4783801656d23aec00b147d1d660058d728cab002c32a4499801612623aac00b2ccd1d3e0058d9a8dbb002c36e4747801650e2331c00b25f916a6005936881d3002c074457f80164cc22bec00b1fc515ee00592fe898b002c91244a9801622b2249c00b24a512460059222891f002c903448d80164742206c00b2391070e005875c8383002c0e141bd93f2571c59a41af87de06ba0dbc469264d06be22b803f2cea121a0d0c00b03c61c4438b860724d504162cd866f28c6173a081c0d702d2041a07ec583082500262c38585082600241e5406d8b0e104a005c00b0e9e068401b91c300d903d69b68c3080db041403684c51a9901b607a81030966041403687470eaa03f436986b10f51040e07a874f0342040c225800b290601b43ac87470afa15fc6ed8e311be2133422b80fd0c8218dc62140f58e9e0684081844b0016520c03681af1bb638c467e8df11c0a0ec422b808528be51e4a148cb51a56363c2548831005e078407e800f008a03d20d7c10500da1d1c3aa81af28be03f462386d30d6213043d441af9c0233a41298d46820b52240054103820a1d1c036875502061b4c07e857f035e18dc71886b1254230c20d7c1050e8e01b43aa81030da61d64320857d2ad10416081800b01fa1d643a38641290615fc6e58e130c6e328c6f1946d1af209346764103911e002a036c74f0342516c005857f274e520c01b8da523860efc933843707d203f43e39435020a07740368491005e06bc0818dcb1c26378c02285d70b3218dc0428457091e30f20d7c00b00b636dc6ef8e011366115ca43881e8207002c3a781a128b64e9ca4180372386499c07e943500da124425a81031a1e375a081c00b0e9e0684a2d93a7290600dc8e1926701fa0efca1a806d092212d406d83b5005e1f1c0ee83e9092615f42bf8d05008a13343c28825001e30e45ca8d310f5a021416d85a91b3101b62be857f19da33e46728ce914da3382005c00b190e002c20681ae801701b400581b728b9002e0d7874f0342002c08184510989040e3aa806d06221d1c0db8d7a80171d5403683110e8e06dc36b81af0432124c3a781a10afa15ec7e185670ad2385c0de81670b4607044d18d1b271a002c08141c18e9e4ffc0d041b7835e01b410c81b703821d3c0d0802d092651f401c83bf07d2131407e81050f0507060db81af0e9e06840e08da508a213140d7849324b603f43e38c470d4e041474041c18afa0fa428781bc836f06dc0d7806d026e213a0d7c06d06221d1c2be8755035e26bc6a641af992601b43a781a1038206bc2bf8d83025e1e4c4ed8d3f1992034c4b28d4280db1d3c0d0875903821d1c0d7857f00da12346498cc90f26276c07e84911a7e350c07986631aae034c4d8448d98ee00b4036849301fa041410e925b091a38a2206cca701e61034331c74f0cc606823c1d44925f112361f486a725f101b60368d4d19da1d3c0d082531c2611446d241bd87d232bc07e406d80da06f41fb80fc837b06f46608d171926124c35380fd0f8e04147408ca6837b1d1c2be87550cc2232a036c06d1a2e32040de87470eaa123462382df0da512363c181310e8e1d5407e86d3091a2afc4fa4783837a1e0c6ad945b05be351c25a8c468f0706f43a781a119320b7ca3e8782993306dc3a38755188e04c442786d299031d1c3aa86610da506f635381b709261d1c3aa80fd0da60414246945b157e28446a38d83026212d40de4a11805a4be20dec493142106de1fe80fc80db07040de87470afa06bc0db875500da0fa47148d9d0db613ea036c1af037a320464c8d37038206dc0368d5d1b3a124c3c980fd1b2e33641eec0c9081501b6249806d0f221f34733406d805a01b46b083dd27d9213e24980fd0f8e) (ReplayFast.packedGroup 6 0x18c40618003163206bc8768ce917664b2c6c69285a59a3cba830c43d20c136360c99284835f030c58c8c95231e363483890871e5e39f421e8029043e06ba6c6cd8d0432086c77f4d8d832636347d08e4d0b4252426c6c24f22a23b4421e81ae963344948258ec1228223362ce8193268d000e41a8279267618c48cc80c3192a2c6446685a11b1a4d147928e351e5a000c9b4534584a23dcc7b58e3f043a000c21d81ae919b4e444664b19a5fa561c58c8f5d1eb63d8c2d08f1f00064d1a58cc253163240fa414d59b105209241279028906b20d49a2827b0ee645e61a59283080a48a47e18d00906b4d1413c827b0ee620d48bc918fa6ae419a8bcd34504f209ec9ea8773267618c494180c300e610148c7922922f1463e4398203272545e68bc8fc320f945e67e19179226e463c22b821b273727cc599833716114e4e97f9380a68b09e48cc8c9520d618c413c827b27aa1dcc9a2933b01864e44941840506964c8c682cf291a0a3dba46bc8d71e6d4d1699d8835001241ae4668d8da68a3c8a466c25304aa413a41ac037192a432c4398835080a4c8c14c48358e86363446640098762030c41a92ff16323d747b185a11e3e175c22b85ab03b6002258cc2532616410241ac0c323324e4458c82511e4a175c21d84572666121c78c88350096511440d808108252c6606193911e423dcc8358d5d04362c629c8c25304aa41449c6c447261541ae43980c3080a48a48358fc31f063ca47ca845704362cc2835c253088e4c2c7e1906aa70344bc99990a2a6d3087ca4853658b1a19ea9abcf7f049e452a9a3c21d29214d161288f68a6774cecb409065a68a41941fd8e70a68b0fb41f78e7aa6775a0499d9343a68645cc1fd8edca6870fb41f78efea677094c99d8e4b267f0fb4720533b87f60fbc7be49c38056270a830c457090e5a249ee4ee785da21ca747ce8f1dba4ccc7735011a0224184044906aa6734144044904ea66726cc22b8d8e97d30ce41998be8811317740448457280226ca998d56b2b354cb62f6823aa64f18a47e15323a4523f0a990cca50696432a98ecf2f087a41c2985c45728525a242434d01a2be340483e5307ac2e28e2980ce4d087a3b9a97fd5872b854bf671e92f19cda094c76052e5849e3d9296ec25104a63d6296cc08f00494b2e10f82192bd94ae611c8e290f514ac614c862909f54a761cd929c8657279c4f6832b13f54aae73b82531c8d4aa657889fd06622d22951d07b043e39da94ec1291926479a94cce851fe2094412a8bd71c694a4e09486a305260c3a948c23b0472162ca9f47d5a8061f546da52858b3a52425bec38d16f949ee24c866305d12abe1bd838707122aba938c603242247227ffcf4906152da65b48ffea4df3d24187526b864a0cc45b3525b8be2165a929c08f047d128e9cb84a3260d492e58086e316891b063b386c0a45f1d846375227893219fa912d37b244738e462952198a062e5a819c3990386123c819520faca21b4a904c8cb0c19481e37b94aca3f3117c3f151f7a7d618328f7c6071e9147ae2c9860c9c5300647144d258caa12aa54dc41d0fb5298654d8d2514c130f63ba8c3ca3a7327c10151d185f6070a67cd4cd094d0a6e14d8cf8a3933d240e151c5867a349c36a4fdb9ea633fc69383429d03412c7408fdaa3731a6419e8e0ea35f1db43aa51858c46096c35d839d0ee659440e1516b89e6557289fc493041144ce0e184931e92082288dc2ff0385441e0ec834b05fa070248fd201123d2eae5bc8bab147144162f090338de2165a6a0cc690d3e165a679cd4119e640cc83f51038a2e598c28750e1a1c22fca87ac4f9137d43be1ea85baa1c328e427c8bf8a1b3151c5fd50d79b9a4d4284ac62304b61aec1ce8d80a11f33dc2e94db79b6e39940998ef496d32da471981331c8d40ee32a900781d212aa7ffcb691c793f8e9b094669f8f244c1f14f819fae44fc25d91329e931a8434e85969d4b3a944b34ed390b23a36297853e8bd717ac0e14e81857243d2733c6c70d9a070a718cd270bc226ba714c01f0255385e33191ae9c271b2436881c29c1b07aca8e4e05919618340f58db89c03022c0604ddb9bb638048b586b522b9380635986b722c122369078610910322344404dff9c0237fc7674e019bfe0fbc8a44dff87da0fec7624df18ee6349c6f1d6510da9377e051809f12dd376e88d91170d62444a4cac99506ee267a6ebc7230e9616ec9084dcb9196213c3084dc79b3a370e3a58e0e9b7f1a944654db38b6e36ca6ddc43d21a136e66c0860c9b6f04dc0978ffe9b6307bc69686630606232c2cb4da5866e554a6cec67917ef1db4390418b836606ac0c54ac58e961d0436a4ab787060e0455b4aab95560e0c1c08ac495572fdc1c68aaa8013121c41a877d103600243e44d9b9d1a0d326ccc3f52921365ea27838107062a2a6c8c457286e363eb3b84869b1704ac0e0498381b6260a6c1d11b05a23f426c0d651092135f638b84989af72f641a54d798932165a6b9d05108ae413a6b2c3fb1cdd358601e85ad280935767b584571ed10b26164905c9ab7594495f4d599e5a1acc7984d57a61a07026a6c04729b516862d08f2f0b323cb22d0c59d0b423e826a5c1b3037203c211bc2370049351e6ac8ba29a8746dc2784d3f8a5e14f269dc095004934de42c85389a67039c09547518ea2)))) (q (q (ReplayFast.packedGroup 6 0xd940ad8d1b06c1361e4d18f869aeb008c6ba43a7874e43523a7c0030c7e18f413c827b00460d2c1a1874f0c0619e485c920f07820ffc0088d908e9f000c729827904f60d0c1a5800327f2361c835863f0c7a18442f088cb1cce384c34b840700064fe430885e319520f9c02a801b0bc2503c835827b1d8e0d943a7956b054e3a14174947d22e736ec59350d382c2057c37c4fbb873646d401281c101d60c3a7a6d0d31f763d341218f289f77092412790229b773eec6dd8f6b08723dc26ddc2451b75435e71481c0a173180c31f863d00463604908929b0696070c32b864d05c542ce10895e8a0d738c41dd4fbb9e42111482b44879ae6121a718c075078135d671882ea99b70e649df956b1a72336c1228d749f0f43dc5764f47803e512a79cc0d1004601cc03a933528fa163a773d59111a93b7675e913b043a411a747c3d127a930a67638c289bf3008c5ca8de29b23080c7994d51a32a376451d8b350b3635442618f809b174f646694c2d9196349a59ec9f916220c7457c4b39940607c45104b0f881a043a586c4c51b1527ce4f98f391e8d27ce62e89f318a52c1e6168c230a922aea57fcb350aa62a1a4fbcb1116862c0454387692b8927ce2a78f39158120e641c8aff13e627da57fcb0713e2073c57f49f796262c345878b0b0ec2435a4f9caff039e27dc4f992bb13d52bfe6ea92e90dc62bfa41ccb4913fa2c5459c8b3d066e20e26c7d2410fc600641f34d55893219ea6a8cfbb1ac2395a599c3e9080e3aec89c9135208a46c42cd802d1ac2427252bc75d14ad28ee8648f63048a4122478cde511e20c9c1978a3a91e323c45d14b2f8d3e16ea58cd1b70e5a597434d8da09613165c485c69f21dd242610690be91e30ce419a8a0a91d323a478f48cd93e62c245998909165d1e561cc81c08e8f008c6c7470b8e921d6c32040dd805a00262ce8d608007000c004877323ae190438580090ee619048eb86a701ba09e400193870c62030cac887471fe243b45d983fb0b0222143ca88cd007a23c480b48cdacde01ac0168f2e8e8f18740f2954d0032559c6fc850d1a9e35da385c61f0c3a09e49c3827b01a201346a8956700ea100c6bb80230eb6349c5368fda80130374414827b00120d34154834b01ba2334ac8827b04f2000c9c3851f0faa0e6c061874718f608ec06881d3252212a41f4956b20b645a48578ed10b3a3a7a004c0dd0a3e09e400193870e16358c1869591001243b48658b1908060a644858aa69633145495840098a3e09e400193870e160c3400495908e17037413c8003270e09ec31880c32642329482590a31eca45042ce8031119a1c2c1fd8d608a3f1d0c28f40dda3322c64ac880dd0c4218743a28753000609e40f2954d003237e4ab38d550a1a353c3694d55963209e406e86210006553400c8df92a7a56443a9938704f61f541a58ca51d060ffc6c840dda3322c64ac880dd0c821dcc3b787490e8609e4001938704f632546548d551d1e0d2c94c938707fe030c1a687470faa0aa40e9956b19f64aac82a95cf21513a3e13c827b000619043a1877301ba2c6464a8ca91aaa0ffcac893871d060c346528d9199f6478a6aad591270e4a4458f87d52c4d2c668cc88cd8006002620080088e8f1f543d440dd81ba1d1c85c83fb268d1d1eac883e90c821dcc3a487410e8609e4001938704f6325465492910faa32941a58e832bca1d1c8f147d5861a3554187470b84f632941a592fc81bb0fa4001804d006e01ea004c00304f2325465494610b165282001c00916324d0c001864104f218c406180dd22e63dfc76e906719d200a42ce954d1ac20064b0890b281bb002458c93430006190413c863101860374b0880192a9a2ecc8bd90ec81bb0ec49a18ff11d1e1f545d9803f119a3cbc80b9029005259bc6b0870b0f1e166c26591bb08c2422c9ca80d527fa0bb483b80dd01b640e40038fb68fab4d0c7478c951b2223347979071087a1f52747d0ed192a3a3a58cc00916310a7621d8f86801300248c78009105209e400186410eb6187406780d10c3e1d343a9827b03ca5534a9e808f03820a749429301293d1f5680b933320e10a76061863104f2000c3208ba700125a0464a8e8f2a7a079413d9179053a41ac97f85a11dce1f528bcc00904f645e2835c2792a7a32540f2827b053a10f4838824f22a10a765d3861f0ea618c4061938110e6548c14e927e9d1f3a3c7d047d59e5e3d0410d87d480130024835533b83d60d32004c0030c821d4c0049285233209e406780d10c3e18743ad874d04f60794aa6953d011e527c0e09301880a4c047ed400984f2000c32093d504f618c499d800923311e663cc80a4a68f579c9a2c24704a63d42004c0cf01a21d6c3a68c952a9a54f4004808f03820d2c980c2f906c54b361768342a50b4e9c36d4d8f99ee1c826c6cfc3053120d62ce802d268d000e3b9827b04f218c4061933b106a000c6c68d8f21da33a45d9917b919a4a126c7d18f192a030c8bd90871e5e39f483885ab007e10f422b8d8f079545ee061917b1f422334726517b8186093c1a682a91da2102c8b44e8fa2f642f421e93329b234c047474d8d906a2c6613c863123322c648354d61842e358258ccc952676030c58c8d8d1e4a38d4796843b1b21363664a80c327212c6664a80c304a64d120d7d6151ce5000e41a82792676) (q (ReplayFast.packedGroup 6 0x29fa57ecb3d25d10dae57e838506d62c0a53fca8b2baa29fa2abc5530aae317297ed35117bd4ba65a289f9166a2c44a948a869b5336a47f29055057243f2205d15d20aa3b2c2059144a57731745ed836d17e521c63b2947b10e14ac65e8850317b52476393891d0ad12fe651c84fd17f14a6e4ee8ab50a062b02942c35905d1496e32a8d36a42746dc27651e3a4fe496a8f0c08f0481463e07488aca2f749fc0e14d419a82070a8bcd651241e1c440e15173993e4832877c65105d1435619383351745433e37581c29acb35946e350b7a70e3a226abc1d3019e01cc03a8d569f9f042408580249d133a247e790b7041e41ea85cc04b1e650ef62268611077a1bac009883aa15b008c99a5061899623926fccdf91d2f3a5c82c82191d9d3a5e10d821f1cdd37e688b903d043a3aca4f9c9f3207a403410a905893e727cc10d820d2159191e226864694db0e6c5364d399d9e0fc47624c9b9a5a326c1078d389a6b26c446587110c21325e9e58f32991f06c469987c705d1084e6968c97042608346474c979a5a325c1078d349b77411489a821d1d75362e7a485ba9acb593434a8e0e9953187430f8d270ba5317e0f78205092734b42494be995864e1c9ba452d8a5a159a557cc5f15852a76226941c95271d9438392e726dd20d65f48a33066a292232bc59b1ac109ee7a494d284f31f541a54003906a000c32b860904f209ec3188a9d15263b1c228938f155e32a2679c24f19b63df41f78e4a99b7087499f4ca988a242e2652cf230492407a54ec8350006195c13c8631018611345498a9d155f47843f14a9dac6a2abc58f8bd7270e2a7410e8b92955f35941fd8b92952720d494149f3a132084488b493b804606340c7803526191d461ea83d71da506d60da8750906b0fa400186570c0a182431f863d04f209ec011863101861134228933519b62a4c9c38ca51e9226c436f893b2b2220d43f192ed29f23a3c00f92b501a63ffc45681c526ea239419e89f3155e36ec82b8ecd043a458a41ad0b92c6a2a745c98835219d2e4e71f82451d2d2a7680e8f21209e4184828493b8006195c3028023194a3d2413c8a93270e09ec3048451266a336c2268ca90c7e03440678405259248a42c6893b0cf63f0c7a687e325da20b462a92b505d233cc54e87358e06456c39a8b92927724ec9424ca584f22a4c9c3800304f6195c304802308a24cd466d844d076e181431f8631273a080c1028ec7080e006400d858d0fc6043c85c83a71b1631a46528df905c2255c4f950b9aad64d544f98f4f204b3cac12490249e9f093c1218f4e9b17080c102858d00360d2c28684ab0a7627ca549c00304f6195c304802308a24cd466d844d076e181431f863d04f218c45498f491362362c763959121720c3c2dd90ef1d1e0ffc5eb90d29b173d24001863f0c7a09e406880cf00e64f2c7dd85bb1b16025481992ec9527008c228933519b60edc2268a9321aa365cab590dd256a27ca86ac44d08a2008c99a83b719b62a4c76390b91d0a43542038b2f1e66144286ac58d00464cd466d83ff12260f5486987e31d1e007c255810f037a3f948ad90fd22a63dbc8a690550572041e25c8106a1a706f47a650b98046165c424857b25da55ac4f983a6952701cc9e5840515262cbc79990939f8638e6439834b1557444c822824f1ebd2a4e01185971da61264331920f10e60d2c17190f71746376c6cb8aab152638e48cb4e8f86b24bb26ddcb111baa2d125bec1b1012a46d2557caaf153b2df4549caaf15260e0c54e4d8f811e435a49dc33d1275362e0d890d30cb60c3a6c3c09116192a8698687c6907306bc12190931d35195e1dc800320d63b1c32b839b0c7e18f413c827b0046362c41c860324e23d2474786dd1362213c97687110dd650246c78d87254e4054548ca9106f60dbc1c38aa095232dbc54883751525361e5eb85bb21de0ffc70a8d869b1f36ec58383a69073000c8358ec71b1609ec30888390bca17841b2956a9b17008c0e9933528fa061a41cc0030c2217949fc906b04f220e45eb93d9241920e632b839b000618fc30888cb0d461a142f2906b1d8e178431e87550bc6362c203917309e6000c30885e3195217942f08365281e18fc31e827b0be6150c1e08839002a53da6c5c3ff1b0f2a9c7a64d5183d22e02616ce030a212f5e7428aebac06424c1248bd68caf195c1dc4ad58d8e30b232bc65720d6484a3a7c35b01d60a9a32bd06b0e9e354456a8407000609ec13c906b00462ccc65286570c0618fc31e8aeb0e964f442dd4d75a21a3acc81e840b222d2a461b48381152131a67ac903d048a4302575c02303863504288465780462ccc279863f0c7a081485c921125363a0c0e18657093231a487b89e717462b8457581cf2c8e2ba2599c6030c7e59446f1871113612b56001863f04f209ec011863101860ffc9c38d751d06329456a83d512262a9c3888b3295ab180c31f863d004642e4908929b0386195c24c8c692a4243dc6c78adf15c22b541b495929aeb180c31f964d1bc61c444894d518e9e0fa483580030c7e18f413c863101864fe4a0782051d0618442f288cb1b16101c6ba8ca50d4a13649538d552ba635426bac6110bc217949fc89af254e3b1c6ba83651b0d362e00186110bc632a431f88cb20d61d3c13c93f9040a3a0c1ff8d8b0c22179467d8f4c9b23) (ReplayFast.packedGroup 6 0x33c9a14f3d9e7a02529a1c34b0046043c80a82e92ade09ca92bc0cf01a2539414d8075067a495c9ea95fea4af101419e80cf01a253949e5829b00ea01cc08782e924ae1a5ca7b895729ad495e19e802329ca00945868f3d82be4cc279cc58b24ae1caa14dcf3905350dae2868d86853701d403980d1019e000c9e5802305363f242f2827f04ce0dac3c1c02306960d3496c94e52bfd0dae7998db88537008c03a807301a2033c9e5829b06960d34a72802506d604a4a4893ff117655d417446fd8006184a1b5c075019e034414d834d29ca0d2c08790150dfa14441b546fd800607ac37e436b8f06033c9e5807500e6008c068829b069a5394012834b021e0ba417c81c10122119c14990150622016c7e1836a8f07033c03a80d105360d34a72834b021e0ba4149956a8e6b3c2c21e8fe08e074d0caa995330ed631b21b5cf0306d50a6e011807500e6034406793cb080a4f447a9846b29fa470c1e0844d2a1a0d0c24691af16fa0704297878305360d0c38182f7125e2e5c1bf93c50e691c0eab58703037a56dc7fc8ac11e7a4dec6294f3da0ae3cf4a88c21122c5543603a93cb0006033c011840529fa3d4c03980d1067a5394012810f161a0ba40af8793054e1db44db47039e061c0c59a54fd8d2e01c439696792b3953eea378490a9ef065c91494150cba0ba41a14d8780460cf4a728d870049275608080ff13a953ce13e928d050d30ae6158c22a9e3141c14354ed800609faa75c1130b1d536ea6d8f2ca9cb103407382e89adb09fca2d9208975b039c5d6492f9ada24ba615cc2b09f22942a71c38318b9538615c9058a9bb1d8c62e54db8c6e3cba648cc9122d14d0e9a1955310da3022a68c7170e224722a67c2f7202a533cabe81a0a99f1de490454c3a85611a296cc2f901ce4b640e054bf8146095aa5ec63f1aa912161e88484981706c460554b99a0209546824d358c7e49ec69a8d550d424ed2a5ad2170e5552c631b9332a6874d0c9ed4fbb8d323eea68ecd1d270d4d0eab48c0908e24d0c6254add974650e45d18add064a279aa56c8a30a214cd601280e781ce4cd2a53d3c30c2552468ee840326e9522600193fb0c25521e4859210a9073684a3dc61f0b751d263ab87490db527b634c86d2862727a418989eca8730ce4a1c547995c60cc44f74af3865a2bcaa38c8cb0e221832617cc2f18b151be0fe8f32a74b179c21651e5a74a16448f2546d8a6a463aa34d2b523592e0eab286530f2b03ac073879505412bbe5d18aef15c6170c5c14aef8b8e2bbaa31cabf0379517e2f38432a6d30c545124afb9bca0c5c57d53478eda44fa867c76d0da92dfe6a2853c956729045bf80f9156535263b890ce96e71a042f5d52d0931179e2f385ea8f171e2c5374b299abe208a589cb23165211e44c04b05974259b44c748f1a68e2c149b48b72865723c41958b13066e5492589cd49162551768d78342a27f1d5489f545b8c4a46ac8bc545580461242536ca6d03ce2b0aa29c4691241513e27c8b9ca5bf119c2329361035606e496f544da93a0d0aa24c5ed0bd2399aa1dc755068550e61918a06a55b0e6c34c88ca9f0b111c21d8f8494af4ab452b5435a7c23252a19c5c3189550a63b68de2a83f1db439151c98736472269dd30d1a755076a6b8fc2a8331db490754059f2605bc7fe53ffa82a4dd29fdc1eb109d4fc6309839b1b664f0c80a4bbd86720c845de53ef8d324dfa9f6ca7106422f129f5cc092aa60ccc07b53e1a6c21e22942c5ed250a08fa617ca6f09f2318260dc9ab183611e461753d782ae47829ead2951b394f463a587410da54f3e8af91451ede4c2c8a6465f8ea61d3432f8d5ea79b0db45804d17956a345c56550b9804601dc85c8596a78b0bc47fc8feca2f31db48bc4ad58d9a2b52490cb4112422cc241ac8352ba11f5614983630e961f529e1c7172777232c307525fa462124a880cf4925b526f62e189bd08f230fa466c01524bd1c0e8b08fe50986456a1b5c36b0e0623327e5c40126450ae615c82cb05663f2a15cd10105723fa2445d27711154ee60dc8bd91b41222e22f803500ee4b6c445949ca12b087450849c38976270a6e6c5471b9901061d880408b1f008c2c743bd8bc60ef2706c6032129040e0018e0c805f00bc081522f815e034a323c5e30c8d33be3b3922e82c3058467753b78ee231da6d0c0231b411d3e32d874e80df1bbc03753b58c064ebe0118596892707bc24953ad800609f26a7cd4f00e130de0ab8c36863f1dac18f4df38a0a37ca4d0c08b134120b61cd882ca7571a8ca5853a3842e529a9bfd51926fd4e4e01195f2a72349fc2dd536d88e64db452c934389fe31022a8c551159d478e2ab8ac0933b0ce44ce5023a3ce07f4a834fdd85960b347ee5011a022408a1c5c02323c50e16a4e8fba86ff4d0c1c5837f070a2a6281ac2cd056e40d29c0c327065a28f29b7d36f06520c9c4fc536f942a0ccc5765369866628329a8c30b2a3246d2983d30726a13ffe7ff81e3060d4d5e2c5801924192c2e59b8b0b066e27d252ec33506662972983d30706660ce45ff535196222d0c19b89f8a68f2c14571438b96f20e2c5565343959e30041be8ba4a5b7546496d533f89e656b25d5cbab267e28541898a20a67f0c741948b668daf33dc36b533581d60702990c02327114c063b986d494ff194c1b1436b86d6))) (q (ReplayFast.packedGroup 6 0x481c514413589f6284c7368d350cc2018409a813118262e044d2933917ce0dec3b5949b075134d6509962d14260fe41fb8ebe96cb0e5c69a4a13a652284c9514a1d8ee63a0c91b88b504ee317a509d329142623c445a8d3d16c1284e994934319fe48dc50e8b65050e1dcc50992be96cb1dd445a86db0d2e2d9250ec315065a0c9c69e82871c22287269ec8b51a794d0e951934311e24ce6741923726714a8e951821904363bca9a1d3432433486450a5343862a0cb41938e8319fe48dc99c9331943a46bc99853398eea22d413a8c5ea6634e041c48df8a6532bb44fc8317065222d457c432986522c42967c5011b754aa673683fd2091495e0328968a323379400181e9065e292453a85c520f52c86a3c8b2098331dd460c507f93f2140c59a4ef793de0c5c57a4b65942a13f41908b649a7b0cb418a8a2099e302cca7c44fb89f61b6492b84fb0db2140499444fb8db213ec69e8d471746376c678824f1f2a086c3598ae307f63bda69ecd3d200a37940f4832f12d229240328e7f058639ba5b0cb61141a0c845714a138eaa1a5c5094c198ee60a1a27dc0030db213ec97e9329200a4b3c6fc81e903ae0e247368cb7249a30640338a7689f7000c195827503ae13ec9268d3d17462bbc6ed8cf123223bcc8c4870104324aa269ecd3d20aa0b0c83f4d839b0640f2994d04522260b3489c52fd9a8e2bbc89a52cfa59e401296cc0e70549284e50984fd142944667ac903d04a64462967cdf906f6569a27dc4fb200a351c31492859bca0cbc9b452579a8e58b46dd8ae2a3f711fc4c750b99abe119281ccf2f02de3eda7e5cfc929a53e0ead783a92a6631b2002c0051a6b0e7413ed4ed04f909fe34c827e9a0b48e42344d01849e3e82002c00525050e16adc916884ff46aca7d427b8f1603e468b4005a796001413f800304fa09ec1a5834d05b60e1400293cb04fe000c13e827b1a460d341a586230c7e126469a87f58c46008c3028da11e9207f42dd4385806e147ca4e807684ff00149e58287019e034403a87f506960d3416d8f8304fe3f2485c8385004640e403a849507d23f2c680438580461bd411883849a03030c91c94251a02341431b8255279d42e63fa834b000a0d3416d8f831f92243a83ac24f04a23e821c2cf49070940e62f2879b020653427cbd15f0c6e45727c1c829000a1fd4691834d06960a1c03980cf04fe040c13982ff299e4fc23fac7f504fd3de65cb8b9f0a922a626b6d01d267240323fac00527961b34363825b0d761fd4a2482671f9216ec6bc47f5800a1b3436786c704b61aec41488cb1ad909ee363803700ee09ec33a8653289909ee03b804b119a233c01191ab1cce09cc2f690b8800b00141a687f5080a1c3a002d3cb04f600141a5840524513d0ea1a88289e7b19944384d8788fe55e2002c27b000a35dc1434cc7998e266a554c64123ae554213dc27b1552101466c4d57a6da3a9266ccfc3111752e4ae0427b800a4f2c55487f504fa18f41a588cd08be008c445803700ee233c02582730bca08fc13d8610911718fc31e834b08be008c30293ad1e9247244459285202a09cc2dd93b895532aa4648d3cb080a212a647c609050d31aea718bf29553008c3fa8773080a16f4302920e92cb31bc4e484791899208663284f914e51fd600282868f3f00d40c2818313b51e0e79882111e851d7e34b81eb0eda59140e1454d8a9a2b02381c471187514a640788a1101a200c294870317c24b3c63347038bf6238c97e452997ca4b3c635448d8bfa52fa1b5d0751f6212ec83f4291958e13e44ee415b8a1a01c2002c005068601d401180d1019e01cc0ad834d0d324b641b581c1024253ac148436b83620c3c13191fb25910a46039815b019e034403a8023000a0d0c96c848d069a1a640e0812905fa0a4214dcb8b174211c45c84291925e10146688aed02320dfc7814119972e0206a278a14800b056c011829b00ea01cc06880cf01864f2c1f494e5004a023c04981c1000a0d2c09482fd0a223f0c39880811a020954adf40819f2e3e542948f82800b0dac856807500e603442c782d901e6056c01180cf29ca009404781c102324f2c049846701020aa414d800301860fa4188805b0d4e0cf464784cb0a1a1a5c0cb94ed04b6098c00286d30ebe1c0a002c167086e3824321800505221e0c12991811ed63cdc9998f688f073244857949922950a46128824f1efe3d045548fa0800b0a44002905920b6414482794b12019001612a80048523536c78c8f2326663c92002d067202e422c81c90871e5e47f42cd882510421fd43cf8891014a19b4002837705211c0eaa98c09039e4ca409c45299ef252c479d436b81a2033c0ad807500e64f2c001878300465394012808f03820cf4647850d032e09fc1188d6f2bfd056e03a807301a2033c0ad858f081a044c067802300e601d40ad930d01a2163c2068025012a355c9e5836b069604a4856807500e603442c780f3000609fc9b0831100b6112c381436b804601cc03a815b261a03442c780cf081a009404a90ad2796000c13f9361067a361c1b58f39032e14a4225842c90534664414415ba4ae0d341a1869902b61014668415ba4ae033c068834300060a6c13f802300ea01cc0ad80251e7a02444b282f906be4cc20adc48d01ce03a466c815b2661495e92b80cf01a2539403a800304fe) (q (ReplayFast.packedGroup 6 0x19e40968dab18ba13e46328abf0eea3004199870d243a21c655f8775076e3a0c193828d1f9250545af824712711c3662e84f918ca2afc3ba8c0106661c34417d1411d820874825470d98de48dc67f86130c1a583c2f188d9189a11e44e4840708a20f5c7418ec72b2214fc104828d2aea172227dcc130a063162193d64f11f50c5661785fb18ba13e463242d389ea297a096ccfb025a00ec4fc813702661b6433c81bd168a1a5c36d8775167a2c445cc91e7070625cc72c417d8bf61d8c0be412d80761b6467f86610cf206f434b86db0eea2d040de89f9166a2d1458885030bf6073cad78383163e203c43888a124961c342a1855511b22a1c7038920807713ec01d812d05a60c546dd832b080e0e8c7444315864e27e2169c4fb00760b4c195831504ee20bc19794390c522432417caa715da18a418943a384ee4e1a18ac03b064e0b4c5d189fb062a289427d832b04ee4c9a169c32709f600ec0968911080e33ec7419387236209dc50a8a3903d20dec3b483a3196e204433087f705a60a244178fc292230c9c27d800300762e8c4fd896903d239b40648f1e8b7f0f3c7e1432780760c9c6f285bf06630cc457645bf80760c9c257cde516850c9e27d8327208a3aec89a821d0006261c0648f5e864f13ec01d8911064e13ec001803b025a101c2df8e83051a120c2e88b5f095e28fa488c32b1bca2a9c576831304ee18a22dfcaa71d4a244495244fb8b7e28542df8ba1007616fc5d184fb0b86379489a8e831d7e243414681310ba23f622dfc4fb007616fc4f08de5065e29d24f0c5bf09f607a401d94a5208916fe01d84fb0b7e37941978a709323369c14345bf89f607a42df85c3209116fe27d81e9208a16fc01d89ef13223eac4fa828704fa02ccaab964113c127d66d389e103d2555c7d54991932227be0f48a772cca47dc826866b14c516fe27d81e9147e16fc4c8c07f1b4e23ea4bac97521ed16fe01d868309f616fc28281e9209a199c62e48fb850e1d2613e864b83a602cc06945bf89f607a401d8c71209a19ac62d44fb95da00ec4c88aed064e16fc27d8b108b7f0c9c01d8aed13f216fc6d38a8701f201fc7ea45bf96822bb463f8b45227217ec8fb9136864f00ec67d4313862627ec18c89e886270cc457d403b80762bb4193923719fe00ec2df864b235e0c4c6d3807f0e9227d44e5838702023f923a4d1af0626369c03f8317127254dc15f8fe48c9716fc01d864b26de2c42325c6d90e9233fc3ba84990d0116fe555832780762bb4096803b064e23ac0de4329846609f2193c12d0076192c2df8327065227e2325c76d28c516fe01d89f90b7e1b6491b803b0c9520764db86808c9719845a08b11168a17ec1bd81cf2b5e2a4c407924b0dc2228459f937702c6150c5bf45bf807604b4193c77528c50c4e57983128637099caa6403b825a00ec741931f116a09f41318f4c80d3357c1a8403b807604b445a806884274b2c5d9403b807633fc91b83270426282c18d8a07235e286c1f5c3831bf10c9e01d923719fe0c9c18a832d2661084e1998b78807700ec50a8213007604b43ba83ea899b2d7c257c2431bf1084e36c803b025a28545bc84af174a2384408880f0ffa22841098ba111d64afc5ce86850d323a0c08e92d716cd12be3b683eb972e2afca2743a5a35609f2109c76b0cc22e942fd83830e1a1c1c2a186e10dc62e7c5b78d452715077e8d894b300e100ee096803b257e1a64034d31f1d0500ee0f4812d095e1b641098e6d004600ec14082870eea33fc91b8e83209222d455f86db0932098c89f91b12036006c81f81df27fa0a8c1d885ab208640b4b2883eb099a192c2ea881d14d216fc43a403b83d21b647368213095e04b41f480c319fe48dc7419049074a3eac01588fb157e1d5489f91b10076006c81f806927fa1e3c821877d07d523ee99c8e831f92084c3b68b952036412c478c24b1bf120062a789c0895f07a40968213147e33fc91b8e83074a0a1c3ba93e9227d0e9674184070ba201fc65e8668826b4a8c6dd412d825a04d48028b1f13de58b209ac12d026a0e946a392a2874b379447d832f03d214048c892571ced04d6967812d9a6a04b447888b516c23bdc18a832d143d04b6096962d145204b609a907f025904d609692a903d24862096cb1f0db204d42a18cff246e3a0c4008d51025a198449c84af148e1dd43b68a33170a292cad983a525ce4dda400ce83042601fc6fc81831676061464f9347170904d609a88010a024a8c4f7caed132327e41988b429003200409a962d200a351c0f492a8900304d440088fb96423794524832f1419200609a8501145113ee1bd9112851b47748d884e909d616dca5941359a6a284c35384fb19fe48dc09a863100061dcc95f80230eaa04b475d90451b7644d4b2881db15c623ec4f78af50b3a16042ea94df10fa20049d185ad04b61f2413e828d21e6001c7ea8cb9295d04b695f8685246e33fc3b9875500062c7c5c08e83143a07a40f78be71cda12bc26e837b074201840968811298e264209acd35142604d4514cdbb163d200684e8ae30e9248dc67f86db0eaa1a5c57a8b1d175e4e1489f880100361edcab28ced027904d669a8b1f1a6a354469a8135148912be5068749246e33fc36d84990eaa44fc2498697143e08148d8801b1486098c81f9565099a40b4821828b095e) (ReplayFast.packedGroup 6 0x2df4600838d15592df61c18381159d2b4e5698c3296d34b84712859696c335bc37b957496bf48443904b4f8016070404580249667022c6214ab19bbe2ac24e1c6b30b36270a4c4c0151a49257e4af89888a631364298431795f22bb418b89f896431dcc00194f2963b2c2c36e4b1596ca2cca585c0230c3a187c8474afb87a20f6c28741bf8eca06fa57acc0106d22f92541c54707062fec1bb935517991be61ac86f892d725ac541809b13012bce0118ca92d052bc628b803a95c311f44c34add99c22c7a55cc309060e3d240dc85e316f92a4e0dc8b7c94f72a241928a7a950302340e04a4394862bc253bcd7d0e22244c9da4a4b94962c541bd8af093332a1c1c68b44932b26541c1899894eb16ec8194a6394c621ca534c4d91105298e6b18510940f34cc649499f940e27e24ccc99f06d2266252ac74b0b75292e1c4838315c129260e48966948f0e341bb8a7c86270c4c9428adc944b28945934a43871a29e251ed03f2036402c0449040944f2fe45f3487190e228f41bb8a268b9b49242e64a3f9d860b4472b4a3b87820054456499d9616547c52f833917e925a632a84a692bf257c199899c92bf257c19a8968946b297451a42b194760b1c1588e6a94773ac41568e7e94670b8c9f982ea86270c4c56e4a31998e2fb2514d5fb1819289665d8986943f2e8c2828a14943b030420649a9a25a1ac489849719352028c04f897093532ae404d89a893fb17fc4fe46f98bda1be24fdc0e7054527d63bb91d683f707ec13e4835906a38f211ac23504e520d67b1821d1e3d0ef6316846d017e4bca096d46d038100ee41a83bd025a00ec4fa86d90cf227ea50dd361124127ee3cd8f4c906b04b401d8835025a04d44fa83bd00463d3455585e523e61e6c22689fb2c4a56444398a0b9e920c324fdd453050127be3f18f4c93c347cca89827292d7028c04f896a92ff18b450943bd825a008c1de92bf0076594465487730c8217947a643bd825a00ec1de88358c523d321dec631025a00ec4f7897f04fa096c41a962d10e6358c74486231dae27ec13983bd0e860c34184919b052634121dec62313f609cc6b1802313c217948e48f49077a0c34234919a906b20d4505497f85521ddc65c8e8912fe09dc3bb89e100063d349208ce093c3000c8eb8ce092ff3a24001863112fe2a0404d8f951e523cec4f08e46942702fc1394a0b9d76411484e962d226a16749d1498992b6262419b897c940f2be41928b4293df00ec154812d13de4c1c01d812d080e27d431e82770eee008c63a8f4d075e4bb42f281a717aa165c2da89130dba3a3ca5e82e293f7358c0dc92170d420c324fac12d111527be1f486311d76411484e95fd226a27862ce94070b5a4bda49ccbbd14bd236646c833906422eda46cc93914a904b646c812d1f8518a6131882f04fa0d9c11d9357047104b646c812d0046278431489ef0c7a18fc280840707aa46c46d891e68c53098c314882e93df33ec109c2132195278646c893f9d0633ea49cc4fb13f1244603089aa89f70ce427d48fb9aae4f6a46cc12d0ee6008c01d86d90cea49fc95f86970d3206f450e8e8304fa46c432092bf0d2a19d40018da110964d8446d487187060da4518482f84c62d3a352c1c312261a923c0c0112ce11cee7a483088e1b09f414380b304e51b6e798893f20551ad69b0828089ff093c5c944f5990e35ba266cd1d080d0fae266911925ca412a18ad625050104de07382a6825b04b401d831509fe0fac98386b5026e29bc53885c3064628841b38a2d0db613d4539837722d11b6eb128da712ce277404d83751ee504de19c813702660c8447d8c6d178a17ec1b38c7117c6369c8b78e588d6b4c1c36d8339026e0c846368bc506ce2f8c3868c710bf63bfc10d8e7c87d704b427f882f07d637e227fc315025a00ec27f93070e7621c45378a7106461ad42e18a210f020d9c5168bcb1b4e37e41ba89dc90e304dc099891112711cee39d86db94de29c419186b50b8628843c082dd0db51e0684482191e011cee19c8321178a0d9c5f1870d18e20ddc6fc470d9b4e45bc6fc44ff825a13fc537831514e2170c8248df9049e3d8a36dd1e71f8513fe0968b6500761b6c27f89390e1a24e474186771bf2068412191f316bd13fe36d812d062a2f2c01d84ff1d051b6e01d86db05d51c363cd8b69048a2d7a36dc6db136e04b40118e83062a51f40ae80390f3628ec6ec83f70d6230547e18407051a1d4493146db825a3a0c18a803b09ff00e47e192a7051a1134a0a94ab0e7513ee1918a2089eb29bc2fd8a72899b44641f5d2dd0f010c9e63884ff18c90c56096803b0db219e418a8a7314be0c9c52284f514ce1a5c36d877507d628e2193c03b025a1b6433c831514e6101c46c8df926720e0c51c431580761b6433c812d0e1a0c9c90e83150bf61a5c27d86db0eea2ff41998870864f1c3491b86d9025a00ec19384cd11f63a0c16e8df907060ddc1c6929b2c9e3f241b08bcc899b1b6433c879b0c1a27bc49c89e112721b6433c879b099927be16e8df923960ddc95849e1826e04cc488c21b1cc523667418287116a46c2193c70d025a008c01d8e8311b20c9c47dcdb726f90c9e0968e83007600e46fc8327071a5054560828d0521236636c86750cf2184c306960f0bc611441db840700ae34748d88ed31bde4fba386c03b0db2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22a46f388a11e9e59644e08c8306ee2f7a6f3ce7f210a495c7984117822e4d8a65dd61d1cdd26f602882c90046369c65c82eb2c1e1d0c084845107fe2da48d2866709e1045e52f89bd022e2eea3cfce83124101469708349050e0e5c164802300a2144403f86a317361e7cb1187711a921c8c90883d5295a24bc5618b05089a40c23cfcb9b00a201fc970834905920ffc226951d08ca43cc9724051a5c20d24143839703aa1444028818f233e10349af4667a4c626dc3b88de680a31a8c09483970592113c2b28561136e4b9c71592630f3e3abcabf937500a2030458282690cce24846638cbb2b6d4b9e0ea8c3920124dcc15292b325cb24bc58252e1850e2e6c28892e100fe0b0c140924516094b861cb818f233e4bec0ea8da7197238ac444840d2c1e26dc140874504e6044c152801123ce08225cdc45105912a5e54b838d17354b76986818c979f0dec1b78389179d4b5e1cb86072c461dc486f52cf9fa244540b88f58a1e743cc28852b181be13c232dc0e30cb542ce8f385108cb7524c32d829e85934a9c164430b95260c2a708c5e52a424bb24abd5eb21650b268f98e1105d24ac4143833b136a0e5c9fa8de905020eac5fd80bf01ce255c1644b85970a070a965d4c312fd4ac61758e10a54b004c3f14fdd950238a441d4e119c223f7403f4adf94f20dd456f44a7aaea129c2568ac304d203a2708c6131bd22ef449782c3136a0d241a682f905f61dc41cb8281075618b405f8e1098cb179497694f913f65482075c2a3054203ac91e496d813e25b2138c27129f12a066328a8110752c1e5838b969fbb184c143877116ca3f74a3e8dfb27753d3e7a783a69fbb4a941a48fdca553287c5cb52a5981640240c78de90c260e6c7ee834d03aa30e40c392d90502055444491d905fe09ac4274fdd9322184a6c1c6b31939284e2c6869d2a450b26a04883b0c5a284c00c82088587360c6e082c305923eb2161c2c305823ee26c1cd831fba41341678faa8eaf1d0c3ab52a3861a28ca7c5c26b1d05370616282bf058e3fb24d4c9a9225134a66948dc12a063ec2787cf0f1f3212ec7c5529b806e03147768e7504223a1a159c2b31d094a161ea84e8a4bf3dc40648ecca42f485c94b8272a4b7005401c9588a2cf4a5c2034bf9a82a2fe41744c019fce415c168916686db0db46005257819227028e5c155012906d62c681b524b536462f08399239636441cd82fb119549269b3952e9907320c7bb4d299fca34a482a521d8cba03bc8c65191a3222e02818c469270e40c28c6c92d22ff357c3ed5159896a13048ac4ffd9ffa463425d917e9a6f34dc29d82010a5d403ea2b8159201d48661368202825b136c26c812ca3f70e648828e12a3c7075449d519b925a11aa8c8cba10902263a8b7c399053d45a662a941524252a6e012892d153544e62da930ea2333ccca2a505fa0be063a4a7c94f0541442e2828d86a213496480449bd937a3162879d37528d252b2877c1d50b1d27064dd89c90a8e2702550c10b1541437e6ef8d40a1b30b644a950bf8b52090283fd4d10695417e08980e10319410e9fd871b0ead40de7578780a06b49bc1a550338bd619fa2a6d2c123ba082a2a2c5450a9940c62338465017a5842807d25128ae16344244c1b89ae49924dac9b5183540260d981ab030d3f667158113236a038c1874fd585f20bec708ce1111ce070265dccbb059a3b4e780820f217d32ee16682b7843a084474842b39da60acc15b8cbb2012085c81b4fb59f6a4162499c28d12653ed682a86b120b92fbe23c8bee9b0f259c52c847914dd26d66c389b508e22712333c9650cce4d8a5adcb5b164d3d7e4e4847f18dd24b605c892c9e8f11ac05c883a8f27039c3c94dfb8e8637ea77bd0df28113b5e25384ab1e8e533256bc6190c2e2b5a769ce850566331a75dc75709d901be037829e9d6340dc80482171cd53abe0c28183038139a678d80c91cd1395e04a91b69c4b46c410391c88cb7196c9b34e1183820d6c96c4e07a36a0c3a6c2c6eb1b0937be0b78f9a9bbf1d34a434dd9a4be4832159c2b3059a3ac410e910a9b7703247904db78caa4942670d53b29952c1e6708b8a8a9b15345834d098e8634226d8c34b1b5747747e14659968a4f345884553a6aa55d41b0835f0cb252da2a2cb070a8a154c5644d5795f227e45a08b11023638726a8c1590a750db61b6854717bd300686c8c00921f243c1a54d47959e151c5644cc9a7ce332269ed1e3184534d63c0820293471bb44d1486d80c221b2684c74b0ea63502676d387040a474caee85b7036206cca3684f099c315145cf4cddaaea4d548d64c7598ea3aba664c20523a61d3c2494cc79cfe422410b9018997739fc15b8e6a996f3ed416790889953403c818906f20be1e148344c938d623cb2643d1cf1b6931fe1a0800498eb40d484282b322112af6565897708f22af23abc74b0ea61d5c6a04c658bc633723cac7950545310e9b091b112fd30ce19d800497f725fc8d8846c97f333246b74bbd977a2e2a5fad0571f5a05c47904bf1aaea43bc2564bd39ea6346c4974bbda3f62e8252ece35043e3cb251aca5d17e20ce451a4bb78432087c8404baf86ea0e345e94b999582026c4dd435d811e0d725c2c5ed06b234243c948af98fe22bc5d14b7fa8d600022e6c03d0b5a17325bec555150d2b865708b26955b) (q (ReplayFast.packedGroup 6 0xe49d48ffb04ea4f3c1a48be90a214f3e1cb803904ea38ac4218775067e1b249c593cda8fa20a29e2c03903ae0e5c3d64fc784ea4e1c7e3937b17ad3f1e1d681d7072e486c7e349ef93de222a9ddce371d0a2f5c12a87e31fe146fe19f80049aaf000c60483332aa52016199880497730e7c13e480593ba29cc516880525891b5e3b68d890c0e1b5a5d8c0032a8a000c3c5831d2b522ee45d84d438d2e350a5becb3d1aad2a065be8b348a3b01f401d449b88ca11ac0dc8a80882f176c28e849b237e105a15ec2bd28b1015626f8054a77315940c748a988a222a29d1c4d7165d368e27492b1115903c60d980f099773bac0628e48840b0bfc10244ff9b4613fc65d426f85fe09ba9c5cb8519c54e0603592472859303e4088c0f292a2ec29bec23d047217b4a42537b8bda08f29bcc1d3031a042408592a0a6ef4ddc9bc9404a6ef3f947b7817122b54dce0118cd127a236245fb49a38eda49b44d18bf69c47183c2f1806888c301ac230878e88f72e2c23d8ba084f7000c13d4a6594ca30ea5f3cbe707022ad2095c1d31c45015602a812aa68b18dc6b045a998161ea417ccc0b0b51032e17c80caa6432b0c09480cb81960702803c8d32c1e212226dc4db200d1be633186f903851dfe1d8803f0efd1506427856909b215028d4d1a918d14a869908eae9af3494c1394cdfa9f2337c3d446cd8d9a51246bc4fd3a54231b2473d345164d12ee7e991270976447229bc0910a6e239a3d2c08f11ce17b43d2536da4ca0b9a479d0cb1b1e085410d88f29a0b341462148a39146479a440c5990c6e22049f246a58e221c5c3524adf83c6015c0124a7d94fa2b7a9b4c275276e4bb28c7c2551cdd3b768c78edc8a6f14dc219511b84d6446a065c08f06ae032c96c4ccb8eae13c24fdc0e713f509be13781c296c738443cd49fb93f654b468d42b98572332ca704b4b95ca2d2c5b1935783e2241a521ca8b14854b06960827312fe55629a5c74b0e8251c269ccd39232d1bce9c59239047e1bcc29c534797862ee623a8bb8a68b58ec58f533181a602cc13e50ed84aa3cb285dc829105e4a626c7d0ed1b1e579a7aac5ff297d363e9a290ec9a73420410690ba933734e41fe83f32291137626e8d8f039a266a078c1b901e224b2524c1c714912c0e1b783891605091e1238f5485f7480c17d89529b1f137451c436986d20e0c58140cd833e03325afc23d253e363a52ac72114aa2d7a975d3311ee53bde30f890a923f48a448f4d8b8c06362c72b4ed79dae3bda649c3cf21712ff66498f3097df266c5f78bfca2df0e0c9754d1ba2de346a217c42f0a7548265b2920896db2db47424cada6c226d2092c75315860c3c0928caca6872d946a05339a1be1442998ce3f042e3cda994c45f111136fe1cb833b1b7d2a2e1c3838915153e6e7cd8e49043a3caa993c38717e91a863508140a61f2f5c5534a7d870e0dbc53e52f78022006c1e952f392ca199467a4b7d96fa2d12973c47317214b960de89bd00e14b8667b965102810c2e34c830aa3c32f7427c8a2c95934d949e0885c8a972b3c2a58ac8a1af09048f0808b21ad4ac60e185bb10b1380608993a9256109b61368e00a5af594498052259cb23fa410e8fac9a8f48946a352a3a156544482b5153a2c2454c25d8fe49987330c1755285ac5e575a8c7cbb71df2086c73c4d4b84e6352c65346858d0a33d26f3c55515790e668c78de721ee0e643315271811a227a92bcfad1f8a091478552239032167497b5219a2b6454c7b7914d020e3f928f6ca931c05287662a8a1d021d34ee0c7919f021234ea305d3f70c161b2c36288caa38b2e5c5d28547173d3dde01c90a092eb25d41614e5787363dda47ac8f51cad142e25a850aa31f4d2c1614d83842a360a884c0232211210e0708842a2570cbca1c51218c5651ba7c2c4431f09442e0279218a04b1a7c94242358eca595205bc0b7046909c62f48270a047079c8f64e058006381235ec3250d793dde3b792709caf1a648e2471f8abe1c7a6a7c50d1a9d35968118d628e8f1db43a34d49804635926a3cd4715812e6e72b8f7680a301441648b9b16ca0a041439025075a0eac22688a908d2442c2f2929f0f3643a46fd93b71a921c8c3738889118a463c62a808f250a07047e18e291a520cec582510b85020b24226846900a23d34879ccf522164d8a874d2fb031a0554444502580a200ec1438b9b204a0bac93b803500ee01249308da719724bec4db874325454096028803b08be0a1c5cd90e925523d348128888a1d300ec4a082c2970b0c6c5c24cf599ea26ea86dc8731555427e9769025a76e1e6a7c6c3d315353d3e95a86eb2692222272bd0db048a41726f3c2c3292643da677ca9314152fe68959121218e022484f43d387a6466a08bc3ff08c90146143811700a20b24011828108a210141ff83b7089a14449b090a10676379c4de8bf909e21d2c6fd853912422af44b28cef0a9e488a6f3c62925ae1e6a677c3a70c524372641c33921d10e9e7a79025074d29ee53d89ca937b06c40dc8e569153588ca8e4685957a15544b24667a59e05d40b98f0882a73c447cf84bb1f19045e14381d50a22014427982c90be6008c4de83110676114420283ff076e11344aa92fb031e467c8d2815325ba016433392b3003207bc27888890d0a37ec9b1892112ca33bc08b86652a1e) (ReplayFast.packedGroup 6 0x5894638837713e5068e30c85fb03450c2e18880b72c4a09d400192c90c52583c1728ad113c6363c2fd821b205208ac54742e5862201d405b8275273a01cc96485b726fe007c314839701a243bc55c893a84ff1b8c0e381490aaa1f0a0afc6e30ece4e6444988b90c761acc38340b7816e4c1a089c3910ae902de18880d1019e01cc001802316ca09f405b876d04fe2afc5d58e0f03d61a4c45d82e50e1a039c50382a6816f09f4185826702be325c03a8073019e0344011811302be0da45b28311016e009420680e705c102de03a807301a2008c089815f04fa0c2c1338369062202dc6938f3886d3008c1888bab0d323f642c7837f13e50c2e0af8113004609f45b28311019e000c386872b0c56174c6938b9511e5057e03980031f92057c104960f10510a5e7148cfd0a1a535a0afc02300063f2413e8b6506220344067807300ea17e40fe802502be377414b836929210a5e03a802300e6034406783110bf2009414b8d27022610141e0842323960c2c1448f4d100a43822bec33314bd0a5e03a802301a2033c1888b65000620a44db92d91b8a0c2a0afc075004601cc06880cf062217e4012827d00063f24b06815e8227008c18880d1019e01cc03a8b3d022617e40124113852e09f40398b6501a2583445d8b3d00063f24067811302bf057c2be835e9177008c188876d04fe44fc6e18baa86d304a445d8d0c8227008c00f8003052e3f2403a807301a2377458883691b92150c54081891572044a6eec3111e7137260018b1113f22d045a2924b039e37aa14bc075062203440678b3d0bf237249e58ddd0ca60a5c08982c315d93ce620286d89bbb008c13e807500e603440678b3d1f7644846abc597235602da13fc699219e3484339840304fd0b965b280d1019e01cc03a800303d619e43af870d0e7e009420682e49967355c07b493b85c60bac8508301254224ea55cc02305ba0c4403a8f391bba20a46598ab89e730c440688003177e49345e588289bbb09f4067800310e63ce433c860d105132ce03a81e300e603449cf80cf081a00940018629021e24ec8e5871d19651cfe7148b32840b1d2c3a1849304091b963ba833f1bb9169e32285a68aeb1b942ba873e8753019c0e7876b0b8a46741d4491d8eda2472653c88d135d28c67a39408931326241e044e99a1213a219ac0f514620cd4512488d8bc22232118c01f002608c46534a1b94360a027a5cf4b204123461ff892280030874468812f000143469728cfa9e9743441278f4a800347d400050adabc2547473391f6a1231794a7c80d303ae09f283bd09f0505404e2f1844d0c1d3fee34c90ce9fab0cfc13e4fc7867a172264cc0c926890c660678c9883ef16b4412877d0f1a1f4c43e81f703da0c647bd4f1d838626bc98d81908a1313cc2848fc29d3f04ac6efc1d300ea01cc2c74d79a4c613b2642c743190934e61a694d50695018e03189809a231bb4392446da58211b226dc4db038117a611f82390b1617a41ce84908eb71d4c3ad96232786572a676c51b1ce91b563b986d499530eac0e04c65a32e404c69c4b9b848a4322551cc65148f032c70848ed93da0d0a45fd2750032011c025888904e61d1465c48438366055c6bc47959faa1e52259d1810c6e12cc876478590960ee237fcaa3247a1bfa382c00300f90ea619983a88dab1b5432086930d2a3682356c11d09fa5302273cec706c911663709312876b178c30741098072075c1cb87050f5901361d6802300720e5c08483b50d5a0d0422c8183261a05540ac90ad009a145c3968d2f0ea622b222cc3b5004604240eb83970afe527c20283b5072e042401181d7031a00e49c481c104ea1ab419d939d075a04fc9e5854305be0b641a0803903ae0e5c8e1845921b2539ca45874b29ad1166001888b1052529464a92df2a7a4cb40e1872109ce11642599177049e23b47d044b384a2460222cc78508b212cc12a9180896741dc259908a88b3537462e8ca917b630ec5ab85fb08b2068a3c2d0911e4e3cb478e8f191e4612cc3c246ad82124d7a1dac039004604240eb8cd4821309d4011813f0072075c1cb801f0036103408480e501c6033c5f483491a22350c2868fc6827f0ed409f86ad0e0b467c03f46ada78a0ed63568b1f075a1c141da802304ea0b7c16c8341067604fc01c81d7072e144462a810f19da46dc20680e119be0e9c54080231bbe1c8a382c34119f60ed462a827513dd0ed609f8341076a42b428b43b583ae06340aa827519f627ba09fc03901e6075c18880030a863fec19d834105b209d401183b502124e242308cfb1086222c7a685f325da3844a4586df01a6016c5a28b43166a199409f88bf0e09210e1da80391ff604241a080232712210c28b413f8f6622ac09f950f0d1a27a2421c4052c8111865238b40876b0ed47fd82d90072043c07084611085291e3b38b4290872d149278a8706ea2c02230cffb076a1bec2b590d9148d0ed601c86ad1ff60aa419d834105be09d49e7802305b2075c1cb80c3108650548e98c55021e46dc06a840d019e2e6c66f8e6f20a63c84806901d076a00a401e846097370e5c0eb80cf19be13fc74f85a317353a7e0618e9f120d4f3e553851103ae0e5c061916120aa168c0878781081a080c8548e9f019e3b2a7fdcffb1a2209d471581bd13dd344601c93a923ba0d2468881129ff7))) (q (ReplayFast.packedGroup 6 0xeb41cb92290692080c1c8890b05d2165c07382370f250e4603a8073019e034405b8005072e09d41978379009a2c3a1bcc02325721cfc6728a0719c50d6e0118005075a0e5c63f833f1ea64f44369879519d64ae46728362865f06040c443218a5e12b20c4c0b7000a10149e583ad04ea01cc4148f4d031236cc9ce86d324520c82185c181016e001420293cb00460eb413a839700e601d40018591241e0b94ab1952d0caa13a47e1830b04763d32185c02319ca15ea172c0b7000a09d4001901305c9060605b800527960eb413a8397000604840c085910ca617ac327942f2ac648e44144181824202dc002827503020b9664a8828830301d41e080b70046033c9e5889f030204840028405075a09d4068800308a620a4172834119f6529410886370c520c16857824f1e810b961cb80030d0240cc2af833f0d8e5124a6b8b5e83030484202888a824302dc00293cb080a0eb413a839701a2033c03980032026558c2f5812103023d340c4c003202610149e5802300ea241c4ab90d083031e6c5b182db154504866d992c928e2124a05bc0b700060b940c08121080a4f2c6c991231eb640fc88f8211048a240c86185e50f360cc467d41218302048405b93cb2135060605b812103023cd4182900a83030f0c1728189024202dc06880cf00e601d400183e90616335c474835b065e3d744d988250f1a060412d8b6286b702dc1858f1f1e8a090c7ac430b87860b9405b80d1019e01cc03a800301860fa418581e50bca2d941979563080a47cc306843706620d6c1bc821120823864a19933286f344b489a845706d3299452c435b8786558c67d912908ae2cc2198ccff22f10cbe2f281e50126325491c9435004a4d8422780e90fe50c2e05b830b2036093c860430b816e092463442e5816e0faa13fc637209106269e580b701a2033c039807500060624197827f086e47cc97f427f8312048405b80d1019e01cc03a80c307d20b94185827f2282094c824427f819e034419780c304fe4494851912f1366115cb4a427f819e034419780c304fd0cbe0f393e301264cd213fc25304fd0c2e0f38f631eb6335c7b28f350c6e039c999802501263d72172c40505c90c16127909885cb062403a81e700e6033c06880b716ca039c012808f01261794090800307d21e6c8f988d32aea13a439f82ed1e9234842849135208a447c84e9129042236d48e789b28313048405b807507d20b941828189061623a20c4c3e900ea01cc05b812105ca0c1420280d11c6211442268bf9031233ec88f90c5213a0224894418983ce1b6491b8cff23da001c7468f3303121b5cab0430b861659e451e430b86160914846430b8422432489180892cf244b2182c4371c610c061618ba282434e7c0688073000604847e482630c525114599882f075e4b2418083050e82162ca1788b282430c2c0908405279648a42028320861701cc10485b7236204840f18075080a0c2c00f872d06433f0c7a6430b80ea01cc06780b703c6048410484050b6e16348d88003004a0b949fa8cfd283a2aaa172c0b72195092e8899137049643120cdd60f219504869cf80d1019e01cc03a81210b1a08242fc819b0cea24ea13fd04b1e3e40fc8208637261504860cd800300e6034405b960d00ea2efc13e8fc902424e7c067827f161e0b8417282932ad631a2172c0e7175a0a9c3a0835b157e2c3213fcbbf00063f240f180d1019e01cc03a92dd0b1e4e7c20681e3261a15fc93380948337000c03980b72c1a2efc7e48121273e02dc06880cf00ea1eb46ef837f18d104869cf876d227e1d2c5629471219502de18880b7177e04820afc15f150a29e20afc0f92a69048605b831101a2493413f8a7104fe29cc185832304fe28841858121071a0ddc05b80d1065e008c13f8397019e01cc03a815f19ca0d9c0e089cd236a38ac61c415f84fe28b2090c30b004609fc05b827506220344067807300ea057c0cd812105ca27ca0afc3af0e8233941b28363105a27ca090c323004602dc13a839706220344067807300ea000c0af8a0513be28bc511822b25de24f4090880714b61f9c1c88f5514a5057e3b080b704ea17ec2e1815f1402273c30c863b112a22846578a2a82bf027405b827502be280a0cdc32f000627fc50b819b14110c2e13f89f8833702740afc5fb0ece18641bb86e302be1aac0cd427f816e09fc19c832506420c2c580836715f10c8605b83112c4a09fc19c8b45064209fc19c8761004602dc13a80d100e601d40018a8716822b6496e854303450c8613f8339016e09d4188800302ce58942308a8116822b640d18b44861709fc19c833084ff12bc1b4830b016e0c44001962506422d1c5a483750bf61d8c13f8b3686430c4405b962518e2000c03a8073019e034418880b7072e09d418583692c4a008c19085750ec60de401181c7062217ec13f89390f860d3c1cb81210b811f0e2fd876302ce4d3c0d192d101462d522e0c34f072230fc49e8b588aeb0d3c5ae8c73178e0dd4977822b0242201c3f387ed1eaa186c61a8391189d0da6257836906422d0a1b4c369016d0e4663d83908243007c2e08121199a4dfc3a18dd88723009454d841d1526216a185c0b706162d0c6f2832106d32f141b38be2861702dc13a831100e6000c1858b4715b62a246d38b490ec6068c2a191e2861702dc6f2830b0622) (q (ReplayFast.packedGroup 6 0x9d42278073068600ea227c79b277e179494f844f2c4a075c13a8a46889f47cc0f2879b23de564413e93bf0bca0794133826314160c3c1a6876d235e1bb4444801f0eb10be60eb80d283e700142f2807104ea5282039c07309c2145a039c4e100e60be4131827504ce144c2f281e50afe113c0f9864b8eae14420f9c1f305c63e1a0f9c0712a0e14441ff81f28aff01c42f281e5069656445ec844f0b2d13863cd85130bca0794a14879b05f2098c133839d1c261b2437688890026347c88c407385f209d403984e104c62f243c98e8489c30be41ce826704c61e6c3c986ed09c2384c74144e185f209d43cd87931d8e34e41318e82889f242c288435782520d2a086c1e5021a0b8c1ab857e85f342442f280712941049e33392cf1ec205bc7eb40738bca07940e98127277e0be49eb823d25da53e4a3f81c10026006491f935b247638aca44829309c201ca17cc2f903a617949b842f98a26049c13a871b0c9601c40029102824f049c0e985e50c2626dcb0793710166074c0f280d3089e01c4234949f09ee145c2879461111238246a1803505f1049e0e981270bca4a7c069412780e24a942f2850f1126074c00c80b1024e42fa449c07100f5144e3c98512905b4efc6be865304ce3842289c5e503ca1e6c41685131126099c13a907e9127144c3cd882d24ba2d8a289c8930f3620b438b8711277e17940f28d7d0386350446285b50076239428948938f361c5c5da826704f920b633c81e50eda179438892e116c608f400f95651faa20aeb12827c900f369461848058e224b823f9c76d25c250a23f3d01300d1068e3b181a28f873cb481382492c6918be2ef862e8f2b2e6c824479380e24a0a3b0c761182d1e36afc800316811d8668c8c4c8e172d9494f826328a220bc13e808f05fa32a206bc0d7282200ba378c77505091b5e5698d3c8d5733d44b285471382311423c8c668cb70bc47fe45f1a46e33fc2f84657a8722e8a2fcc0850052032407e94a283ef08442ce81f68b8317047dc41f7808a07dc4d945eb847a09dc00245c19e2e093c7f6406f980224bc2b8856b089648044a7888300dd15ee01f93d3276115d61ed81968a5f16b491145098192195a1e5c98f08ee2e4207ec81b0efa00fc22b80fd079513a68db8cca895f4e446d04495a52e0c221c8cbef070625921bcc7430e961d4c78e424b84964982183c28704fa188c139424b806a05e403880770092011c1258eaf28fa0de2125c03502f201c403b804924ee215c183804708be4a9c97a93a700460e448ff824b0c7e18f4302860916ca356c6aa424b9bc2008c22995d90a3e1cb495f93091f8621cc910946704950e4601a817900e201dc0238049119a4a9c97a940b0722114c14380231972369c59d81d512aa1d1433d81c1233616446a9439180e20a1c14092fb117d0de6385940a86bf085c8e0939486b72e84001898e86173cb41288f7285cb247c93242bba4a6061a14bcbcf16e20ddc1c18b6a846f055c32d835e83031194138846682473b0c15d8ea88243000c71140e785fe081413a834a819f4cec38640b797fa3ca2044c607267101d6108830480e72a84587407180ea125405b8005080a4f2c01183ad04ea0e5c067807300ea0fa40738089024206041018349046e01c434b8197123e1cb40d881230da619446a283c11b46493ca9e8296846f02dc002827500e610149e583e900ea039c044812103020e5c06880cf06f220a48e180b7000a10149e583e900ea01cc07380890242060400183ad04ea0e5c06880cf06f220a4809956313f6080c6b6802323c60e9c11b95e11d1a351a11bc907251229f459c8a8d289e06261c3829083030cfc9914121800a4f2c1d68275072e0344067800311160484b06832f16c63d32090c0032026558c808879b16c6291c4fd4089816e00149e582e504ea01cc619820301ce10141cb80d1019e01d41f480892022222c0908378811302dc002834127960604172827500e630cc10180e701860fa47e18089031240348279051266635b431b812120b5022605b800527960604172827500e630cc10180e701860fa478c8f231e4a02249998f1b0c6e04847974189816e001420283411f86132c9e582e504ea01cc619820301ce008c1d6839700ea0fa41248255031204848339071202e47f422b8085103e20ac20884130a321754684823b09d2535caba86f1285d048605b800504ea01cc619820300460eb41cb8003024106262658023203e241c7a589bd23fa115c0428a57103e17544158412830302dc002827500e630cc101834101ce101401183ad072e000c796907b20b23f0c1248255204e421c090c79b0bca040c86f40e7819e02dc00282371866039c0118275072e0344039807500060604090818906f21e6c84f85e5208508de11b80e7016e00141d68275072e0344067800306160cbc0c08b6303110cbe33187948617039c185423781ce02dc0028405279608dc19f92291f8645741278f94846f08dc07380b7080a0d247a9830b8242060211bc0e70206060683a838481cf02dc0028405279609d406880cf00e601d40c0830b065e0d6c11b922901ce0d24101810311160c141088cfa860b0c1412982511e6d08de0028275072e034406780031f860de461980cb16c6222a073c18100ea01cc06780d1016e001413a840506160cbc1ad93cb0046) (ReplayFast.packedGroup 6 0x495c4168fdf1b3217e431890131fc1113e2228735089e2a72416cb651fd227347de8d610c624d2c3cd882d0e2e244c46249cd8bca008ca2885b9114a023c2cb910514fd20ae41582809397272c4e6905d04a645b24e6c24f04aa422a4e5cf3128823e92219cb6508650aae15f82ab05823ea2066c1c902861ef43df87b30f42033409d496f80e256421afc5ad06bd258e17c8c2292af297c4e5810113cd169e3e788910b4d15de2258576929f012c6fe807124e924f67ea8202925b1434203492b8ee64a3248dc92d08cd226e3ab921282e705cc7f58f1502ea400a3afc1711df51af601e875f0d621af23d4c0050756276a3afc3fd12351af692386bc80cb1e9c032806712c51af610b8c9c8cb749b425241738cb605cc0b78f9c8cb73dd40b891648c8f191c0b981711ee5191e6f79162830f07540c342f18cb60bc426184b9230518be65682808b5301c403b4509984e25ba230c3fb0a110e5e1fa803f27010df61d5921b01110bf67858fe90a123ef217ac3ab24360422145c701097a3172137d239192a254c7f1420fa856254c91c412b9a0a0a02084c06f011204243c9929882130e5c0eb8275075a008c0848003025620bc9bd826e82d71404744413f85fa474a095c013003e527c66a406f821204fc1d6827503ae0e5c095879302d62bb406981b3015e4a7c1388ce328fe4dec63c8a8115164744037416b8f260eb4145812b04ea042464a813f0112075c1cb8341067633ec06981b3037202bca3f938b0f52114c107856b14d2144209cd0090b5104ae0958109072e09d40eb879301a63b1c057929f19c6512416d931a825702241d682750e42339c99681099052022613a81d70006030c09c812b0112583c317879301a6553c65a408980e605ac3c98ec7247a04249dc812b0272022453e84ff2c6a09ee1fd8b1e82571e4c03981d70006034c095960f12762f5a095c16b06fa0bd46ff8109025604e4044922504f62e021bec07304ea4e1c5eb42f585ea33cc83242f580e63b1c91e8109025604e40018d1706ea2f420b5c003027211ba084c109254d04e609c816b02130224a3e810882d7075c0388ec700e609d4001839705e904e6038812b03ae3b1c0398023075a09d4001839705ea02240b5833f08c21634b07923d01d60df459a8a7d0272057c92b446180e2034c05880030c5e118436488cb1b7111862038db919a6232a17ad3f501ee45cc5eb416b8112075c1d68275072e11441a4807101a601cc0b5807101a602c42038f4d076e4e1c5368fc282d701cc1d3834900e204ac76380230006191c0b590071ef105ae01180030c8e0ffc8039033295a24ba044c07300460eb413a81d7072e0d0419d875f08a20bd40c783a70f26034c76380a7015e474c0b5810319f62a0404489ee82d71e4c27f809d000611848028d170f1655c458f81c7268e0fec1c9811b0d7a05acb1a475f827e0bd619d807304ea075c1cb879305e90df603882f59d8e474c5eb428b800603da130ce35231e39f2107c88b00e63d3209cc9eb13ce27944f489cb04560a2c0808fc0822b0454552837d027107c630c82608273000c5f08bbf179a4f7c40887b3145a2c0419981f100763acc09c8067023a2f442868bdc83e3000c5f08071222e17145e84139866613cc17a8d68822b2a941be811503e22dbc0028a2d038e2f3410781391f5a0bd607d8bda827328b419e8ba902360014580831100062f845e695af10221ecc0798e1d027213cc0338bd105ea07bc74242f5a63e4032107ca2d16de0cf45d4811b1602071c188800317c256bc40887fd0f6624ac64d893d01e604e4033821d041e2f449c282f517ba1ce43af889b0bf62f9249ecb0117b603ec91241f196020aa45168aa501f20df40f4807f1f5904561be8341067e2dbc58081e9145a2a945b780f916022ea413a8b5103e240347d6811504050df6552838717922efc1a08b6e85af03e41be82d68bf300fc2fc43f18b560fc42e7469d8b2e484446587248aef0f04009801523c90a76223829c89471644251450b80e647e2236c5771c2d00860108d56817f02fc23643d38d3a55ca00ec01d07a50fce1f9850a9277013c624426d809e09b249cc0712c8124ce038922e920f179494f4073800601ca479c02303de34b43b7917a8fab0aa45e944a791aa1f521cec39d28b50e6e1cd84a691a7075487445df8bbe36422cfc59f22d122fe0f18d369177078c71248b98b6e24ca298c5311a4922ce0f28b4e912b008c58c44a38b2a128a1e9c01107a5224e01192dc8eb30cb487f470383ce4872333c76f14ed15fe0618ae08a27321c716438b8b2e107c1c5444f8e3a3f9a219cb33047910b6219927108590be63818c5883e707cc89183ef1d7d07ce1f683fb1d69054e0a981f30b8212e47c841f3896e130c786410d896e397a068c28700e701cc28982f903e61b643cd8071277e47ccb12949f09ee0344444923f089e043419582c325f907ce0f982f8889f01c49df8005293e13dc06882eb021a222217cc44f0bca33c48f980730a2607943cd81030afe4dcc33387150e36472417c834a8ccf1e6c2898dfb0cce023c9c791f30f36144c6fd866701263d3c03993730afe4da40478d39089e007c1548c5517e236c45e492188ccf01cc289879b23e64dcc2bf844f0fc6222413a8fcb069515fe039803a89c30e046ba444fa122)))) (q (q (ReplayFast.packedGroup 6 0x31741c18333128e252c18f8071071e0e7c001825901420a3c04b929704c6101c27992c7027a340c06b8ce92bc20874523903c81af15e41e2845b01ae0692147c0b304e601cc7f842598996096412b821d04524b1c38684f322cd077603884690c5a10240ee8cbd1581077652f83331bee2054419880b18ba17ec0b392bd18a623e469e8c23014611220b4c09d03ba05a43b68b51044e11d43b58071071e0a3c5ab8a5f1582314405983331bee0e0408e8811101a203c3fb87fd0fca0b5c0f591b917764e1434881ef04e608a403982f9091a308a17cc2f91876185c43b86df1b390b5e52f8333073e2e5c0f482d71a06198427988ed00750be69b08469188634141e8841b00e61bb43a3428f82d21aec5a8822700e20e7c286869719a22d7c5ab4223948e101a0fcc1d300e24cc20eec1d316a2089c038839f266105a65a8822700e20e7c3a48b51073e2674001822708ea0c7c7c18813112e204445586fb0ed601c40b48c5b0b860a3c0ee84f300760d2cb1e8a5f158230ec1c086170c7617cc39384f30076348c17e81311d9d07765a8800308ea1bec1cf899d063e3e0c40888ab1026225c62d85c30fba1dacac286c1291a2b0439c86870d1218ec2fb85f514be252c0ee88750f921f5c44e867103d233140fc822283bb076c0ee8222851f170c1cf899d063e1dac94085112b0a1b0401d87390d161a1c344834d0c76250c4a282a90bee17d42c4416996a20e7c113847500e23b1c13e8c5b0a860e7c4ce8003063e3e0c4068803102a202c40888ab00e215f4265924514be0be461185c51582157c1c0816909e600ec6298db11a721224a808bda82d3170c3b595850d825234404878718a61ccc5dd8b9702d21494a6a828f06a62f6a2bec5c30af917162a1876b00060be46118ac10abe0e04988814b18a515f694086c10d16314223ac00318b10ea601284a11a7d089e0018c5916a20c7c2be8226863f073c52f422794be30345a895af102222ac3ee87b300ce17141d484750d5a089c0f78b57187631440f4897f01662e5c0399361063e31749e58b62863f25fc4228469247217bc94986ed063e1d1c62d4b638b8a17ec77f4b5f8ce646ac33c803b0d8e29341a184910dda07f45b64b5da11e28b218fca5f181a0c7c5dd4b59997a02225aad2b51a8d2d465f9827516ad2d3e05a807101a52d26a1b803f1ae109be13788288d3b4c0c2dd869c967344c42fc912685e32ce41788ff90b812d1e8e48d1a8ebf39943af8e4c86a705241a9410da46617040868e6096730bc47fe85c1096e3fda474cb3911d108365a3820d043642f259ccb39041a086c79f4b47a10e085480b4b399e5a085478c42119e0e3c141088f12827f2d9409f469d96ca1a723d4cb650f5104de5b2813686f32d941bc4b0f96ca2c3a39fcb650e7d0cc65b2833093132d944c44b3796ca3c7218ccb6506312cce5b28ca682732d9409c4a3b96ca28ea58ccb6526f1126e5b2849a93472d944d140cb96ca032a197cb65065d2c365b2932095b72d9466f454196ca1502352cb650d491be65b286f88d9b2d943664ad596ca446a569cb6522e5182e5b2860a943b2d9450e4ad196ca4ac255fcb6517092ae65b28fdc954b2d9486b412d96ca04b22b9cb650ae52a8e5b28db695432d9481b4a9396ca410a547cb651d5d1f565b287d48a632d942984a8d96ca437a4b4cb6512d1199e5b2866691672d944594a8b96ca489a544cb651a492a165b2945e94ff2d949a54a7d96ca51222f3cb650bcd29e65b293fa94ef2d949d24a6d96ca44fa534cb65294d299e5b2917894cb2d946aa4a5b96ca2b5252bcb6524f5294e5b29106949b2d947334a4796ca384a51ecb6523a528be5b28d7c945b2d946c04a2b96ca327a514cb651b95288e5b28e0494432d945ca41a196ca068238fcb650e3d002e5b2800a92272d9448949b196ca26c24d7cb65135d232e5b288ca915b2d94456484f96ca213a3e3cb650f8d1eb65b287ac8ebb2d943ae465596ca195224ccb650931198e5b28d6a8a072d9433140e996ca03a2262cb65098912a65b284a889232d94248440d96ca10320e1cb65038507065b281c089fb09ac5d342d394520b4c28184fd18a10b4e1698a66942f2d9481d4a0f96ca44ca45dcd671175282666d82451d31136e5b284da940f026c0a9437186e20bf2502c3af0d9e1c9a501cb1f130e12045a04a01800632ca060cb6527d203043d649ffa34220da237c46f0006236a4fdc26716c527ae0e394c893d32d940d9826519bd279e9558ef493cb0eac1a649cf939e278e03f82fc93bf19dc2cb49db8cc2339a4eac16700fe273c45386830b81273e0b389cf149a275450749cf81f203ec5c449cd96ca2dca488cb6521591cd69b0827c83034d8464a8180889f244459342fd85fa3fac78582531f590bf64e682fd1cb21cd4038844f080211447f3818f143618f44948a80939b0bf472c873500e23eb47f482111f7a20b6025803700ed1cd639a8f0b1f5a01cc1228fc48e6b0bf403e8e58889f0bf46de8e5885fb3c2c7d69257089e17047f483fb005220b421b873523e63254318826305f920b60398907089e17040648fe907f608744168fe10bf23f7c4e691f30f361144b118fe70fb6495467a83ff097a3f924e6cfe907f600a4318848305f920b6039844d1301113e0648fe907f608742ce8029089e) (q (ReplayFast.packedGroup 6 0x4ca447c4927889a11443028d4715024ad4ab5863f0c7a3a140da93cb0b2e12bc597874b2999002682b90ab22c63dc4766925f0062002247cd56b0c7e18f42288023060e23e447fcd47074d23e60d9844d08a206d429f874b095e10041ff8e8521a523d64b4865516110df6038837c91db33d4282936286b30d6411f48c9a80250da456c46920ed20b6001882c913b1c5c0e1487b80e6117ca2848799f563c241278fd0903f471c22b88ff103d07761fd81dc90ef0aa403f892e8e8f1d1c6e08a3e8e8f39b48ed8e508e671ccc3a389d28b6b1134809888d136112568f383e70b6a125243ac59b11912126288803a908f4a1459e47b186221ec40c188131a92369c420cffb175520ce08e94d890271ec418881831ff6369c143828d16791eee01194288f6b18f49c944b1a60612c46fd47b18622369c98347a18e261c640e141fb802200640fd92da84bf0524115825e8d43188c3b784a50d42395a0bbc7b10f6a1eec3d08176900301c401d47f7ad0e09f4623846907a2383454e47d7919618423e4d651109d1f162fd916e8f0f42948a14215842a40623a6c57d0eea440a1e6c3cd14f51d1e07d810114191cce07d80ff15291c9e8758f9f048a421235ec2170d791aee92282808a7b4a5c02b83a8822314f40888b5310b1057e0af89568a9f393471a82511c7d14d60118a9a8a63211c298419d806606721e4c3c912ed14c62988a89115a212426c8534879320044e4419d9a621f443d587cb10820b441e4819d0a9e477a2fcc3ef0bf10f2e1e58b808d5b1bb41b08267038517a633991ab235d0ef6aba892683cf0ef414040cb85b6032c5c140eb85b6194c0f383ab04ea03ac19f867e81d70b6c329948101d60d2453e843283cf0b6c1a682db0ca61b1c3b681e70d5a0bdc13e832901661d5413986ed2ab617a2356c2a301d6007c55f4319863200ea348c49324191a2613282388d0f13cc6d543478306194c92e867f1b4e0d1c149867190e60faa1a3c1830ca60d1c3b7867103ce49fc92e85650d0e0a9c3b7871303861a8c2b281830782144401b803a8d0f00541e046719a2225cc0c74347830649744c842838e3a1c5c38884b1038626c4a89818f068e194c4b9832925f648fc14143478d0e1c4425889b105021c4438b84b1038626c44fd935b0e3a467c8d28183065209ac316867723b20d1c0ea8349075d0d1e1a38a1923522c12258c4b10ce21c74343919f0ea60ed43ed89b48ce3060c38e818f0046181c3ab851123de19c43a9871715160b7c6d390da8d0f1c748cf818f127205e22bcc70d0af209f2338c183004619c430387571f8519c638e8424896319343a980230c06199c3ab842d8046180c30487110e3a060c288842d004652ac5928ed70356227a216c003085a365442588da8307060c38880230962180cb2889b08963060c01187110e3a1db425881c31b121092258c1830e3a19cc33c83290502074ca8984b127710f6e011927e874b0f0400a93fc8653096c35d91aa830f099ca9e41838ce619e43b6802303061bb498281870d9e1b1459b8b1d23560c6c1408e2b03a604e20c3c18326b619e498286ed030e001c715831b235d061e0c1867302ae1bb4011818728fe0ca452691ab24fe0a0a194c18302ae061c98280231a420ca4b28418383060f6c3398da7004653c20c1c3a507b6060c9dc906b00750e961ed876d0cf219cc6d38183031e1c4c01183a5166d06160ff827c8307008c0c186791c5617a4414418392e619e434b93030d32060c0c293e90f8e06e44f488288bef0d0c0fe870c87b70f6c367888a8b63063c258c03920bd0f6e3b6920b004619e41ed8b750b621c4c90885f70ce200141a181fd037a1b3c0118b5f1fe2437474284b104aa094479346718dd207549b888288bef16c437483db04fa07542ac8aa5105116c61ed80230ce62934b3491ab24fe09f43b6855918be06f4140953d0d0e04221edc6cf0d8e1db490580230ce619e4a6b8671068646c41ed874d2cd246ac93f95090b6217dc140806f0d0f01c487343db8d9e19cc3b6920b0d8e535c33c80230ce20d0c0e184912c8a0f6c0848687252220a2343c27724a919c6a6b8129275647748d595750386359c187409d813a4812315c09d2679189e04e8878834b02740d24625813a1f1230bc09d10f517de53e87468beb408c9a845c5945608222c4c8db0c1249522bec0510a2d15e656a834a892f13cc36c8500891b305c55a8555181911d632789b088e31dcc36388cb0d9e008c339927f14cd116e74284498706373a1e2c27d22420d0a1a9c2f718bd0c7e197892e851b1e4c14642d785ae4cc217cc6131bd219e451942d784ea3b1c51e428f9632061a146c1d30e92034c05880af0622369c13a80031d0624eca22960f042503f6042843d01f9096617e915922a5089eaec91f083bb115c5a441698c4a141a09eca5f092e2b0206bcb3516a20e7c35d822700e211d43b5816916ae297c62e80b3066637dc1c185fb1022205440788130f661fdc3fe87e5112e077461d861708e256646e88c2318b624e406b8c510a1a24b434b803b07aa0edc2cf813d051e0a3490a91b1067a2e5c6a2892e827b14343138f531fb604a46a740d7816624e45608a5f06660c7c038839f023a035c3a2862b0c4e0b5c47a8bbb1fb64e142798217258d035e52f811d099602cc49c8ac11876) (ReplayFast.packedGroup 6 0x117c3d493971a5e52dc153403380e20fa48ae9055006601dc0258f03215214bc31880511f2d03669418401080a00dc06c9475123e0b947e1925d04b234a45cb40d9a50601c44a08037250601c401180d92636064403b949d0691036617e80372506101420080710b5224bc7da92a90066458487e80d900ee0d2402582ed1e0650822d4cba3125e0b9412c8c5a8603376c36c83008b4f2af407d8d868b273db48ab825320a515a62d38d30855f0bf43ec82c5055e40ba278c385095f12bc6809086895f0944876449787fa1af2201c3fd19390f6601c8856879b0b1c35994c480f716a403d4331a49a06ac3b8802304e60a04316833100a21c4451783cd29a24d0c3529360879b17942f190310e550cc614082730ee20cc42f285e3255a2fea198c2810ee2008c40287710046378a139c3d902ca49340d48089004606ac14089e10c0e282c1988771092e1c4497082730ea60ca4328867706262aac28884f108063e2c49042738ee249340d5828113c2181c24b871100464b840d48a0b0592069c6d382732686212422f8889249e001c2888aab26ee0f3224bc023092d0f660449254866302240b28771249a06a40d584f305021474279802313c2181c19880510e220f649a18fc287b313cc1948fc30ca23aea1d1c5930c1d059604483a302ca181c4da43a387460a020b2c9b5050209ac13181e30ee20f642cb92110a06283c00c801b095e0eac391928902ca28aa257c771050209ac1ec82c90e450f6624c81a081130224b1243a38ee216cc2db830709264fd413a826924aa01441db8ac52c860eac58287ad063d05962af856502c90db6367867a860f1c4444e4009860e15a41d1836d0c7a0f6420380870e9600221ecc569254e0c1c1d1836d0c7e18141ec8023274e0014907845f04ee3f0c4f7436d936e583ca8e860d2bc2021c2038005075a1bf44a04087948e1442004c569254e0f641838039153a008c004807f275251d471593e91aa249d41b68605052e417c0ea8086852f18fc31e945114ea08fa043c087052e0e9c8e289c11eae032427f40098ad24a9c1ec8307001212bc9048c1900a112be01c8a9d1b2a12bc13e88f504d2076458744af8f0209dc1d58a1c80130e8c2b483d9060e2a74011900f00120db470a84071f86001422f827713dd0db690483ad050d0026004951d2bc2291c0284009880a2a746a8802307d218c431e863f11ca250c1a084af105e29d41b690dd0cb200221b6c70f1d0a4aec1b68af4895f35441d384ff138212bc030870f966a2d142a38b3e895f297c535854714e50e8e2b492a707b20c1c01c80230746181431e863f1aee1d5c9a18e0105b21184665875d24c650546d084af21b22554452827d245a0d2a230c1a90372469458743a387b200e454e80230f3626f40ad8050860f15a49538039153a008c1ff83d9060e1d441ea83a31aee1a5c3cd89b7137a35e21d1c3a30c7e1de21d1c3d90072008c1d1860500a10e8e30687570b2e18f432a84a309da469462a4307a54e0f641ff84010072008c1f4871b0c62181431f83070906483c94f83d91f863a2423082d907462a0446991a5206911864f287ac87b30b7c510409981320324230824f1ced0e8e63a8f9320f2462477890b5005214ba183c71b0c7a15a4953863f154618141ff840100720e8c1ff8a9d0046347413e88f5060e4964510870f06990e8e011827707460eac39983d107b2224c50e47338b2e1264907930f1e991c6e2b483ff153a1e6c4db960f0c1a494468e94b505011bf663f8dbe8ad3008c038800302ba1bf4763837d00e607e480388fe8ac7416480e904f20a2207c7374541825e21d2118c01f04620a921ccc63d1cad0b2630482c90e3a0e642a0874d0a39150630486070592008c38d871d092f378c02843998c120a1c164c71b0e3a0be4881871d0db20b242f182f90c0e1644011806908dd0b26068962500460e64b1280d10e3a0b221cccf4910e50be6400962501a2008c38e82f90c0e50a42888a9310810be6038800301a2204c011871b0ad24fd480995131d8e21742a08988859329e4420416f8e662aca068c45102de1c740688497155505be38e80d10db2255c40082c881a303447ac895723e63c7c1218f4481a31c6c38e80d12cc6145c38e89570e360344b31816f059201c476390132a2615020b7c71d0e360344b31816f220651f474f416f92ae1c742be40d182de369c288895701a21c742e98ffb0732255c98282f88733158c4ab871b0e3a0e645c5809f131e074c55c8351053505be38e85111ff6174c4ab871b12da0e6403f887912e605bc54c4973a3e631a24b6d47d153d25764b68aba92af255c30180230e2a26c43ab8b150a21255e555860300461c544d88757162a3f0a3d3c9471369048e014859907f63262032c1231cd9018e3d3806500c627c24a5c95d2cc1251e809951308c92106420832a928b0a748c940ed81da53fa4a1d37528ed0c7e154831f058524ee77484571dbd24e65128d9516b51de61d68778926b0b2c16685c0814b032422280a4925b51741a64927855224d247cc88309c6480a230d161215245747b784611d9523d631e863f0046249c22886050c624eb412d88f911ea24b400290dd1b2d24b61f492a3001242ac8aa93cb080a451ca77915a91f3113422886050c62008c1f492b5036a55ac2cb80091dee))) (q (ReplayFast.packedGroup 6 0x26405b80230c7e18f444792a71d062cac13086031b162a3457b829709321c742168abb024e0c944f8429785860bac5724261911e039c03c8003013202dc54e826081cf01e40018099016e18fc31e8297111e4a9c0738a9d198629946ca88a705862e1c4c6893b06ab03247c440e78782005403c8003004618fc31e80e70e2a1bb437586e70e2210944938a3b05d62aec4c68a0717110a5e03c800301321e1405bc4631c5e00ea04cc079004618fc14b80990b724e1c8d8888d15a902661dc829708c601e40018e2f07d218c4011863f0c7a0d543018667151a4f6c74489811656026405b8e471ede3e5479d8f99005a0b342974355852e01e40018e2f1ca62f5c59342978f0a01e431f863d0782004400982971b6651444d888cb1452184421286eb068b15141d3429780f20ee4011863f0c7a0a5c2f18a9d151a144214bc3c10026223c03c8003004624e45eb85e50c960a5a130cd9500063a0c51242579b7a00ea073c63f0c7a180c9ec8a0e80f3008c3098de900f21f9c044827d04b641ac99881d31576554c6048381254e035c07d82fc8177039c5344079a0260a042348b1305020a1c309901308d205948f98bd70c260a1c140901308d205944f080bb274e01e49e5884a846b153c1308253049e3b42115c63106b62e2c04f85f30c7a18fc1aa8b7903a20d145d282350706203c9b587e5173e095c11492e706ee2d34115852716de1194903888311f249921bbc63106b62e2c1a292e7153a11a21a2c355171618c41ad891704fa0d1437686eb242211cc5c88d0503fa4b2a1a2cb8b0c7a18fc1aa860304fa2bb4318835b16f2074404f89170d4246149a18b670cae2e8c1a28b9d282e20443fe938503de23a21aac27706aa2e949fc940f118a0dda1aac63106b609dc5a68b8b013e17cc2ef86ed0dd61c545b78b9f04560d541ba84251531177e13b8b4d122e18f431f86030bbe2bb48e48b6718be4d5a2efd2ed0fc63844376801f168d0dde576863f0c620d6c5c5809f0df62d3430888cb0cbe177c1028b6f04560ddc492465f95da18c41ad8de1142a2a64030838d006638fa293c4090c620d6c5c5809f0be602a40e8872f0a4e2dbc9aa8b9e8c8f51f400445518aae154469e462d83b20702307c69528f5180691087811a7d164e3b68d890385163e03f818318f11416011889e89df01f40848004896b0dfc01943e588020f92235c65307b5119e00195e287e3000caf18c7f0782008c3b98e0b0c0a288490743e380260064715858e870b0f046a280132aa250f212fc7e91006097a1b4d6110c810d661f1850d07cd0c0634c92da85eb12746ca88da85b317b41ac415b8eca1804384410982b609d40848c95016a06dca4f82f484874e1caee846a82b70bd40ad810882d358d43e18243049e3d420adc037105213dca4f8023000600948098d4c81b311bc06c849c8267119448d80e30cbd036600195f480670364076967b250658cc0198401080a0fa401b8133129e59ec1f4815b1ee63c847ac8f691ed63cdc2ce89b3239a32820adc4612cf60fa40b491492c6a453c22b818114b20da461d84f902b631020b4c9f3254e10dcb3d8169207a413c6b9900d1ada1adc289818118960bb417786d9000e40ba0b4d67b0b3a00c40b4910d221e31a484c8457136606043be8a59187621f428283f082d359ec35b81691ef6582c43e82a9055a1df4a3a90f9136643ea0b4d0a7079a531485882ad07b2425a099caab228a45747b7914d20aa00c44a781f7215103b61c280ed01b200cc9418401080a01c441483eb0d6e04cc28f92bf1686253c4f941339436209c4f940eda5061014ae040d985fa00cc9418401080a01c401b802301b20c041e0816901da157c8e1926708ce04cc2c982d90ca619fcae084b519ea4e4c49442d9a50600dc07691c3080a00cc18080d9078205a42af81330b260bf417082af172e12d444541338d8655d417040eda50610142008033006e0c0406c816900460b6407684672026572c0994467a172119c328865301e103b601b928300660364202830105b203b2180c2eb06010b661e0931502d3330c34140d980664a0c2008405006e008c67f83c101b205a4226846501da18146ad4169a50600cc20280d9006e33fcb41802301da04ce97b807a81db063c17e8071157a4b3c5fa86470436248206cc2fd25061004202803319fe00dc933846523865a0c03883eb111604cc6c34033a50610140198c7f237e10040388037004601dc466845f0f5200144a080490096069c1d682fd02b60b640b484ef01b203b4809891a89df0bf413b89ef037a4a8c25f8b97158207a49934169875a008c8e180ed02d209dc2de8c790ad62544552959a81db0bf453080ed037a45dc08c86370faa5594a7042d9834e055c0c7829f23860b6407681bd185e45dc08c863705710b6613b81392b35036606c80ed9e06286a06cc1bd254612fc67a403385b233ec16c803301b24a0c200840500e200dc2d980190036012402580470f523f0c27584ef272e4abc25680ed0a561e0495182fd05d212fc1e093c119ea225498145b3806e01ea2d4c47918c10b6606c9283080a00dc16c8f0305cb012c03d42d9a50610141f482a90802457482a8071006e01ec02590a9143618c429780311edd00ce06c82d905fa0b6c61982a9250610042028037004600cc7e18071119a) (q (ReplayFast.packedGroup 6 0x6ec2a98d6f076e50541748a9118d106ee288802302430ffc067860712de332a06bc0bb05f21444067860700461d5c265807100e6000c53f8717060e1c5403f867f0ca2194c91a8a9123ce0bf450c9115222e3acc88890f1218200ac25c80db03c2035c12d822d29760ec488640cf819e02ec03880730006184c9fa8de907460be41418ec703760d1208ac50d0db1033e00183a3000637a409080bb019e4a9c17540cf8006184c05d8de900e60a6c4ba82c3260a01fa05dc37d022a114438780bb2c461c8408a8437004601c41f4807300063b1c13e870d247a033c9088d670b4a07f42fb834b0552404c353816909fe42545e48562819f000c38780bb2c4601cc386827d022a181c01187210b2624b41a580cf03fa165c1e983b728290456387872300e602ec390872f022a46e495380ce822b0c441a69555283e01fc2a192491522098417e89d10742045440a87c119562b0454c80ff13b91cbe00193f500464844387472380064fd4011870f06860d2c908870f000637a405d8073283e492492d83c0819f000c067472180e20df43a440cf9b36033a38dc0712b491c3e038870f16b207e2387c71b0e1e01cc1d3471b8ad6000c30991eb00e2152e001901308a2152a387c0030c2647ac03885431a8e404c2a5cec7200d0ed662b854a81771c3c388871d0e2e01c403980030176101c4899013076a1d6c52683510e410ed6011860719ee277c1be834c81771c3c01180eb0e221c5c36783b50176181c0d087150ca20d341a4851104ea2fa205dc00301750ed6367870f00461c74388871700e201cc001871b0eb637a41da80690e4302242bc471b8d9e008c07587110e2e181c38a83492b2249ba38ac1eb26861442387c00300461c3cb0789b714b619ea387c00312211c2e7e18aaa87bf0f7c1f0858d197d086652e821b0432392a185c30b1f410e16071935e86ef25741bb83848e13404c23288a92a251bf600f801303ae01c466a45518aa21b5a378ced3198d1ba607d8a50819b018406646d5886e4a9c2a1818f15fd1b36466845f006e012c012417fa58a05fc95e406f83ae01ba313c8ab0c4d089e0c182268d7b2ddca1544b18962060c66846ad95ba07a41e546a584d24e1a350cf6716723b0a34dd00f1aa11a56af884a48d1320fc7be466783f64dfa32fc7b50949163e3b692e0896f163c98d437d86fa04220cec4b70339179e3b886ac8a6b13e441943ef8c4214d207ec3ef01f904fe0d8813e8b2b179438545378bce14da0dac5950369128e34d84a2877710041dd408b81161a221a3c283068d007600d801c8caf0b7c03f941b05061b3c28894a906921dc490593a126ea0ffca47464bac46375a324c02314a918be4f687d48717008c1c5457b8f022872253c0231a750d9e1b384a687630ec42bd45e1806e32ea2efcadb038115ce5f58ac88a9f0e7c7c1420d841a25222a2c2df0ae5105e32484168a732c64a3f41e583ca1b32096c12d142d0f162e986d4842b1e1c1e2821b0429149e084807c88eb193423a44d9879230442409596898b09f43fa887288e3008c9fc86111666504a217c4d9136110b65708b1e826f04dc17443c5921242221c2c09b13190dde051895c86b7027c0518978866b1dc40eb8bb500df04245a7806e864b099c11f86e903850a5e4a5898b15c509fe262807a84c3273c55d42238ee2339c98b8720824f09fc8254077800601e403b888f2bb2049c3a286210c46289474193d90d21049e03c86410eee049c39a807900ee02643208777111e000c51283351d0609f413190ca81b300e458740778446000c04c807701b253d409a42238006260406c857f162d036606c8127800602da06cc003080e01de01b80d9006e049c5ad8a25263201da093ce2f006e026403c81270a3e088a12bd1230d62449a111c02308be01ec396804900964f6c18688d91555049e4da8e2f0d69026612b83b90a1a1014231809900f2049c741802304464a9c1e08675074a004400985070c5e56447638b2904c226bc14b826304250a5e33c8203241a235491895d3085d0986194961084470ee423181270046101474180790ba62b14b418223136a4bdc9b086f114d9088e03c85d32d060ee404c84631046258c5628405024e3a0c28683c1254e00441738a6d24ca1db43ba8749140215c436b8f80824f026403c88fd024e174cb418b5b104603da093c6750a0e2d6c59480f68223162c2f3885c81330ee412b8463080a143404c8ec7254e049c4119563197a1d4c3a285d307820e940098017150a59a42b88110824f000c14d8c0912c603fc43c832d01ed02669538127184629445de80ff013221e2093c3b904ae143420280790a3e1dccb4396832bb24c0458583c1074a0e140098aa90a7237b476e8a24813329445de832d16b501e603c822301324a9c0934099813201e40118223162a4fe431e8b3304ad088e04c80790c7e088c36384710fad088e03c80230772026413083c1006e00540098011254e35dc31f863d044609dc61e893d0fc6346c4978b4a844718f43fb82970c224fe42f083e704450a5e13e863d0c0638345338463078909861e08015254e35dc31f863d06820ba452b833d0fee09f492d82610b164fe494a918484c30f0400891fb07ce1e12073c52f1e6d026603c8003013202dc0738784824f0b0c175822a81cf039c03c80030772) (ReplayFast.packedGroup 6 0x5940048965031e379a0fec06704ee077c8098469136a1144490807d074e0edc01181fd02ca012caf08e8d0d5507f60ef806704ee404c2348cf5136a1144490807d074e4e9c7a684bd097e00cc0b483ab03fa2af40c7919f1282002416f872b044d07f61c38175160a1e0c16f821080fb09dc8098469136a11441d583ad004617943cd929f0b2a099c4698a8d157a01f49d3840114ce192c9b1854525024dda03ec3611c6e05d4742406787721134033836506fa0ee43028c63206201f43048631048608841a08bd7027207f2110c1df0a2e40c41168b1e80cf0d9403e863d0c7e0ee43028609086e077c18885f300ce305c110859507920f8413e8dcf09ba0e0c2058ad5067a1b7c9ae8f3d1819102e56e8311182e373c1c1876509ba008c1a59651230a1b7c0df8dd50cc21b4c2798c0d0986291443689a487c3077c1dc843706ca182403e8067182e08842ca83c912460eac13b8341027e081499f85171e990f2649183cb0d5a0e242b1422183be088456e8517045908860ef83b906ca18240338c1715ba01f4110834108b508860ef83b906ca18240338c1715ba01f41e583891d09019e0ef8add06ca01f41dc86091a16019c1e586ad07124194b2f8e8480cf077c1dc83650c12342c56e807d0c7a18fc3028023062217cc03385c707da0fec9ae9651068226c46e784dd0dbe0e0c47081bf1baa204433085430fba1b4c1e481ef124616545048220879338dc28783bf25364e8c298406783be0ee41b286091a162b7403e860500ce0eac13b833b04861f8c2ca84331c6e1cfc742824f20ca39ec26f83f91d11019e56e8dcf07060f2423b806712cd0f2652c806780ce3b3a03ec1df00f90d960ef835da4aa49f422683b885ff077c143422d80fa05aa0fec3b9153a077c0fe822d24aa1e6c8188bd6845b114454e81df03fa0bfc302822d0486318c1b08243075609dc2ca823b0fc610cc71b8e85256a006412791e9079241940d780c907c21394676422d8c0a0bfc2288a9d03be07f41ae822d06c3165486e422d98224ad4116435d886e2f5c0b484ff074e248c13b821d0a1230442b192d3175d07f6501842d15ba18142268c6303f90bfe0ef82ff085a2b74226837c85ff077c1dc8437089a0bfc2ca835c85ff07f41be8dcf17ae05a427f8243156e248c15341fd84862c7a0efc1fd03be000c0398089021211b4386827d0bee16dc53c960e83fb077c001846d03fa213c2288612854f08742b141fd800601cc044810908da1c34a4b81df04fa02cc00287430e9636cc17f8579149a006c1a186931d8e0d941538aa105d1077e044810908da000c039870d03be0d2c17f827d03fa0d84b2f80230b6a0d421b0c00300e60224084846d0e1a077c1a5827d0186001425884d5055207f41b0916b1792145c205436185ee008c039910506c1077e26a82a90962000c0398089021211b438681ef000a030c188833d2362152c2a9941f148e583c0ef858909ce55aa2c4d5550816266c5138c0f0741154e001846d0a96135419e80030112154c2c6960f0dda496c1df45538e821d2c0118a228a9729fc52644d5800601cc044810908da1c341a182ff09aa0c1c40e44d580060224039810908da1c341a182f709aa24bc80983511a1d1356258807e89732a44376837e8963022424ec10904fa02cc002964088db022408480050e920224084827d04d600142368e852a62000caa283811a2d11b60448109000a01cc1218089163d10b6216800311cd09ce3198860846f2efc1988ac517ed02fe3b68287050208dc2f288cb0bc61a5c05f8272846f008c1438281046e1d3436c42378e22163a113d62310860632095c1830eda008c1138da707560cfc095865b0c1218f4301858908da06348cf89fe844f0a1c11b802308de188424e82270c0612c48cf8a2d108a143a24ec46f0c42008c252846d8c061f22095d255093a159463b812a87631a3c2d784d48747491413e437d88d209f21aecaad1d090d16497863f0c7a140ca13424389fe0fec0b4404f8406013c12143218636190217cc389159d0a861d5832e8537358c287422d84ee08ea09ccb410536378413b855903aa1dcc1f1822d02720a8431e882885432d042ac8de1053607543b9827707c608b409c90090ee620a4150831f15d90a860c18a20845b08b411c93cc853707542d84247823618aa11bc609030628da116c2372a9a11b49be41e1869a2aaa0e7c1cf19c2505a0bbc061070e1d6407c8176837716442f190b8834710f42fc41418bda0d72090c5a9188103a69fe936c81af1b6c1298246819f07040748320817728cc150409596822d1456c81a31601022600180890c1a178c03880bb007602545e591eb2c1e033c22883b707fe152c0388ec70076144445180d71dba3a0c6a381d30b89035e038803b0a22228c763896f086e0fa406b88af06261a8204ac071017600ec2798003011247ac067807308a211341db854b1d8e2efc0fc93311a8e06ac76e809525d22c44423936f0d32199a06bc53921410226044802301ae1db406786070176000c6c4942916ba29fc0a0827c81af02ec5df4089824201c406b81d724360222090c71b019d035e05d80710076144401180d7037604840118511019e02ec0f083b723ce50541748a18837706ec01180bb0a22479c09081e1819e01c42a595748377035c05d80cf00e6))))) (q (q (q (ReplayFast.packedGroup 6 0x168c06281791c960fa41ff86b31c82115c8d383cc818b002471e8e351c9e465406283bf07d20ffc1b540c5805a393c71a80091c7a46542288e49044238cc26180151c96168c16381ed0f9e2244359940d0b0a190c97c84ab07da135c720402d8012118c953888f005a03449d991c307d2004c013821b07c20e0c009807906ee10f4062421b80f2002410c8377087a3adc739821b1dc903160628ee081a300b444792a700f2118c00483b9232a0fa406882d1088a0e0e7278e351c7a0dae72583cd1c810b461e0802d07c21782068cedd088a0862016c02d111e4a9c03c8463001203441c1836b088a42048428bb705a10dae0048463254e223c016807901a20dac1c1d19504323cb47918f051e6235642a0436b80f200b41dc80d10782004c953843d06ee41bc1f0836a86ef02240048577153a20ec54f91b305860dda068c0091e3e111421e90472082034454e402d801200b44478219049e37e2016c3e108c64a9c01683c10026005c1c183d1001247cc729945106361f8c58a82eb1b1609dc50c80d122750f460168168870701e42a183d1070605a2016c3e1254e01e4231800907720fa4044802d0c621c240448631136900b62ce821d005a0fc42018879224e447425d8f5b1306059c4b84403843a00b46e088190f9a21fc2c086890d66032400085c087e3500c6cc887d08e632221f0c3c1002a005c1f083f1281e4fe4255888d085d0fc61f083c1002e00543b786030c7a28ec54486eb26850f861dc8089078200546f484ab0a1a15f21e8c3d1087e3e3c789819d1f450f468be8ff5033a45d21b5d07320d2270c7d742d19e5600a423190630b361acc06483968433086441a4259943e09641b5824f1e1d0b3616883d10b820b3472843d185960b3c73f42d185fa43341688e6e810f01fc04343c98b22193c329942e873b4f0433d864d09d90e667c2817287074f8435e436f900e36947e9436d8032004c03d4365acd212421b0ca7300c227221a2d54901f603fc54c43158b22106c64942ff99961442153c0f1113d08de9e08511282613a209bc33b026d052614380f998b226ec07c8b57046e120460640f985fe2b0407c89bb18b20c5462e847f18460d043ba817d18a637d42408419181a05245ed83af118606a422e4149871a052437182a6862b096c07c8341062908de17f8b99158203e44dd8c59046e31740be85fb18a60d1423c92b7187508de1a08236868b15442b886131f3903e617f807f14be2b045cb80f9070e0bf217fd64f172e1dd462c8b3503d20d140c18da7001250c451b8bdb18460dbc2fe82fe868b593c5cb8c59166a07a462e85fb07122cec17fc00920b50bee30c9652854f1fac4dd42378cf208da124c07f14c221e2116c6eb2455089e004803a81cf3c840738f72844338cc7228e4f033a38d2108ce3b1d260914735420f9f2a3ca42978f3a83fb064418341df89ae0f7a0d7c6b10805059604285dd1191021e457815f0b8101f61a0813880cf0eac0ec400980ce01f40438165035e021c03e800900ce077c512827d03fa191c54e9009106d07f631f83ab0c42008c3018283251e126c23183d12832165c1cc8503254e55f41a441af810e00240d781fd041e004c01b87e30c7e18f4514820517ad083e0d783c083fb06bc212807c835f021c03e806702cb11443048647031d021e00481df050101f600481df050201f4228844d001218243028087035e08ec5aa8164835f019c03e844d035e0f0c6ca80870c12114421b81df074e05a431f863d1a8e06d46d081fd09fe101c10e836d0ac6083c8108e692056115c38089b8841f092440f8f24835f021c03e86050c1211442268437001206bc6a392b5047605a410780331d0a13fc9c382a6841f01f422886090c0a002422681af1a8e4ad411d863d02d2021cab58777036a36840fe84ff15d608749c38ca483fb077c033807d0c7a0edc01193a70d9a0fc47a6890b1f8506be043807d08a200241d381658a160d82043c07d0c121144540899903be00cc92f898680fb077c0338009050218f464881df00ce0024140807900fa021c203863f02ca3a1471b8e89087a027c0d78a9d1ca620e20d7c0230c06299c5468ea482cb019c0ef8009050218fc0118a25079e0f44920888d038605943018a671cae4ed41a49139254e55f20b2c1df00f21b545128a9d106e06cc96a856d074d021e03381df07fe1e9c03383ff03be008c0b28a25127206ec54e8a310ede2a34375808682cb0f040098009277501f60ef80090046081495383c10022005490682030b1616349fa93f929a2405442788f3068a1bac58383771f362bb2004c1df00ce059431181fd0c7e002403c807d07fe4d841e08a250022004ca2581af0b2a36cc0b484ff145208741d3821108723c9203ec1fd00ce101c0ef800900f2059431f8623004601f4301839d11762a340d7921f247250ac10786dd05f644e20d7c469144a3a1471b843d049e06ba03ec1fd00ce101c00481650c7e188c0ef8a9d281e4fe4729861108d2485c4658a250d2e138c45c8bd68013059431f81fd0c4601f403381df086e113422886090012063c47a8595044216e41ff8d1d0caa3682110c3a71502351c0b484ff256a0874ab58562842310f422290e3048a41b20fec07d0009059617f807d83be019c13b901308d226d4490845119ea01f41d381fd17ae) (q (ReplayFast.packedGroup 6 0x6fc304802d016e212a036c009037e0b9c052806d03fa2a741058401080a365412b822b004610140018aed00121b645d1860522561b3439d425780121b645d18aab04ae26a422b8b90841701b40fe8009037e0b9c052803b00062a741ff8d95005a00241e2820b0432263c064932f174a30945cb420b92f60034457835515cd07f60368009037e0b9c052800307960a0c0fe844d0c0a000c00481bf05ce02946ca8469106e06e47ff820b25060024741829700190a0e00180090a3907f60018009037e0b9c0528079170211f44c7406d82ba00240df82e7014a47ac4db806d03fa01a468741fd80da072e00481bf05ce0a0a036c61308a226dcaf091eb02ba00240df82e7014a02241db8b050d7633e403641c581120a020dfc1c50395056e3558bef02b606fc3718bde838b040c0e28089014a00241708bbd076e0aac35a41bb94fe008c004860d179654740dd89af01e1072e08181c50112029400482e11609071601180090c7a07141708a20838b0024170860303f904b631e84650c7e000c00485f3275a09a456e8dcf1dba0b940df81c50396074409689c11aa225da172cd0b182d040e081800905c218f431f84990d020abe30483b8820700241708103050702948c84103814a00244cb82e102060de440e83070a2e59a46874103a5065644763800906310296004821f02060aa4052881d050601fa155cd1f01e1087e15782ab10f20b2c15a902c8207008c15480090c7a18fc052849902062c5434041038c7e18f4081417180122c5451092d682070aa454540e98012558c2348351270e1d4c08185d301d1029600490f68053087c1fd80c9005205c40978b7f01490b4676e8a02809f4d8402742c79ade0ba2162cd6324ca4d3425542bd806e09fa120c07f096e38ac61b824082df05bc17e42b180fe21e409ec34502790ab63598b42844317ec5a2421b8df20ba2108cf2f043a3e820fbc32714e507b64108c5c83bf0bf444581310469076e7e48e82836f0f1428b419d81a220a20b6c609011200241988c8e821f378413b8d34820f19ec23a8bca820b13a4288404b8096015c20340f1880200ea074c309062501c627780711281036e17b83ab075a3322068c7770641031601b82e4813b0224028406d81e245fa032c065088e111489e40659eca110c7b04043a0da420c2208f2a8083237c825402f858a0ab47e6400da74e00b4228844d086e002406280650e8e01b40178041001a010c1228e9a808746542d181ed0f96206c02182451d4205c426181071afe3a7460d8e928087398472a93dd0bba1154646809d1cbd00360168065232a00243a3806d018a00bc02085a303da1f3443f87cf11221f443ce87ab07fe114422684370086597c04e810d021e034472f8eb91dd63a1c0068eed0d6616b46c184810b950346004864501a2041c074887881a33af4a068ef8813b0ffc0ef40438bca01cc228844d18c622b2020c3ff005a11442268efd0b823ba40838eef048a135c75383bf07be241c00981b6805f01b4062944300da00b40329195018a1144226802f00823b8c2618e5c8083043400487470b4607b43e5881b0fe210dc042804109863b64082845727ba104c2088ea10baa14644529575069e0af47564041810a043400487470b4607b43e5881b086e396c22b93dd0822395428c81812aea0b9c573402f805a01948ca80090e8e01b42d181ed0f96206c0628451089a10dc068810f010a00bc7308e5f1cb6146c603402f810a0ecc2d181ed0fa21eac3e5881b03b60024017819d1d7a32c476c8eeb08ae036c8ef8569082e104c3bd804102da1aa435785d9008602720cec107049e3b22087cee31cba067477040d1805a0194004874700da168c0628451089a10dc0688ee31cba05c46bf8eab048a55d474d92b50bca229427a4105903646ec75e8e8b08ae36d420882ef0a3255d475640d1801203441278ec481a3021424491950e8e168c0f687cf11221f443d587cb1036034475e8cb11cc200bc22b84130822161c2ec85db0a4a19bc40586a90d5e185a068c0d1049e0bf2074d40d1cc503468ca87470b4607b43e8886f02e235fc06895750a32156a068c74705ce084422b8181171d01b6016806500121d1c0628451089a39cc7288e7f1cf202140838e751cf6114473c8e51098611347398437001201b41f49065077e135c00a80e915d101b62cd8e6d0d66034473885ab00da4f242e740d187fe2c6a036c5ab08ae01b40824065818a00b4228844d086e00240bc83e907fe01947368e7b1ce239cc73f8e790d66166c2d5808508ae173c43e877d10360f1c20884cb0a32146ca2b8e7480cb05e41ff83e9018a00b4228844d086e002401880d11d6a3afc75e8eb70b56021422b806510321f2c3be881b078e104426585190a36515c75c406585520e1403240d1818a00c40bc83ff07d200b4228844d086e03447808edf1dd207dc0428e91021e20c43e9881905520e14158410f805a1134774817907fe24ec2288efd007210dc9ee841308223a9c2ea85190a3651444528eef003e174493194e7021d034601885a3058e07b43e587cf103622440688edb1db23b54359808525f2160c2c28415281a151c33640d180620b1c2d181ed0f96206c3be83cd1dca3be40428457082610442c185190a360f1c77684cb28ad0316016844d0012393c71a8e3d1c86) (ReplayFast.packedGroup 6 0xbf482b8009207a04bc4ec800705fa10dc261905d005201443cd40299e42407441482fd001240f4041802902a505765fa818f05fa415c25f813113b1056e00380a482a713c400380a500e605a209fc00700e60292076c46701da04cc09f8de1065504fe6f08467155603b4099954325520dec67d81e9207904ce00388f6825b1d1405e41178ee602f208ac0070cbd03b6076882d1ac637840878873000e0faa076c10f0a223f0c55587b1105a37844398c0501da28e45ff83390cb200ca076c10f0a223f0c55580ed14e20ccc5a140ed800e043c2888fc3105a37845558873180a1ec419b887101d9043e0038af2821b001c28f4107800e5a0a081c77301bb001c8eb846e8183001c8eb40bd8006001ca7940bb800e196a05bc3fd02621732043c007125501ee01a807a80f304fc3d281c080a3002403c8051010e0efc0bc8103002a194c0d0829b2bee0a8a043c16d00f1014603c816d005b0024006d2830075001e043802d0c7a0144003800d08e21e12043c02d00a2001c31f863d001a008c0048603162a1c449a185110f0900b60168051000e00349d38784805b0144003800d005a101a036ce2b01810146141863f0c7a00341dc8609153a36540bc8451274e000c00480510a063684036827715ba3a0c76e84931d1e06dc9d380090cf62cec121848c80db0ee431f863d02f201442818da1001a182454e8d9508a24e9c302800304fa01b4330867b230a183c36f80b7025901b613e863f0c7a0144281800d0c122a746ca8437000600241e2806d15ba3a0c13180f080db1314006c00d001201b4b2f808700063a0c56e40b788920b92036c00d0c7e00241dc844d00d900361ff800c810f4e9c006406d906e06ac1d7837c801b0a0c0038009077600ea003c0090c0a008c0068d5b080a0ffc3538609153a0fa421b863102e20aa46f885a5000e37e403680871e42284471f40878b02221441e80872b3e39ba043c0c9212a121a036cf73229e3b3c0d19148800f008c302800d2ca200246ad83ff0ee60f1431e8499290605c46f889b10c122a744758451010e063c0369265016e3a3c00383af034e14ec47f4007aad60a4c00340b78006448413b826904c607fc699874f0c59021e0118605001a59440048d5b07fe1dcc1e2863d0932520c0b88df11362182454e8405076e114423083d91ffe043c63580871dba086413e862902ea07fc2538a83159d021e0118605001a59440048d5b07fe1dcc1e2863d0932520c1ec8451076e11847ff810f02e237c44d88609153a021c13181ff094e365a043c00d001218140118d5b2ca20ffc1e283d908a20edc2308fff0ee618f424c9483021e09f2006c609020e02dc2288609153a18140118009001a021c95a8033017602f4ab592c3234a1a6c3779580817b000c6f0926081772a7495a800919860b0c0c7806d152e46b412c40b7880a021e05d800d810e0034019840508021824083863f0c7a11443028023001202f46cb8a4b0cb202dc6cf9092817b003401984050c12041c2288009105a24c410a828b18c9021e3048107076e11440048de11a8e428404383a71dba21ec632400d8c7e18f405d8605001a1144004803b07fe008c05b88e4801b09f4004803b0c12041c05d845107d218c46a38edd1b2e00341d3826320ae458c855925f01b902ee31e84510c122a7431f81b51b42041c95a83b70c0a008c004803b07fe02f405d92c302b2354447284a1233e472c26d802503aa061205ec8a5047e2cbc00f84ab02c102ee95a8023001204cc05d8cef117e428466e40b7831e4694665875d24c5001e5b080070e9e3a3c29d818f11fd02961ae80a502da00244da80b7128d02960529255276602f40ae951d2bc21e6c9a084d9074d02f630984512a3a02940ae817903161f6c92a40a5814a184cb07860d2a3a05740118009017a045c18a846507ca00ea05ec61308a21e6c0b240a5814a0574af0861308a24b0c3cd85f30cc220745e5964f26ce06ec26e89650722056a052c15d2bc2184c228810d25861e6c306951d004604543ed8429017a062c7e7803928ea029208ac6ab074d043630984512bc254740ae810d1a8e4d04342410d82ba26dc3cd861308a204cc0df951d00121c9c08a83bf021a33d435d81170db23f0c872411588a200241db803705a104363098451136e5784a8e815d00120efc08681170e060bc2086d2f326c61b6408a840507fe33e42d3810d1dba3fbc0a981a31fe506fe011803901c646340b2ccf512ca2af42aa83a681e303c410c8795043a406c70c904102ca40fa099c0a500120b8a078ce3d1d2a091473640a580a217440e581bf004600e4052800901e200b41ff844d02662c1430283c5020b38ac08240f180a24a9c0e58009037e0294078844d00a2002436c85d128fa02943048ba300fe4aa46a88aab238a55020e5c17900a106fe02880e9811205e2028c0a5001206fc173806d00a20abc074847b170103a60368009037e0b9c052860701d21eec5d140e980da002402882af037e0b9c05286a715de01b422680090396014415781bf05ce02940fe80091ec603a468741fd80da113400481cb00e6014415781bf05ce029468780e90f29072e0368051055e072a028c1fd0112008c0368009037e082c016860728520142105c1fd011200240df82e7014a03c658280f10d6907f6044806d0012))) (q (ReplayFast.packedGroup 6 0x15cc2b783b51f0a0e6412e89dc8083005c1dc817519b100060008e4c802f010c00b8570805f38dc2238ff0802f019402183b90782005c009807908c6159ca1f806b0d8a1b2c28686cf074a0444017867515e6593c04c90b927d64bfa017c3b900d614341d286cf0d96010ca1f856700ca0f0400b801300f24e9c953868128e62d4c24c885d16f6014465e8bbd005e17fc7af402f9d0200bc02040998862357c05b406580ca010c2b8806b8782005c23192a71816048a021c043084a2aec6118079254e05cc37486d71e22094c7d940658d9e0262021d2a7031e01e49d380430d9e019403589dc8087154434182a900f24e9c2318f43008625147c291711f3a0f7477d4123a782504c17f4065a54e4e9c03c8065031e154203cc0070c1501960918065088e400c0978efa80d701ac2ab809880d75a342b8809900ca4a9c0358079088e048a03cc099254e15c4032806b1dba27f2035c75f2006420c7ce919301920002028c773155100fe0808370807b39bc5c9813f046900c61318031040a0a145d183ab0eea0cfc51e95dd0f4900c61318205050a0cec1d583ad2216577403c402b84a605d40198ed1019208740188829007a1e3c3be802b07fe452c0c081dd27624544265826f1e86024c2f7844b086a4994379402b806605d401584071da200f43c887cd280e0aa43cb88870f1e46ec01f80c9043a0fa44ad882900663b4410e81df09060c147bd81f5035e1a9c12d916d26b2090201fc03d248e00cc0ba8ed101920874018859d007a1e3c3be803f07fe452c1cb93b10d4e418201fc829009e3b1cac88ed1019208741f48031080e0c640378483060a3dec46e8050807b05d441480331da2032410e83e9006201ac01e803f060a120c8a541758112056a0b8c0072bb1032e13b80bb0196001c0b8803b02ea1b1458e84a9047620a20bac0bb0046001c34a80cb02e200ec13b80bb0ede001c98d851107d620a4189823d0476358c00c86ed0d2105c6065924d035209dc0018023000e117c28f84a501a212a430f9393211e216c0b840cb8176001c13b83ab1052129430e818704e2032ca9040d78db6035c6d741718626432a0b7c007094905b672582551dfd031e0cf80c711dd05a603f816e82cb13e492141239e223d840978e48809f000c3c9804f00ae048c04480731d062d040b4827d12fe05920b4c00316821e4c0eb921b02cb57e458f412380ae013c1f5816505c20bac0919625177e344a0b2c04f00ae0fac3c988292b223b1c29c80390246075c13a87ff0bbd04c676086371d7d048e3c9803b14c61e4cac88e03108d015e0988123001220a41148793046a015c188804f2b223b1c29c8003004613c485d806f168255541a5827d096618e407b826702ca114c1db854302d205b436486d10d9e0ffc5888ad10c92562c29483a082db002441487932b223b1c29c888b037a1a5c9398ccf0b3e079416341698d4e0fa4154802317aa08cc2cb96510b4a16ec485909507fe06f483e416580121e4c11a88292b223b1c29c80232472519c4a990d90e3e1bdc16d8d97148e272c85782fd092e222a098c123001220a402b879303020f3c85d81bd07fe222a091c0090f2608d402b84f1217609ea079c393048d015e004804f0f265644763853905da0cec1b387930006030c5e484f1046a0fec7428b41096642bc82d819300a1013e02780570012120c414405780ae18a43c9803b0a2e022441440578f2656440278ec70b72015c29c86290076081c1ac83510b72008c0798d27026103ce2f18828809f1e4c763816501e605a40278089024619c20b4c1d704ea28f2091c7932b223b1c29c8165009e022407980c305522efc6e38123155a37e459e4123955a35d2027c0f302ca1e4cac88ec70a72000c06182a902462efc0278d172a8a2ec427041238f265644763853901860aa4091921b0302075c43981688247000c09140f382ca1e4cac88ec70a72000c0119505165203cc091cd1702460e341c087612c4a5512091c7931bf237fc58f40f381120fa40b287932b223b1c29c80c30552101c0798293060604c416e919502461a9c5df8dc72ad6054c6ba8df900520bf4a6280011d89048e3c995911d8e14e409880f30046541459494ad052a02243c98ec70046344cb1281eb0f421bac0fd83eb0a7e048c21083b7004905a66ba81f30dfd059600481618c5220a20aec2111c9904c67bb82ea812b000c04a412380060dbc60440f3a3ce172428840e98702028c94340b78a5a26ba034c18300fd014670d939480573dbc129915e805300cc014802b044e416a015c05102a616640bc82fd00d2414c2f9802920aa00cc737863707e6413c015854d014b098c414402b806639bc0158153005241548068e85016d01a6028806902f20bf2034c02920aa0144034905d098200cc737813107f22902034c02920aa00cc73781310046194405290570aee36ec1fc8961000601a43c540a581e600a482a80331cde150c0ae40519e42054c01480331cde101c091900d049a120c80e40299e4200cc737805102c2416c0038451014a03a4014416182a600cc7378123201a18dc1fd8dbb00a205842259051271a2344827416180a217cc2298153006639bc091900d194620a2028c46300660144041c0070772022405240519cde36ec0a9904f07ea416c31b938d1e864142014cbf5031e) (q (ReplayFast.packedGroup 6 0x412542378002169a082c023020908ce000879e80db00040364231800243ca117c00106c108ae01183648453000414b40f9800203e2033c00100cd05260008148844f008c11b40bf800202fa095c0010255033e01180ce842b008c4ef421380020bd2108c0230c01082e000835a840b000419841ff800223b20fec0010d69079e00081e683f7000422741f980020d1a0fac0230a7907ce011869c83d7008c1d441e9800253ca0f2c00112d5078e0118fce83bf008c44d41dd8046381a0edc00114910766000857a83af008c7c641d3804634fa0e5c00104d9071e00088fa838300048c841bf800243d20dec023233506ee0008bbc836f00046c341b580463aea0d7c0011405069e0008ab08347008c5b4419b804612120ccc00115b903d600080f48327000451240638002018a0c8c00112bd062e00089b4830f0004582418580022af20bdc001119905e60008cf482eb008c880417380022d6a0b4c00114a5057e0118fda82870004490413f8002265209dc001104d04c60118506825f00044ac412780462162088c0232c890426011872c81ef000470f40f180024952075c00126c503a6000926881af008c24840d580460642069c023236d030e0008286816f000414040b580020762059c001131d00960118024816300044c240af80022602056c00112f9029e00089c6814700044df40a180023a9204ac0011389022600089a680f300044d54073800226b2037c001130d0196000895a80af00044c9404f800226ea026c00112ed000e4e480018002019400140018006074c00080090f2624ccb208ec70166013c02b834d28fe00e402694750a223f0c671829880af000c0e989330002015c19f81f880af0004001804f0f2659040598ec703a60d0c51e93bb00dd000e00080950012013c001806f014201cc1bf8153005200ac7ba86370111000e02b8095009e000c1bf87930131000e02780010f26000c0eb8275075a486c4e640578002015c0518793000201e41a6810900461bf403782752775028e3c9800100f20d340eb80d30162042401186fd04ea0024a22882880f301e40a98793007a00a403f821d02be0bf203cc0950f263b1c03c837f0002075c13a833f147901e603c809514861e4c0008009155a0cfc85d40798d4e1e4c0008009007a01e40a980890c6e4c94051806f2599028e8b690af0b360d7a050c37f00f1026601e8153043a00a204ac04f012a02640008009105102663c995910002000c045818701a6075c13e8fc9068624b43a587410dce0c3c1188324812f363c35880d6812b1e4c763800100121bb404a8ce717ee34e204ac7931d8e0004075924e8113000c53089e280f31e4c01e83fb02a501ce032800102122f9c000805702d1019624e800180ca01cc000808900f20cd45404089866a266203cc06500062d043c9959100f2022400081d704ea12cc763866316622b6404a80970f7218e43f4932b1b1d025e03289f900e62a1c03c87930076000459a80fb2b223b1c0eb86631662000c5a0827515ae07040538ad901120fa4482890109e602543de87b90f7e1f0442687e904be225c46084c9098e186c0568b010c7619842cd8645045e16b46739337195e2d1204ac06512061e4c00081d700f2000cac88ec70cc603dc1db8cd501aa27e40398a8700762cd407d8b3107fe09d456c808907d2071c48084f3018653a40bd80a1012e066404a87ef0c3608a4674877f176502563db813b0efe452a000c07901120fa403289f900e62a1c0e3800316821e4c061960516221dac9ef88150f82025459380a30daa17f40748f651f4200040a140958f2609f403c808900ca01cc54389f912063b1c01d84f3000602542a18453166a2a0407d854916fa2cfc68a86eb083e359493287f3216502560328073150e000c5a08b1127be203c450876b0f2658144fc9591007613cc4048aed012a2d144718b0115fa4ba446a9306812b000c5a08b110ed627e44048aed166a03ec6f98b7d23722d0a03cc06500e62a1c4fc879300062d044738b1f0f1a486c0eb9605162209f49ef92b7102a2cfc3e080791ba603ec59a4079800601944738b1f0f1a1e4c90d81d704fa4adc59f8073150e152459a40738f26074c06981d300ca1e4c00181b3037202d405980af01ee1e3458f933101121c6c1478aed00e60e1403a8b030472566a03ad1a3197101ce00180b501ee1e3458f871b0f26074c99880b3185230e42a1809480cb1e4c01d806503a601d403980d31ac606e4616407380ca0a340e98793000601cc0d980b3016202bc56994452662369c0cd407380e6019203ac06503a61e4c16b807880e7074c3c980d280cb01943c98e9700f2078c032800300e62efc423869900ea0dfc25c90cf0bd220aa03ac79323723b9cab5407380ca01cc027831280e7019403c81e3260e075c1d787450f2609d49c388230006013c6f2878b181223941db93751146128466a40658f263a0c032807301121e4c00183b9202610dc49180f080cb026403a8127043a019405b90c900ea049c10e91410f2623c205bc79300062efc0ed40998f2601e400182490c52084a03cc7931d0501d63c9813080d7413410e914280cb019404483ea80cb1e4c5784051946a4e6a020c4370081010e03a84f08083010400b8785078200dc00983b902ea504c95383cf073a10c40d88c0b0e62) (ReplayFast.packedGroup 6 0x5a2017c007005d035e1a6877328760d32069c0b504fd031600380c5019e1e246518079253210b2067c00710510316003928300f21e2441440b194ae04da056c773067a317a052c1170699028eab58e848143045c1a5407f827202f2034ce830331014e0098b0e8093001c077865d2a0e00941ed8d07019d00c6003823480370a7439b830a802b01fc0788143002a0b7c32b85d1080e19a401c80491d11005600d807f0466056c00a8e2b18aa055406188292c9e369c0ea826326ca2b4a00dc14300fe01a409a401580fe08cc00d935f096e4fa400a80e301ca037c02981051ffe00045a98208803701fc119815b0062006c06f80a1014a080a050c2dd1f8e42ca029c495236100c603f82330aba042c0f18adf00a6030cb278da7006101fe11d82df00e101a60bc803901e2062c27981b709f207fc91b8069009219d403f8c2f28ca06fa03fc0f10316056c6678197204a06a406993cb275e108c11989a10be101a698493a1282a068c2b083d526920282024c17909e638ac0db84b709f2077c09080a2808f01a49d3807f0d4e2aac94185b30092011c04080839f864abc1184081821a020203fc06900fe043495f8aab01034f2c01b836d02123f0a03fd3cb155600dc03f836d01d606dc0bc80a1037e13e4a328c2e80ff4f2c0fe40699c7a056c978401982b61ddc13b815f06d2187400c823d105100fe3bb80dc805b2e5c5b38b9f023e2e72011c023039e0024011876d068207a2011c00102b62fdc56280ad0756008c1f182231051008e016800102b6321466883ff17ee02b461e89a3019604446c286e700fe247443b83b70046061a016c02d0002020c095803f187a268c43b81c0807f030c016c0010106196a000c02d01ae00ec09380c5020219e401680d701622f0445a93bd00d207840eb81830eda1a9c3928111007e0004576403f9b520a4401f91e08003020474480010531049e06280d7020219e4058822d01ae003433983bf002a12b40808069005a19e40c18127045249e454c4127818a1b1c080867901ae02c45e088b5277a01a40f080f1045636a42ba82d281af031408086730d8a062418380d7024e06ac0e18afb0a09070e03481830cf2075c0f086cf030e06dc11b8879065a050a062c1e1018500b69d38679005a0404339876d279603140f941018202075c33c818300fe0d1417e410182020626339832907b602da080c71303ae19e40c1876d038629344d7869700fe062455588790102040414841898e261db40e1869703ae19e40c181f7031202020fbc2050abe19e40c181f700fe1c4c06589af03760b0415f8fb0840b1c4c3b68679030601fc0e18697135e075c5ba820501022e7c1a2957b1739081616082bf070e0a447d841f7830619e4389876d149a1d541588679175501a633c806883af075c056c76d0159078633983db02dd075e06580f881fb001c07e41cf82b6371a0e2c0070b7904c60038130813b02746734123824631e20d0c15b146d066e0ad922a82eb056c63e415f800e19020aec15b0ee2482a093c76d140903f6093838a817f4e7498f40b9a5ce02ca04bc0970531020e0038009017d00b60168083000e0712041c083000e404a041c0b10012020c003846921ee061a058c009001a02e4510409d801203f2041c09d01620a8cab2829f000e002404189b7018603f616493b6816300240bd803a813b00b40588083001200ec1b680fd013a16441db8174813b02e404e88b50cf9027600386e5013903f6004803b02f6020c00384fd116a03f4152815d13ae02720aec009059206849db40fd800e26dc3b8850280e7082c55d809b00e502e60038009040a030a058c007018502b605e80c281431a5c084409fa6c2050a042c61d02bd01ee1ca80a90c4901e603d80071c4e5a1c03c84010302363203cc07900f600ea03cc07b000e27d400284072d0e0c44713807907d20d3415491950109024e05093db154e07dc04f85ff02b902161e180070c623f0c04280659d122d0c1078065019239dc1298ef480cb019405681cf016102167e1800709060a6203dc00713ea5a1c1d1851080f3188400e807b0182001cb438085081e3f0c03c87770e821d0c310801d00720fbc00f80df01ca038c2038e390bea0c3c1a68d2320620f4c0cd408580f203043a180072d0e188421580e50072075a03cc0c10e86001cb438621010a01e442f842a80f30214060876f0ae2154400396870c4200742078fc31f26462c2238a5100f62c9c778806100f1021600396870c420214009801f017206f441b83cf0126001c7e18511053102160608777000e5a1c310801d03c60cac01c8621003a078c06087770e86001cb4380252752037cabf842b1f86078200bc15b09e24a9c0ad8463274e021407e83c1002600448ca80172d1a08d42d086fb043a09041218e36848b1dbc94683688487511c8cc42419e4618dc1f888810bae3d0c792421d8c6e168410e919904a23d0c0c0831b1ed2357425283f1183903f62d091951e5e3c547bf8fa11c9a3dd40ae82cb10ce501a042d3a702b608d40a980fd07720214127802a81fb094c12a8028810b0ee41ff815b20ce03241e08027254e00a41219039048241c404280fd0f31090e1ff815b1e85090698e844708763c920f9d5cb03e5048e0c1931a8047008c15340318046048a000c0010061056e000815a8477)))) (q (q (ReplayFast.packedGroup 6 0x32c05e4007819e005c008877702be187430f827702e2006c00380d1192a54f4047845306c6541c441856a8023006c00b8021089615ac08b8011278215cc0d88025007e043427984ed154d009600b8117003600842b5844b00224f0444180248023045c0088cfb007d004600d80210ad600449aa8025806200ba008c1170036004400b80210ad6112c1db80250052230c441816301a600ac01fc11700364c1c974402b8022006c03c80b5282a00ac13181cb1b364a7451e402b821a3a0c1ab827880530044018802902a600ac01781170042150c00d89f68063006cab54025802e045c00d80210ad6112c0128aa7118655ac017c03301310096279801b0022005c010856b076e00948ee9229025214ac24f84a1090622cc03382c4804b13cc08b930706960204012402184fa008400b8011000e114c03c8087278234ac00880170042021c9e094131a26188c1db817100f200bc6a580312692074c0fa8227009500c6003801b1a8e1ca2017c0170022001c22983b702e2006c03c8c55042210d2010c011002e0edc0b8801b00f200840178031016a4c1c0ec941501b208441328d47000e3d8489e824d218d00c6010802f003602d40088017076e043400d8079069631540ec87ff01b209a40ee402f8022005c1db801b00f2021c05a81d88043045c983802f0a220044003802100624654017807907d218c4203870b07864a5c7e1834d05520192018c01b00b6011c61984b4805f0084008802f080a4f2c914402f805e00ec0108011005e101c00883d7025249cc8ee8017000e114c1db8171003601e405a804915862abc04881f509460e6a017c021002e00440038453076e043400d83ff016a00bc1a68031121e51ec949950b295a48e407e40318022005c1db802107fe006c05a8d9b005f4dd40948017000e114c0b8810d061a228c9a48533145607aa010c01b00420d2c0238879004a13cc57e82191dba01ac06484c3009d00960088407155646c449f402180b60d2c023401b8036001c010802504ee4c1c1f5402584fa006c6f04021804205c400d80ed0c621dcc043810f18be3a0c03f40218036005c0108087020e0f14098846b142500860b8801b01da00ec00d801700220edc1ff85111ac64dd4451856103464d2425082010049006e00b8011076e001c03c801b0eee075413b815f0c3a008419d806d18720aec414402180361ddc0af827703aa05c4003802f0692522c010402f803600bc08680070c62385403e93a7217500be00d877702be0f6c13b800707920086a9e8828803705c400d812d01ad006e08b802f0696005c008851102520ffc00283b7017a09f43a291090036242c4878295004100be02c800502e213cc01781c501760d2c1a68cfb2a36026409f887100c200c2017c01700220014279840702e20434017811505b60b7c605818f089600fc187834b0cea04c201fc011080e13349c38087278100be06b834308d6081c09240118022145c28080588023045c00887730182149c19f800721760662008c773022e09dc0178007077e00441b4402f8ee6030438280688037001c0b04019998e0adc3784017807e006c00b800506da001c0ce401780c601e40288019002e13cc0038407032603d40e383d7005e09143148041012d018e280801680a3005cadd803f8ee60304237801900360cf463f83410ee6005c2798171080e057c48980848033005c00d800700321ddc13b803f1052014411a836d0bd608e42478ceb1855014601f81fb14a100fe028803f0031014600c800700ee018c03c801904ee005c27980bf00a1018e03c801904ee032c00b84f30036001c19f809324524e1c028c02f03250066052801a802f014406280070e62005c06284631b2a05c400d93a700c601440c9802f003201cc3bb82770676317a039d2a71b35006600d80190699018e028801b0ee6018c367810300f210140b88107010e064c30f802f241a02b41a993e9125e02e2031c0c500a2001c398405194a207ec0448a5103f6006c003805116420d32028c01b00c62fb40028051157605c408a951b0e7a00f2031c0a100350146031811700a1018e02881670036032c1a08261071a0e1c5c6405180a201cc0318089800e08d403bc82906da0342031c3e9019629444ea805b0036032c0b380070c620aa419d8829217620bc05781e5165a017c1c680e680a3006c1a6800702c229440288bed00360c440b38381025e205403180051d09018e3d180af015607ec45e4059800e222a028ca510036001c031805104ee001403b807900b101de0038089164601844f3406382ce294400d831100ee2fb403180790112307c591876900c20e04063928a80c7006c002806301be037400d834b0a2a18841a68005018a40c40b792930145037e58b857f015d03760038c03183e171ca11407794a2032c03980790112308459193a700c20e3401e4073800e4a0c031823480a3059c02880cb00ee01e494180631c8e3bcc0f280730b8e069a03bc0891842026c1c68f6e80a3006c002800700a2016603189e680a301e420390b71645008602c8d7b0042009200dc0c5000e037403c807725fe037c07a8051080a006c35b873080a3014406e807903260064741405180ee037403c80c5000e4bfc02880df8266043400b930080a30644239805081bb4a0c01d80c508c6084a048c08d0122) (q (ReplayFast.packedGroup 6 0x54023803d0682008c17c800e802b001c0248a870622008c56785fb00c9004e0038013005a018a009c0130042491403540138a1a1014279802f01f6004c0ad801501d208d200ac02100b20e1c007894d071a0dd40ad8015006a046c4f587af0f6e1fec45882f30512007c01580250bce1bd4673869f0429007e346801f237a2d144ed8b00806b2be402b804100c2170c01a402f83b601640408c5b009e1d9c59a817700c2170c00791d5129a2eea009c50d080a03ec009803d01d200bc0ad83ea805f001c0ad82fd18aa195cacd89cb044619941178b448027143402c83111ac600549f6899e800f056c414804502b620a4006802f2c9e0754009804b2826001c61c82ba800f07540ad8829005e593c006804b0026504c9b8805905ba103416f8a8f1d4601d402a8077000d012e0ad88290042099c0258405005e019c435815b00420cec85d808880cf00bc202815b1396593c0ad83eb00b23a0c15684f0809730e402e402f82b620a4010826704ca003400781d5002600bc1d6832f283624bc9f4804b0ab2143452381410f8d012e0ad8829004209940ea802f00961442017c15b1052008413281d500b20fac59d8313161a1442009c021001a004c234806702b6004c0a8400d8022006c0068069005d0036034800c805f00bc35380590a4e05aa034d3c7005d017e1c3800e809701645868348806b056c0b6402f80d2056c017823507f613c2017c15b00d200bc44583f709e100be0ad882900da01a4277949f063600bc01a92e309ee06f4025402f80be00bc16c89ae80db01a4048802880d33054011808700224a0c0ad80591fe101960ad961300b301640ad882880bf0b8410f800e80bb00bc1d683ab063e02c4007404584ca0082017c2c305d6003a016d2450041009e0d085652b42369a00fc68d0646170c360400f805e0194047801f17460174032806d016611e4240841d0832017c431886510d221443f6800f004e007c5d180b3090211e402e806d00ca107420c805f10d2218c42888650fda003c03992452c7a2d3457682fb16cd009e08c88b50059003e5cf89151232019403984f30a1a00b45ce8a15010a0cfc08e8535039a122c39c809307864d845a6889900f607bc7168045029e05341808825004e003a02fc06500da10645cf840900ba01cc00f8ba300be008c2868ba5173a02148e2845880bf007c5d1806500da106401191c500ca01b420c8b9f0812007c5d1807300462e943708521012a2e5a02ec05d011a2a6400f8ba316f20194036840908322e7c0bf809680bb02cc00f8ba300fe02341a28a15013220343f4881110a21ecc40a8a9916f207441c78915123201940398469169a1864054889900d22e7408c811d02ca33041d895ab034a0c7402f805d26a605140a34099811a2a645bc801f17464b1404bc02317490236032808d06f90256244848b035a2e72049cb9d142a0464268408d816601940368419173e2de40e8807300262e948e286e10f8901a622e81b92565007e059801f00da019495b8020803f0194039801f248a2d3430c8395173e01b43b386a7172e01a45bc8a152552024c0468ba50dc202549358b670d1a189ca874095972e1a9c036807300d22de4049808d174a309400f92a9142a01941e7963d0d4604a445194ad06220c3c57681ef00c21afc3f0822481271a9c00f92a9142a01940399245169a02a41e78b9f153207240a5813d012658f43518129114652b4188830f15da07bc0308c830fbe0892049d26b01e62d9a034c06500e6007c9228bb8803f2e7c032807308f212043538b9d003e0e7c0e8890d172e122c034827d26c211a41e18409099e148c42a8a99102e004c49b8ba480d3122c34586a710c6219443488510fda205c269811f099e01a40cf83c321aa4d8428981f11699007e5bc8b9d173e01b40ad87670d4e2e5c245801f0cc230945d28771011a339c54c8b6f0a92044c30a86330c6a25a48c3401f972e1a9c4868b79173a1a2c5cf806d0ece007c0468ba51b9a17ecb2c408d82ea0684373867e803f2e5c353890d173a1a2c5cf87671532152400f8ba5011a024c45b811310c618d40ca4093973a2e7c5cb848b16f201b40ad8b6f013a0ef48c385c315d902365cf8b9d0d4e24345cb848b0d161d9c31b86b91162214c9c18a14803f152434587670d4e1bec6e686830ad659647108272803b25fc01040158d4e13ec4cf401382b6006c0ea877102ba00540d08c8524da29dc29b8a85003a004c00f808d21de06f471583cf1b5a1f1a00ac01b1b4e00540cd86e70126008c9dc82df0cfd024e0ad93032b961dc40ea85370319021e60b85fb010d024624080a6811f11a4010401588960054000808f2636024404980d50f41024e80080208123109c033408f8e3a1c643898677105250d44898fbe802b50ac38e8828800f001c00a4083800e020a044c007013d021e0038c12810b001c07c4081800e316203fc007029101f60038b4080f3001c0ff4077800e079a039c007038101b600381ba80d7001c0db4069800e153a033c00703150196003818680c7001c0c2405b800e05ca02cc007027501460038c2e8097001c07b4049800e2b2a020c007178500fe0038a6e8063001c04a402f800e2e82015c00717c100a60038c6c804b001c6374021800e02da00dc0070185005e1ec8c36802306bc003c0070ede) (ReplayFast.packedGroup 4 0x44009807d0006088400a8a87004a1d8c0ad801b13f2593c00788b5071219ac07f8af9062e005c580924b05aa1fe438340179872005c8b6402580062d1200ac01500dd000e02d80030056009c00d40038036056c0158da70342008c0fc8059001a000c1a48ac3004900ae0158a86804b2a9c4454015803600ac04d805902b6009400a88d711d20e34257802d0b8631c200ac01516890096012838d00b2235c03e402d8682017c02c88d68057006c016815b005620a41b68222805700b40ad800d0026059c01d882907561dc49368c8519ce088c0458053005500b6000800d0026056c414888b005a00bc0c08078805f00040ad88290026222c0168fc3079e01e2016c06b0b7e0602015c05d063e339c901821b001d00a60098068803f24d465b400b80160f9a009c0030035001e1d682a0800713cc0038013003e00a4018807d010a026c001803f0aaa0e3407d80cc803f001c202802b00060e342fd801e800700b40098007080a000c04d802f001e00d402c8e82806b0d04538402f880a0e1c02c92ea805b004c0ad84050006018411a4003814e008c001402b8026001c5a1801500462d1200fc15b00b24c92009c6a70026144200ac02100de11fc0be8479164e2cfc95b8b30800f001c4ee8007009a01240098ac7150e101403088c7159a))) (q (q (ReplayFast.packedGroup 3 0x8200cc67f00461a02003c2a907560f8c003801927d200e481182b30005001e1d582a9000e24bc01c87ad0d4a101a009c013003d006600c8002803f007c645800e803f016400782a9003e008c001801728e6006200fc059001e0aa400183491d12009400cc0151d0a007c1668019042e0b3c7d34017802a3a1415c8eb1056a005a012c0010d0d001e06d826904d6001a007c00f0019005e72882171f4d003e0098003002e003c00d817b0a4e0d041d58021006e0af446781b10106222a00bc00f00360cec85d40158006056c02c804280234974011947280031b0c0008d448007056c0088013000633ec4454003966a) (ReplayFast.packedGroup 2 0xeac00782a9000e01c420293cb02f60af40d881b30016000427580111b520ae47e18051010a18dc1a28fb6801734a43178082800b0014003c0290036004c00782a907560f8c1d680070246000406a8011186e08fc00c858d0932007c00b935f007232040708407003a002a00bc2a90022005c001401f84d6)) (q (ReplayFast.packedGroup 1 0xaa40038071000200141d583ad02f610141548033057a06c40d9815702b2002c6868123149e06d46d48fc3010a008c8f0837303d9000600a8005075a) (ReplayFast.packedGroup 0 0x300120002001c00300b2056c10689f304aa23a2000c00d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39350 : (runProg 6 (evenMask 217) (s39350,get4 s39350 0) p39350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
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
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h40 h48 h70 h76 h82 h84 h86 h88 h94 h98 h104 h106 h112 h114 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s39350 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,Z7166,(R u1 Z3 1)⟩,⟨Z963,(R Z4954 u76 76),Z963,Z963⟩,⟨(R u98 Z1848 98),(R (R Z5749 u48 48) u112 112),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2774,Z6668,Z2774,Z2774⟩⟩,⟨⟨Z194,Z3795,(R (R Z7287 u82 82) u116 116),Z194⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5063 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u40 Z2049 40),Z5918,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R (R Z3016 u106 106) u114 114),Z6764,(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨Z478,(R (R (R Z4237 u48 48) u84 84) u112 112),(R (R Z7585 u94 94) u116 116),Z478⟩,⟨Z1381,(R (R (R Z5254 u48 48) u84 84) u112 112),Z1381,Z1381⟩,⟨Z2256,(R Z6104 u82 82),Z2256,Z2256⟩,⟨Z3196,(R Z6882 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z697,(R Z4775 u84 84),(R Z7834 u116 116),Z697⟩,⟨(R u22 Z1514 22),(R (R Z5547 u48 48) u112 112),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2509 49),Z6416,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R Z7008 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R Z7194 u82 82),(R u65 Z29 65)⟩,⟨(R Z991 u24 24),(R (R (R Z4987 u48 48) u76 76) u112 112),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1906,Z5795,Z1906,Z1906⟩,⟨(R u127 Z2840 127),Z6697,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u22 Z264 22),Z3847,(R Z7340 u116 116),(R u22 Z264 22)⟩,⟨Z1283,Z5127,Z1283,Z1283⟩,⟨Z2122,Z5995,Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z6789,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4450,Z7656,(R u79 Z550 79)⟩,⟨Z1402,(R Z5275 u84 84),Z1402,Z1402⟩,⟨Z2316,(R Z6159 u116 116),Z2316,Z2316⟩,⟨(R Z3225 u94 94),(R (R (R Z6906 u70 70) u82 82) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z737 15),Z4859,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1627 u24 24),(R (R Z5581 u48 48) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2548 49),Z6480,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3395,(R (R Z7034 u70 70) u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3697,(R Z7230 u82 82),(R u1 Z101 1)⟩,⟨Z1075,(R (R Z5014 u76 76) u106 106),Z1075,Z1075⟩,⟨Z1934,(R (R Z5824 u48 48) u112 112),Z1934,Z1934⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6722 u70 70),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z349,Z3878,(R Z7423 u94 94),Z349⟩,⟨Z1300,(R (R (R Z5174 u48 48) u106 106) u112 112),Z1300,Z1300⟩,⟨Z2152,Z6028,Z2152,Z2152⟩,⟨Z3096,Z6827,Z3096,Z3096⟩⟩,⟨⟨Z590,Z4637,(R Z7685 u116 116),Z590⟩,⟨Z1433,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1433,Z1433⟩,⟨Z2347,(R Z6203 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R Z6930 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4894 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u106 106) u114 114),(R (R Z5643 u48 48) u112 112),(R (R (R u98 (R Z1763 u97 97) 98) u106 106) u114 114),(R (R (R u98 (R Z1763 u97 97) 98) u106 106) u114 114)⟩,⟨Z2664,Z6571,Z2664,Z2664⟩,⟨Z3456,Z7069,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z158,Z3735,(R Z7260 u82 82),Z158⟩,⟨(R Z1154 u24 24),(R (R Z5039 u76 76) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2019,(R (R Z5857 u48 48) u112 112),Z2019,Z2019⟩,⟨Z2965,Z6744,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),(R Z4122 u84 84),Z7459,(R u65 Z437 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5224 u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2225,(R Z6068 u70 70),Z2225,Z2225⟩,⟨(R u63 Z3127 63),Z6857,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4741 u76 76),(R Z7726 u94 94),(R u79 Z659 79)⟩,⟨(R Z1495 u94 94),Z5511,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2383,Z6248,Z2383,Z2383⟩,⟨(R u63 Z3265 63),(R Z6978 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4919 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1813 u97 97),(R (R Z5702 u48 48) u112 112),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2731 113),Z6611,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3515,(R Z7120 u94 94),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R Z7175 u82 82),(R u1 Z8 1)⟩,⟨(R Z967 u84 84),(R Z4967 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R (R Z5764 u48 48) u112 112),Z1871,Z1871⟩,⟨Z2793,Z6676,Z2793,Z2793⟩⟩,⟨⟨(R u1 Z213 1),Z3810,(R (R Z7291 u82 82) u116 116),(R u1 Z213 1)⟩,⟨Z1235,(R Z5071 u84 84),Z1235,Z1235⟩,⟨Z2083,Z5959,Z2083,Z2083⟩,⟨(R u63 Z3023 63),Z6774,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z491,(R Z4250 u84 84),Z7629,Z491⟩,⟨Z1389,(R Z5260 u84 84),Z1389,Z1389⟩,⟨(R Z2263 u48 48),Z6124,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3200,(R Z6889 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R Z719 u70 70),(R Z4782 u84 84),(R Z7843 u116 116),(R Z719 u70 70)⟩,⟨(R u22 Z1518 22),(R Z5552 u106 106),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2524 49),(R Z6439 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R Z7015 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R Z7200 u82 82),(R u1 Z36 1)⟩,⟨Z1023,(R Z4992 u76 76),Z1023,Z1023⟩,⟨Z1913,Z5802,Z1913,Z1913⟩,⟨(R u127 Z2849 127),(R Z6704 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3859,(R Z7348 u94 94),(R u15 Z308 15)⟩,⟨Z1288,Z5138,Z1288,Z1288⟩,⟨(R (R Z2131 u97 97) u106 106),Z6007,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z3075,Z6806,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z557 79),Z4470,Z7662,(R u79 Z557 79)⟩,⟨Z1406,(R Z5282 u84 84),Z1406,Z1406⟩,⟨Z2326,Z6167,Z2326,Z2326⟩,⟨(R Z3229 u94 94),(R (R Z6912 u70 70) u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4869 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1631 u24 24),(R (R Z5594 u48 48) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2596 49),(R Z6500 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3417,(R Z7040 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3704,(R (R Z7235 u82 82) u116 116),(R u65 Z116 65)⟩,⟨(R u22 Z1084 22),(R Z5019 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z1949 u34 34),(R (R Z5832 u48 48) u112 112),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u49 Z2929 49),(R Z6727 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u40 Z366 40),Z3882,(R Z7431 u116 116),(R u40 Z366 40)⟩,⟨Z1304,(R (R Z5183 u48 48) u112 112),Z1304,Z1304⟩,⟨(R Z2162 u34 34),(R (R Z6036 u70 70) u82 82),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3107,(R Z6833 u94 94),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4658 u48 48) u106 106) u112 112),(R (R Z7702 u94 94) u116 116),(R u15 Z621 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5312 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2355,(R Z6214 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3252 127),(R Z6937 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4900 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1787,Z5653,Z1787,Z1787⟩,⟨Z2668,Z6583,Z2668,Z2668⟩,⟨Z3467,Z7102,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z163,Z3741,(R Z7266 u82 82),Z163⟩,⟨(R u88 Z1161 88),(R Z5044 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2027 u104 104),(R (R Z5864 u48 48) u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2981,(R Z6749 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z447 65),Z4146,Z7484,(R u65 Z447 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5228 u84 84) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2236,(R Z6080 u70 70),Z2236,Z2236⟩,⟨(R u127 Z3152 127),Z6862,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z676,(R Z4749 u76 76),(R (R Z7730 u94 94) u116 116),Z676⟩,⟨(R u22 Z1502 22),Z5519,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6272,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3271 63),(R (R Z6983 u70 70) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u22 Z875 22),(R (R Z4924 u76 76) u84 84),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1818,Z5715,Z1818,Z1818⟩,⟨(R u113 Z2739 113),(R Z6619 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,(R (R Z7125 u94 94) u116 116),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R Z7183 u82 82),(R u65 Z19 65)⟩,⟨Z974,(R (R Z4972 u76 76) u106 106),Z974,Z974⟩,⟨Z1893,(R (R Z5779 u48 48) u112 112),Z1893,Z1893⟩,⟨(R (R Z2804 u86 86) u114 114),Z6683,(R (R Z2804 u86 86) u114 114),(R (R Z2804 u86 86) u114 114)⟩⟩,⟨⟨(R u65 Z238 65),Z3823,Z7302,(R u65 Z238 65)⟩,⟨Z1260,Z5103,Z1260,Z1260⟩,⟨Z2095,(R Z5963 u82 82),Z2095,Z2095⟩,⟨(R u63 Z3037 63),Z6778,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4398,(R Z7637 u94 94),(R (R Z508 u76 76) u106 106)⟩,⟨Z1394,(R (R (R Z5264 u48 48) u84 84) u112 112),Z1394,Z1394⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6139,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3208,(R Z6897 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4828,(R Z7847 u116 116),(R (R Z723 u70 70) u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5562 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6452 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,(R Z7026 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R Z7219 u82 82),(R u1 Z41 1)⟩,⟨Z1063,(R Z5001 u76 76),Z1063,Z1063⟩,⟨(R Z1920 u97 97),(R (R Z5812 u48 48) u112 112),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2859,Z6712,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),Z3863,(R Z7352 u94 94),(R u79 Z331 79)⟩,⟨Z1292,Z5148,Z1292,Z1292⟩,⟨Z2137,Z6013,Z2137,Z2137⟩,⟨Z3085,Z6817,Z3085,Z3085⟩⟩,⟨⟨Z580,Z4518,Z7666,Z580⟩,⟨Z1410,(R (R (R Z5288 u48 48) u84 84) u112 112),Z1410,Z1410⟩,⟨Z2338,(R Z6176 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3235 63),(R (R Z6916 u70 70) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4877,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5613 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6516 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3433,(R Z7048 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R (R Z7240 u82 82) u94 94),(R u65 Z127 65)⟩,⟨(R u22 Z1094 22),(R (R (R Z5025 u48 48) u76 76) u112 112),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u98 Z1967 98),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u113 Z2946 113),(R Z6731 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3994,(R Z7436 u94 94),(R u88 Z396 88)⟩,⟨Z1308,Z5190,Z1308,Z1308⟩,⟨Z2211,(R Z6044 u70 70),Z2211,Z2211⟩,⟨Z3116,(R Z6837 u94 94),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4710 u48 48) u112 112),(R Z7710 u94 94),(R u15 Z634 15)⟩,⟨Z1452,(R (R Z5450 u48 48) u112 112),Z1452,Z1452⟩,⟨Z2365,(R Z6220 u82 82),Z2365,Z2365⟩,⟨(R u127 Z3256 127),(R (R Z6943 u70 70) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4910 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1797,(R (R Z5668 u48 48) u112 112),Z1797,Z1797⟩,⟨Z2672,(R Z6591 u116 116),Z2672,Z2672⟩,⟨Z3495,(R Z7107 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z167,Z3756,(R Z7270 u82 82),Z167⟩,⟨Z1171,(R (R (R Z5052 u48 48) u76 76) u112 112),Z1171,Z1171⟩,⟨(R u40 Z2033 40),(R (R Z5871 u48 48) u112 112),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2990,(R Z6755 u82 82),Z2990,Z2990⟩⟩,⟨⟨Z455,Z4186,(R Z7567 u94 94),Z455⟩,⟨Z1356,(R Z5234 u84 84),Z1356,Z1356⟩,⟨Z2241,(R Z6088 u70 70),Z2241,Z2241⟩,⟨(R u127 Z3163 127),Z6874,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z689,(R Z4761 u106 106),Z7792,Z689⟩,⟨Z1506,Z5531,Z1506,Z1506⟩,⟨(R (R Z2400 u106 106) u112 112),Z6288,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3294 127),(R (R Z6988 u70 70) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z922,(R (R Z4928 u76 76) u84 84),Z922,Z922⟩,⟨Z1826,Z5730,Z1826,Z1826⟩,⟨Z2750,Z6628,Z2750,Z2750⟩,⟨Z3553,Z7143,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R Z7187 u82 82),(R u65 Z24 65)⟩,⟨Z984,(R Z4977 u76 76),Z984,Z984⟩,⟨Z1899,Z5788,Z1899,Z1899⟩,⟨(R u63 Z2815 63),(R Z6691 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u22 Z259 22),Z3830,(R Z7332 u94 94),(R u22 Z259 22)⟩,⟨Z1268,(R (R Z5111 u48 48) u112 112),Z1268,Z1268⟩,⟨Z2107,Z5984,Z2107,Z2107⟩,⟨(R u127 Z3051 127),Z6784,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,(R (R Z4407 u48 48) u112 112),(R Z7641 u94 94),Z512⟩,⟨Z1398,(R Z5269 u84 84),Z1398,Z1398⟩,⟨Z2295,Z6151,Z2295,Z2295⟩,⟨Z3215,(R (R Z6901 u70 70) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z731 15),Z4848,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5569 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),Z6464,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,(R Z7030 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3691,(R Z7225 u82 82),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1070 u86 86),(R (R (R Z5008 u48 48) u76 76) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1926 40),(R Z5817 u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u40 Z2876 40),(R Z6716 u70 70),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3873,Z7390,(R u79 Z341 79)⟩,⟨Z1296,(R Z5158 u106 106),Z1296,Z1296⟩,⟨Z2143,(R Z6020 u116 116),Z2143,Z2143⟩,⟨Z3092,Z6823,Z3092,Z3092⟩⟩,⟨⟨Z586,Z4550,Z7681,Z586⟩,⟨Z1414,(R (R Z5297 u84 84) u106 106),Z1414,Z1414⟩,⟨Z2342,(R (R Z6190 u82 82) u94 94),Z2342,Z2342⟩,⟨(R u63 Z3241 63),(R Z6923 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4882,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u106 106) u114 114),(R (R Z5628 u48 48) u112 112),(R (R (R u98 (R Z1759 u97 97) 98) u106 106) u114 114),(R (R (R u98 (R Z1759 u97 97) 98) u106 106) u114 114)⟩,⟨(R u113 Z2636 113),(R Z6527 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,(R Z7052 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z139,Z3726,(R (R (R Z7245 u82 82) u94 94) u116 116),Z139⟩,⟨(R (R u22 Z1102 22) u24 24),(R (R (R Z5032 u48 48) u76 76) u112 112),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u40 Z1980 40),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u113 Z2955 113),(R Z6737 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4050 u76 76),(R Z7442 u94 94),(R u1 Z414 1)⟩,⟨Z1317,(R (R (R Z5218 u48 48) u84 84) u112 112),Z1317,Z1317⟩,⟨Z2218,(R Z6056 u70 70),Z2218,Z2218⟩,⟨(R Z3121 u116 116),Z6852,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4733 u76 76),(R Z7722 u94 94),(R u79 Z648 79)⟩,⟨Z1491,(R Z5492 u106 106),Z1491,Z1491⟩,⟨(R Z2369 u48 48),(R Z6231 u82 82),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3260 127),(R (R Z6971 u70 70) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4914 u76 76) u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1801,(R (R Z5683 u48 48) u112 112),Z1801,Z1801⟩,⟨(R u49 Z2712 49),Z6599,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3505,(R Z7115 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3771,(R Z7283 u82 82),(R Z190 u84 84)⟩,⟨(R u88 Z1218 88),(R Z5059 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 Z2040 40),Z5895,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3004,(R Z6760 u82 82),Z3004,Z3004⟩⟩,⟨⟨Z471,(R Z4210 u84 84),(R Z7579 u94 94),Z471⟩,⟨Z1370,(R (R (R Z5243 u48 48) u84 84) u112 112),Z1370,Z1370⟩,⟨Z2246,(R Z6096 u70 70),Z2246,Z2246⟩,⟨Z3175,(R Z6878 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z693,Z4766,Z7810,Z693⟩,⟨Z1510,(R (R Z5538 u48 48) u112 112),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6332,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3316 u112 112),(R Z7004 u70 70),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z943,(R (R (R (R Z4933 u48 48) u76 76) u84 84) u112 112),Z943,Z943⟩,⟨(R u40 Z1836 40),(R (R Z5739 u48 48) u112 112),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2767,Z6660,Z2767,Z2767⟩,⟨Z3570,Z7159,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7168,(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4962 u48 48) u76 76) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1853,Z5753,Z1853,Z1853⟩,⟨Z2781,Z6671,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z200 1),Z3797,(R Z7288 u82 82),(R u1 Z200 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5064 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R u40 Z2051 40) u48 48),Z5939,(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R (R Z3017 u106 106) u114 114),Z6767,(R (R Z3017 u106 106) u114 114),(R (R Z3017 u106 106) u114 114)⟩⟩,⟨⟨Z480,(R (R (R Z4238 u48 48) u84 84) u112 112),(R Z7586 u94 94),Z480⟩,⟨Z1382,(R Z5257 u84 84),Z1382,Z1382⟩,⟨Z2257,Z6108,Z2257,Z2257⟩,⟨Z3197,Z6883,Z3197,Z3197⟩⟩,⟨⟨Z704,(R (R Z4777 u84 84) u106 106),Z7836,Z704⟩,⟨(R u22 Z1515 22),Z5548,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2514 49),Z6420,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,(R Z7011 u70 70),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R Z7197 u82 82),(R u65 Z31 65)⟩,⟨(R Z992 u24 24),(R Z4988 u76 76),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1907,(R (R (R Z5798 u48 48) u106 106) u112 112),Z1907,Z1907⟩,⟨(R u127 Z2841 127),Z6699,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u22 Z267 22),Z3848,Z7341,(R u22 Z267 22)⟩,⟨Z1285,Z5128,Z1285,Z1285⟩,⟨Z2125,Z5996,Z2125,Z2125⟩,⟨(R u127 Z3063 127),(R Z6790 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4454 u48 48) u112 112),(R Z7657 u116 116),(R u79 Z551 79)⟩,⟨Z1403,(R Z5277 u84 84),Z1403,Z1403⟩,⟨Z2317,(R Z6160 u116 116),Z2317,Z2317⟩,⟨(R Z3226 u94 94),(R (R Z6908 u70 70) u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z738 15),Z4863,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1628 u24 24),(R (R Z5582 u48 48) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2550 49),(R Z6483 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,(R (R Z7035 u70 70) u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3699,(R Z7232 u82 82),(R u1 Z103 1)⟩,⟨(R u22 Z1081 22),(R Z5015 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u40 Z1938 40),Z5825,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2912,(R Z6723 u70 70),Z2912,Z2912⟩⟩,⟨⟨Z353,Z3879,Z7425,Z353⟩,⟨Z1301,(R Z5175 u106 106),Z1301,Z1301⟩,⟨Z2155,(R Z6031 u70 70),Z2155,Z2155⟩,⟨Z3097,Z6828,Z3097,Z3097⟩⟩,⟨⟨Z591,(R Z4649 u106 106),(R Z7686 u116 116),Z591⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R Z5308 u48 48) u84 84) u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2348,(R Z6204 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3249 127),(R Z6931 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4895,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R (R Z5647 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2665,Z6572,Z2665,Z2665⟩,⟨Z3458,Z7070,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z159,Z3737,(R Z7261 u82 82),Z159⟩,⟨(R u88 Z1156 88),(R (R Z5040 u76 76) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2022,(R (R Z5858 u48 48) u112 112),Z2022,Z2022⟩,⟨Z2968,(R Z6745 u116 116),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z440 65),Z4134,Z7464,(R u65 Z440 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5225 u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2229,(R Z6071 u70 70),Z2229,Z2229⟩,⟨(R u63 Z3128 63),Z6859,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4742 u76 76),(R (R Z7727 u94 94) u116 116),(R u79 Z660 79)⟩,⟨(R Z1496 u94 94),Z5512,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2384,(R Z6250 u94 94),Z2384,Z2384⟩,⟨(R u63 Z3266 63),(R (R Z6979 u70 70) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4920 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1814 u97 97),(R (R Z5703 u48 48) u112 112),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2732 113),Z6612,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3527,(R Z7122 u94 94),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R Z7176 u82 82),(R u1 Z9 1)⟩,⟨Z969,(R Z4968 u76 76),Z969,Z969⟩,⟨Z1873,(R Z5768 u106 106),Z1873,Z1873⟩,⟨(R Z2800 u114 114),(R Z6679 u116 116),(R Z2800 u114 114),(R Z2800 u114 114)⟩⟩,⟨⟨(R u65 Z232 65),Z3811,(R Z7292 u82 82),(R u65 Z232 65)⟩,⟨Z1236,(R Z5072 u84 84),Z1236,Z1236⟩,⟨Z2084,Z5960,Z2084,Z2084⟩,⟨(R u63 Z3024 63),Z6775,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z502,(R (R Z4354 u48 48) u112 112),(R Z7631 u116 116),Z502⟩,⟨Z1390,(R (R Z5261 u84 84) u106 106),Z1390,Z1390⟩,⟨(R Z2264 u48 48),(R Z6128 u94 94),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3201,(R (R Z6890 u70 70) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R Z720 u94 94),Z4816,Z7844,(R Z720 u94 94)⟩,⟨Z1519,(R (R Z5555 u48 48) u112 112),Z1519,Z1519⟩,⟨(R u113 Z2530 113),(R Z6440 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,(R Z7022 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R Z7201 u82 82),(R u1 Z37 1)⟩,⟨(R u22 Z1025 22),(R (R Z4995 u76 76) u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1917,(R (R Z5803 u48 48) u112 112),Z1917,Z1917⟩,⟨(R u127 Z2850 127),(R Z6707 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3860,(R Z7349 u94 94),(R u15 Z309 15)⟩,⟨Z1289,(R Z5141 u106 106),Z1289,Z1289⟩,⟨(R (R Z2133 u97 97) u106 106),Z6008,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3080,Z6810,Z3080,Z3080⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4498 u48 48) u112 112),Z7663,(R Z562 u76 76)⟩,⟨Z1407,(R Z5283 u84 84),Z1407,Z1407⟩,⟨Z2328,Z6168,Z2328,Z2328⟩,⟨(R u63 Z3232 63),(R (R Z6913 u70 70) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4872 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u88 Z1649 88),(R (R Z5604 u48 48) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2597 49),(R Z6504 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,(R Z7041 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3706,(R Z7236 u82 82),(R u65 Z117 65)⟩,⟨(R u22 Z1085 22),(R Z5020 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u98 Z1955 98),(R (R Z5833 u48 48) u112 112),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u49 Z2932 49),(R (R Z6728 u70 70) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u40 Z368 40),Z3883,Z7432,(R u40 Z368 40)⟩,⟨Z1305,(R (R Z5187 u48 48) u112 112),Z1305,Z1305⟩,⟨Z2189,(R Z6039 u70 70),Z2189,Z2189⟩,⟨Z3109,(R Z6834 u94 94),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4659 u48 48) u106 106) u112 112),(R Z7703 u94 94),(R u15 Z622 15)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5422,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2356,(R Z6215 u82 82),Z2356,Z2356⟩,⟨(R u127 Z3253 127),(R Z6938 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4904 u76 76) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1788,(R Z5656 u106 106),Z1788,Z1788⟩,⟨Z2669,Z6584,Z2669,Z2669⟩,⟨Z3488,(R Z7104 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z164,Z3745,(R Z7267 u82 82),Z164⟩,⟨(R u88 Z1162 88),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2028 u104 104),(R (R Z5865 u48 48) u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2984,(R Z6751 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4174 u48 48) u112 112),Z7485,(R u65 Z449 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5229 u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2237,(R Z6083 u70 70),Z2237,Z2237⟩,⟨(R u127 Z3153 127),Z6870,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z681,(R Z4751 u84 84),(R (R Z7731 u94 94) u116 116),Z681⟩,⟨Z1503,Z5521,Z1503,Z1503⟩,⟨(R (R Z2397 u106 106) u112 112),Z6276,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3273 63),(R (R Z6984 u70 70) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u22 Z877 22),(R (R Z4925 u76 76) u84 84),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u40 Z1823 40),Z5716,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2743 113),(R Z6620 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3538,(R Z7126 u94 94),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z7184 u82 82),(R u65 Z20 65)⟩,⟨Z978,(R Z4973 u76 76),Z978,Z978⟩,⟨Z1894,(R (R Z5783 u48 48) u112 112),Z1894,Z1894⟩,⟨(R (R Z2805 u86 86) u114 114),Z6684,(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩⟩,⟨⟨(R u65 Z239 65),Z3826,(R Z7304 u116 116),(R u65 Z239 65)⟩,⟨Z1262,Z5104,Z1262,Z1262⟩,⟨Z2102,(R Z5964 u82 82),Z2102,Z2102⟩,⟨(R u127 Z3045 127),Z6780,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4402,(R Z7638 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨Z1395,(R Z5266 u84 84),Z1395,Z1395⟩,⟨(R (R Z2292 u76 76) u106 106),Z6140,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3209,(R (R Z6898 u70 70) u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4834 u48 48) u112 112),(R Z7849 u116 116),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5565,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),Z6458,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3353,(R Z7027 u70 70),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R Z7222 u82 82),(R u1 Z43 1)⟩,⟨Z1064,(R Z5002 u76 76),Z1064,Z1064⟩,⟨(R Z1922 u97 97),(R (R Z5813 u48 48) u112 112),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u40 Z2862 40),(R Z6713 u70 70),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3864,Z7368,(R u79 Z334 79)⟩,⟨Z1293,(R Z5150 u106 106),Z1293,Z1293⟩,⟨Z2139,Z6015,Z2139,Z2139⟩,⟨Z3086,(R Z6818 u94 94),Z3086,Z3086⟩⟩,⟨⟨Z581,Z4522,Z7674,Z581⟩,⟨Z1411,(R Z5290 u84 84),Z1411,Z1411⟩,⟨Z2339,(R Z6184 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3237 63),(R Z6917 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4878,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5618 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6519 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3434,(R Z7049 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R (R Z7242 u82 82) u94 94),(R u65 Z128 65)⟩,⟨(R u22 Z1095 22),(R Z5026 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R (R Z5843 u48 48) u106 106) u112 112),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u113 Z2947 113),Z6732,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3998,(R Z7439 u94 94),(R (R Z401 u70 70) u104 104)⟩,⟨Z1310,Z5192,Z1310,Z1310⟩,⟨Z2212,(R Z6051 u70 70),Z2212,Z2212⟩,⟨(R Z3118 u116 116),(R Z6838 u94 94),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4714 u48 48) u112 112),(R Z7718 u94 94),(R u79 Z645 79)⟩,⟨Z1470,(R (R Z5469 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2366,(R (R Z6223 u82 82) u116 116),Z2366,Z2366⟩,⟨(R u127 Z3257 127),(R Z6944 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4911 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1798,Z5671,Z1798,Z1798⟩,⟨Z2673,(R Z6592 u116 116),Z2673,Z2673⟩,⟨Z3496,Z7109,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z174,Z3763,(R Z7271 u82 82),Z174⟩,⟨Z1181,(R (R (R Z5053 u48 48) u76 76) u112 112),Z1181,Z1181⟩,⟨(R u40 Z2034 40),Z5872,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2992,(R Z6756 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z459,(R Z4198 u84 84),Z7573,Z459⟩,⟨Z1364,(R Z5236 u84 84),Z1364,Z1364⟩,⟨Z2242,(R (R Z6091 u70 70) u116 116),Z2242,Z2242⟩,⟨(R u127 Z3164 127),(R Z6875 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z690,Z4762,(R Z7794 u116 116),Z690⟩,⟨Z1507,Z5532,Z1507,Z1507⟩,⟨Z2401,Z6292,Z2401,Z2401⟩,⟨(R u127 Z3295 127),(R (R (R Z6989 u70 70) u94 94) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z934,(R (R Z4929 u76 76) u84 84),Z934,Z934⟩,⟨Z1827,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1827,Z1827⟩,⟨Z2753,Z6655,Z2753,Z2753⟩,⟨Z3560,Z7148,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7190 u82 82),(R u65 Z25 65)⟩,⟨Z985,(R Z4978 u76 76),Z985,Z985⟩,⟨Z1900,(R (R Z5792 u48 48) u112 112),Z1900,Z1900⟩,⟨(R u63 Z2826 63),(R Z6692 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u22 Z261 22),Z3832,Z7334,(R u22 Z261 22)⟩,⟨Z1273,Z5112,Z1273,Z1273⟩,⟨Z2108,(R Z5986 u94 94),Z2108,Z2108⟩,⟨(R u127 Z3056 127),Z6785,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4418,(R Z7642 u94 94),(R u15 Z518 15)⟩,⟨Z1399,(R (R Z5270 u84 84) u106 106),Z1399,Z1399⟩,⟨Z2300,Z6152,Z2300,Z2300⟩,⟨Z3217,(R (R Z6902 u70 70) u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4855 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5571 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z6472,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,(R (R Z7031 u70 70) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3692,(R Z7226 u82 82),Z88⟩,⟨(R Z1071 u86 86),(R Z5010 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1927 40),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R Z2881 u24 24),(R Z6718 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),Z3874,(R Z7392 u116 116),(R u79 Z343 79)⟩,⟨Z1297,(R (R Z5161 u48 48) u112 112),Z1297,Z1297⟩,⟨Z2146,Z6023,Z2146,Z2146⟩,⟨Z3093,Z6824,Z3093,Z3093⟩⟩,⟨⟨Z587,(R (R Z4574 u48 48) u112 112),(R Z7682 u116 116),Z587⟩,⟨Z1421,(R (R (R Z5299 u48 48) u84 84) u112 112),Z1421,Z1421⟩,⟨Z2343,(R (R Z6192 u82 82) u94 94),Z2343,Z2343⟩,⟨(R u63 Z3242 63),(R Z6927 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R (R Z5634 u48 48) u106 106) u112 112),(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨(R Z2645 u116 116),(R Z6528 u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3452,Z7056,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3727,(R (R Z7246 u82 82) u94 94),Z141⟩,⟨Z1129,(R Z5033 u76 76),Z1129,Z1129⟩,⟨(R u40 Z1984 40),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2956 113),Z6739,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4066 u76 76),(R Z7443 u94 94),(R u1 Z415 1)⟩,⟨Z1318,(R Z5220 u84 84),Z1318,Z1318⟩,⟨Z2219,(R (R Z6058 u70 70) u94 94),Z2219,Z2219⟩,⟨(R Z3122 u116 116),(R Z6853 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4734 u76 76) u84 84),(R Z7723 u94 94),(R u79 Z656 79)⟩,⟨Z1492,(R (R Z5499 u48 48) u112 112),Z1492,Z1492⟩,⟨(R Z2370 u48 48),(R Z6232 u82 82),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3261 127),(R Z6973 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4916 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1808,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1808,Z1808⟩,⟨(R u49 Z2717 49),Z6600,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3506,Z7116,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3773,(R (R Z7284 u82 82) u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1228 88),(R Z5060 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u40 Z2042 40),Z5903,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R Z3012 u106 106) u114 114),(R (R Z6761 u82 82) u116 116),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨Z472,(R Z4215 u84 84),(R Z7580 u94 94),Z472⟩,⟨Z1371,(R Z5245 u84 84),Z1371,Z1371⟩,⟨Z2250,(R Z6099 u70 70),Z2250,Z2250⟩,⟨Z3177,Z6879,Z3177,Z3177⟩⟩,⟨⟨Z694,(R Z4770 u84 84),(R Z7815 u116 116),Z694⟩,⟨(R u22 Z1511 22),Z5540,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6344,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,(R Z7005 u70 70),Z3317,Z3317⟩⟩,⟨⟨Z960,(R (R Z4935 u76 76) u84 84),Z960,Z960⟩,⟨(R u40 Z1837 40),(R (R Z5743 u48 48) u112 112),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u22 Z2768 22),(R Z6663 u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3572,Z7162,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R Z7170 u116 116),(R u1 Z5 1)⟩,⟨(R Z965 u84 84),(R Z4963 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u98 Z1859 98),(R (R Z5757 u48 48) u112 112),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2782,Z6672,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z201 1),Z3799,(R Z7289 u82 82),(R u1 Z201 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5066 u84 84) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z5955 u70 70),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨Z3018,(R Z6768 u94 94),Z3018,Z3018⟩⟩,⟨⟨Z483,(R (R (R Z4239 u48 48) u84 84) u112 112),(R Z7587 u94 94),Z483⟩,⟨Z1387,(R Z5258 u84 84),Z1387,Z1387⟩,⟨Z2258,Z6120,Z2258,Z2258⟩,⟨Z3198,(R (R Z6884 u70 70) u82 82),Z3198,Z3198⟩⟩,⟨⟨Z710,(R Z4778 u84 84),Z7839,Z710⟩,⟨Z1516,Z5550,Z1516,Z1516⟩,⟨(R u49 Z2515 49),Z6431,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R Z7012 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3651,(R Z7198 u82 82),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z995 u24 24),(R Z4989 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1911,(R Z5800 u106 106),Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z6700,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z269,Z3854,Z7342,Z269⟩,⟨Z1286,(R (R Z5134 u48 48) u112 112),Z1286,Z1286⟩,⟨Z2128,Z5999,Z2128,Z2128⟩,⟨Z3068,Z6791,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z555 79),Z4458,Z7658,(R u79 Z555 79)⟩,⟨Z1404,(R Z5279 u84 84),Z1404,Z1404⟩,⟨Z2318,Z6163,Z2318,Z2318⟩,⟨(R Z3227 u94 94),(R (R Z6909 u70 70) u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4864 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,(R (R Z5583 u48 48) u112 112),Z1629,Z1629⟩,⟨Z2594,(R Z6484 u116 116),Z2594,Z2594⟩,⟨Z3412,(R Z7036 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3701,(R Z7233 u82 82),(R u1 Z104 1)⟩,⟨(R u22 Z1082 22),(R (R (R Z5017 u48 48) u76 76) u112 112),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u40 Z1939 40),(R (R Z5828 u48 48) u112 112),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u49 Z2920 49),(R Z6725 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u40 Z357 40),Z3880,Z7429,(R u40 Z357 40)⟩,⟨Z1302,(R Z5177 u106 106),Z1302,Z1302⟩,⟨(R Z2157 u34 34),(R Z6032 u70 70),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3100,(R Z6830 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z619 15),(R Z4651 u106 106),(R Z7700 u94 94),(R u15 Z619 15)⟩,⟨(R Z1442 u84 84),(R (R (R Z5309 u48 48) u84 84) u112 112),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2353,(R Z6211 u82 82),Z2353,Z2353⟩,⟨(R u127 Z3250 127),(R Z6934 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z758,(R (R Z4898 u48 48) u112 112),Z758,Z758⟩,⟨Z1783,(R (R Z5648 u48 48) u112 112),Z1783,Z1783⟩,⟨Z2666,Z6579,Z2666,Z2666⟩,⟨Z3463,(R Z7071 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z160,Z3738,(R (R Z7262 u82 82) u116 116),Z160⟩,⟨(R u88 Z1158 88),(R (R Z5041 u76 76) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2024 u104 104),(R (R Z5859 u48 48) u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2977,Z6746,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z441 65),Z4138,Z7479,(R u65 Z441 65)⟩,⟨(R Z1337 u94 94),(R Z5226 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2230,(R Z6072 u70 70),Z2230,Z2230⟩,⟨(R u63 Z3140 63),(R Z6860 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z669,(R Z4743 u76 76),(R Z7728 u94 94),Z669⟩,⟨(R Z1497 u94 94),Z5515,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2394,(R Z6252 u94 94),Z2394,Z2394⟩,⟨(R u63 Z3268 63),(R Z6980 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4922 u76 76) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1815 u97 97),(R (R Z5704 u48 48) u112 112),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2733 113),Z6615,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3528,(R Z7123 u94 94),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R (R Z7177 u82 82) u94 94),(R u1 Z12 1)⟩,⟨Z972,(R Z4969 u76 76),Z972,Z972⟩,⟨Z1887,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1887,Z1887⟩,⟨(R (R Z2801 u86 86) u114 114),(R Z6680 u116 116),(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩⟩,⟨⟨(R u65 Z233 65),Z3813,Z7295,(R u65 Z233 65)⟩,⟨Z1239,(R Z5095 u106 106),Z1239,Z1239⟩,⟨Z2086,(R Z5961 u82 82),Z2086,Z2086⟩,⟨(R u63 Z3025 63),(R Z6776 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4370,(R Z7634 u94 94),(R Z506 u76 76)⟩,⟨Z1392,(R Z5262 u84 84),Z1392,Z1392⟩,⟨Z2276,Z6135,Z2276,Z2276⟩,⟨Z3202,(R Z6895 u70 70),Z3202,Z3202⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4817,Z7845,(R (R Z721 u70 70) u94 94)⟩,⟨(R u22 Z1520 22),Z5558,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2531 113),Z6444,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,(R Z7023 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,(R Z7215 u82 82),(R u1 Z38 1)⟩,⟨(R u22 Z1026 22),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z1918 u97 97),(R (R Z5807 u48 48) u112 112),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u127 Z2852 127),(R Z6708 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3861,(R (R Z7350 u94 94) u116 116),(R u15 Z320 15)⟩,⟨Z1290,(R (R Z5144 u48 48) u112 112),Z1290,Z1290⟩,⟨(R (R Z2134 u97 97) u106 106),Z6011,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3082,Z6814,Z3082,Z3082⟩⟩,⟨⟨Z574,Z4502,(R Z7664 u116 116),Z574⟩,⟨Z1408,(R Z5284 u84 84),Z1408,Z1408⟩,⟨Z2329,(R Z6170 u82 82),Z2329,Z2329⟩,⟨(R u63 Z3233 63),(R (R (R Z6914 u70 70) u82 82) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4874,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u88 Z1650 88),Z5606,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2598 49),(R Z6514 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,(R (R Z7042 u82 82) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,(R Z7237 u82 82),(R u65 Z118 65)⟩,⟨(R u22 Z1086 22),(R (R Z5022 u76 76) u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u98 Z1956 98),(R (R Z5834 u48 48) u112 112),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u113 Z2940 113),(R Z6729 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3885,Z7433,(R Z374 u24 24)⟩,⟨Z1306,(R (R Z5188 u48 48) u112 112),Z1306,Z1306⟩,⟨Z2191,(R Z6040 u70 70),Z2191,Z2191⟩,⟨Z3110,(R Z6835 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4678 u48 48) u112 112),(R Z7707 u94 94),(R u15 Z631 15)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5427 u48 48) u112 112),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2357,(R Z6216 u82 82),Z2357,Z2357⟩,⟨(R u127 Z3254 127),(R Z6941 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4907 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1789,(R (R Z5659 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2670,Z6587,Z2670,Z2670⟩,⟨Z3489,Z7105,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z165,Z3746,(R Z7268 u82 82),Z165⟩,⟨Z1167,(R Z5050 u76 76),Z1167,Z1167⟩,⟨Z2029,(R (R Z5869 u48 48) u112 112),Z2029,Z2029⟩,⟨Z2987,(R Z6752 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z450 65),Z4178,(R Z7486 u116 116),(R u65 Z450 65)⟩,⟨Z1341,(R (R (R Z5231 u48 48) u84 84) u112 112),Z1341,Z1341⟩,⟨Z2238,(R Z6084 u70 70),Z2238,Z2238⟩,⟨(R u127 Z3154 127),(R Z6871 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z682,Z4754,(R Z7732 u94 94),Z682⟩,⟨Z1504,(R Z5525 u106 106),Z1504,Z1504⟩,⟨(R Z2398 u112 112),(R Z6283 u116 116),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3291 127),(R (R Z6986 u70 70) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z888,(R (R Z4926 u76 76) u84 84),Z888,Z888⟩,⟨(R u40 Z1824 40),(R (R Z5721 u48 48) u112 112),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2744 113),Z6623,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3540,(R Z7127 u94 94),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R (R Z7185 u82 82) u116 116),(R u65 Z21 65)⟩,⟨Z979,(R (R (R Z4975 u48 48) u76 76) u112 112),Z979,Z979⟩,⟨Z1896,(R (R Z5784 u48 48) u112 112),Z1896,Z1896⟩,⟨Z2806,Z6687,Z2806,Z2806⟩⟩,⟨⟨(R Z244 u70 70),Z3827,Z7305,(R Z244 u70 70)⟩,⟨Z1264,Z5105,Z1264,Z1264⟩,⟨Z2104,Z5968,Z2104,Z2104⟩,⟨(R u127 Z3049 127),Z6781,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4405 u48 48) u112 112),(R Z7639 u94 94),(R Z510 u106 106)⟩,⟨Z1396,(R Z5267 u84 84),Z1396,Z1396⟩,⟨(R (R Z2293 u76 76) u112 112),Z6147,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3211,(R Z6899 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z727 15),Z4838,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5566 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),Z6459,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,(R (R Z7028 u70 70) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R Z7223 u82 82),(R u65 Z63 65)⟩,⟨Z1065,(R Z5004 u76 76),Z1065,Z1065⟩,⟨(R Z1923 u97 97),Z5814,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u40 Z2865 40),(R (R Z6714 u70 70) u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3866,Z7388,(R u79 Z335 79)⟩,⟨Z1294,(R (R Z5153 u48 48) u112 112),Z1294,Z1294⟩,⟨Z2140,Z6016,Z2140,Z2140⟩,⟨Z3087,Z6820,Z3087,Z3087⟩⟩,⟨⟨Z583,Z4534,(R Z7679 u116 116),Z583⟩,⟨Z1412,(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),Z1412,Z1412⟩,⟨Z2340,(R Z6186 u82 82),Z2340,Z2340⟩,⟨(R u63 Z3238 63),(R Z6920 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4879 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5621 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6520 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3436,(R (R Z7050 u82 82) u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3724,(R (R Z7243 u82 82) u94 94),(R u65 Z129 65)⟩,⟨(R u22 Z1096 22),(R Z5027 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1977,(R Z5845 u106 106),Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z6733,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z4014,(R Z7440 u94 94),Z406⟩,⟨Z1311,(R Z5208 u84 84),Z1311,Z1311⟩,⟨Z2214,(R Z6052 u70 70),Z2214,Z2214⟩,⟨(R Z3119 u116 116),Z6848,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4718 u48 48) u112 112),(R Z7719 u94 94),(R u79 Z646 79)⟩,⟨Z1471,Z5479,Z1471,Z1471⟩,⟨Z2367,(R Z6227 u82 82),Z2367,Z2367⟩,⟨(R u127 Z3258 127),(R Z6945 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4912 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1799,(R (R Z5676 u48 48) u112 112),Z1799,Z1799⟩,⟨Z2700,Z6595,Z2700,Z2700⟩,⟨Z3498,Z7113,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z180,Z3765,(R Z7278 u82 82),Z180⟩,⟨(R u88 Z1216 88),(R Z5054 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u40 Z2036 40),Z5883,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2995,(R Z6758 u82 82),Z2995,Z2995⟩⟩,⟨⟨Z463,(R Z4202 u84 84),Z7576,Z463⟩,⟨Z1366,(R Z5237 u84 84),Z1366,Z1366⟩,⟨Z2244,(R (R Z6092 u70 70) u116 116),Z2244,Z2244⟩,⟨(R u127 Z3165 127),Z6876,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z691,Z4763,(R Z7805 u116 116),Z691⟩,⟨(R u22 Z1508 22),(R Z5535 u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6306 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3297 127),(R (R Z6990 u70 70) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z940,(R (R (R Z4930 u76 76) u84 84) u106 106),Z940,Z940⟩,⟨Z1828,(R Z5736 u106 106),Z1828,Z1828⟩,⟨(R u22 Z2757 22),Z6656,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3561,(R Z7149 u116 116),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R (R Z7191 u82 82) u94 94),(R u65 Z26 65)⟩,⟨Z986,(R Z4980 u76 76),Z986,Z986⟩,⟨Z1901,Z5793,Z1901,Z1901⟩,⟨(R u127 Z2834 127),Z6695,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z262,Z3842,Z7338,Z262⟩,⟨Z1274,Z5114,Z1274,Z1274⟩,⟨Z2109,(R Z5987 u94 94),Z2109,Z2109⟩,⟨(R u127 Z3057 127),Z6787,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4422,Z7654,(R u15 Z519 15)⟩,⟨Z1400,(R Z5271 u84 84),Z1400,Z1400⟩,⟨Z2312,Z6155,Z2312,Z2312⟩,⟨Z3220,(R (R Z6904 u70 70) u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z734 15),Z4857,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5573 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),Z6474,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3378,(R Z7032 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3694,(R (R Z7227 u82 82) u94 94),(R u1 Z91 1)⟩,⟨(R Z1072 u86 86),(R Z5011 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z1928 40),(R Z5820 u106 106),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u88 Z2889 88),(R Z6719 u70 70),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z344 79),Z3875,(R Z7395 u116 116),(R u79 Z344 79)⟩,⟨Z1298,(R (R Z5168 u48 48) u112 112),Z1298,Z1298⟩,⟨Z2148,Z6024,Z2148,Z2148⟩,⟨Z3094,Z6825,Z3094,Z3094⟩⟩,⟨⟨Z588,(R (R Z4606 u48 48) u112 112),Z7683,Z588⟩,⟨Z1424,(R Z5302 u84 84),Z1424,Z1424⟩,⟨Z2344,(R Z6199 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3244 63),(R Z6928 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4887 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),(R Z5636 u106 106),(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨Z2656,(R Z6531 u94 94),Z2656,Z2656⟩,⟨Z3454,(R Z7057 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z146,Z3729,(R (R Z7247 u82 82) u94 94),Z146⟩,⟨(R Z1151 u24 24),(R Z5034 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2015,(R (R (R Z5849 u48 48) u106 106) u112 112),Z2015,Z2015⟩,⟨(R u113 Z2958 113),Z6740,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4070 u76 76),Z7457,(R u1 Z426 1)⟩,⟨Z1324,(R Z5222 u84 84),Z1324,Z1324⟩,⟨Z2223,(R (R Z6060 u70 70) u94 94),Z2223,Z2223⟩,⟨(R Z3123 u116 116),Z6854,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4737 u76 76),(R (R Z7724 u94 94) u116 116),(R u79 Z657 79)⟩,⟨Z1493,Z5506,Z1493,Z1493⟩,⟨(R Z2372 u48 48),Z6234,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3263 127),(R Z6974 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1809,(R (R Z5694 u48 48) u112 112),Z1809,Z1809⟩,⟨(R u49 Z2719 49),Z6607,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3510,Z7117,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3793,(R Z7285 u82 82),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5061 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u40 Z2043 40),Z5907,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z3013 u114 114),(R Z6762 u82 82),(R Z3013 u114 114),(R Z3013 u114 114)⟩⟩,⟨⟨Z474,(R Z4218 u84 84),(R Z7583 u94 94),Z474⟩,⟨Z1375,(R Z5247 u84 84),Z1375,Z1375⟩,⟨Z2251,(R Z6100 u70 70),Z2251,Z2251⟩,⟨Z3194,Z6880,Z3194,Z3194⟩⟩,⟨⟨Z695,(R Z4773 u84 84),(R Z7816 u116 116),Z695⟩,⟨Z1512,Z5541,Z1512,Z1512⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6404,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,(R (R Z7006 u70 70) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z961,(R (R Z4936 u76 76) u84 84),Z961,Z961⟩,⟨Z1838,(R (R Z5747 u48 48) u112 112),Z1838,Z1838⟩,⟨(R u22 Z2769 22),(R Z6664 u116 116),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3575,Z7163,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,(R Z7173 u82 82),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z4966 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5763,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2787,Z6675,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z207 1),Z3800,(R (R Z7290 u82 82) u116 116),(R u1 Z207 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R Z5069 u48 48) u84 84) u112 112),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u40 Z2053 40),(R Z5956 u70 70),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u63 Z3019 63),Z6773,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z484,(R Z4242 u84 84),Z7626,Z484⟩,⟨Z1388,(R Z5259 u84 84),Z1388,Z1388⟩,⟨Z2262,Z6123,Z2262,Z2262⟩,⟨Z3199,(R Z6885 u70 70),Z3199,Z3199⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R (R Z4780 u48 48) u84 84) u112 112),(R Z7840 u116 116),(R (R Z718 u70 70) u94 94)⟩,⟨(R u22 Z1517 22),Z5551,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2518 49),Z6436,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R (R Z7013 u70 70) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3661,(R (R Z7199 u82 82) u116 116),Z35⟩,⟨(R Z996 u24 24),(R Z4991 u76 76),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1912,(R Z5801 u106 106),Z1912,Z1912⟩,⟨(R u127 Z2847 127),(R Z6703 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z3858,(R Z7344 u94 94),Z300⟩,⟨Z1287,Z5135,Z1287,Z1287⟩,⟨(R (R Z2130 u97 97) u106 106),Z6000,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z3071,Z6792,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z556 79),Z4466,Z7659,(R u79 Z556 79)⟩,⟨Z1405,(R (R (R Z5281 u48 48) u84 84) u112 112),Z1405,Z1405⟩,⟨Z2319,Z6164,Z2319,Z2319⟩,⟨(R Z3228 u94 94),(R (R Z6911 u70 70) u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z742 79),Z4868,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1630 u24 24),(R Z5591 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2595 49),(R Z6499 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3415,(R Z7037 u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3703,(R Z7234 u82 82),(R u65 Z115 65)⟩,⟨(R u22 Z1083 22),(R Z5018 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u40 Z1940 40),Z5829,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u49 Z2921 49),(R Z6726 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u40 Z360 40),Z3881,Z7430,(R u40 Z360 40)⟩,⟨Z1303,(R (R Z5179 u48 48) u112 112),Z1303,Z1303⟩,⟨(R Z2158 u34 34),(R (R Z6035 u70 70) u82 82),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3101,(R Z6831 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4657 u48 48) u106 106) u112 112),(R Z7701 u94 94),(R u15 Z620 15)⟩,⟨(R Z1443 u76 76),(R Z5310 u84 84),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2354,(R Z6212 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3251 127),(R (R Z6935 u70 70) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4899 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1786,Z5650,Z1786,Z1786⟩,⟨Z2667,Z6580,Z2667,Z2667⟩,⟨Z3465,(R Z7096 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z161,Z3739,(R Z7263 u82 82),Z161⟩,⟨(R u88 Z1159 88),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2025 u104 104),(R (R Z5863 u48 48) u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2978,(R Z6748 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),Z4142,Z7481,(R u65 Z446 65)⟩,⟨(R Z1338 u82 82),(R Z5227 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2231,(R Z6079 u70 70),Z2231,Z2231⟩,⟨(R u127 Z3151 127),Z6861,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z671,(R (R (R Z4747 u48 48) u76 76) u112 112),(R Z7729 u94 94),Z671⟩,⟨Z1499,(R (R Z5517 u48 48) u112 112),Z1499,Z1499⟩,⟨(R (R Z2395 u106 106) u112 112),Z6260,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3269 63),(R Z6981 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4923 u76 76) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1817 u97 97),(R (R Z5713 u48 48) u112 112),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2738 113),Z6616,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3531,(R Z7124 u94 94),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z7180 u82 82),(R u1 Z18 1)⟩,⟨Z973,(R Z4970 u76 76),Z973,Z973⟩,⟨Z1892,(R (R Z5775 u48 48) u112 112),Z1892,Z1892⟩,⟨(R (R Z2802 u86 86) u114 114),Z6682,(R (R Z2802 u86 86) u114 114),(R (R Z2802 u86 86) u114 114)⟩⟩,⟨⟨(R u65 Z237 65),Z3814,(R Z7296 u94 94),(R u65 Z237 65)⟩,⟨Z1259,Z5100,Z1259,Z1259⟩,⟨Z2093,(R Z5962 u82 82),Z2093,Z2093⟩,⟨(R u63 Z3035 63),Z6777,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4374,(R Z7635 u94 94),(R (R Z507 u76 76) u106 106)⟩,⟨Z1393,(R Z5263 u84 84),Z1393,Z1393⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6136,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3203,(R Z6896 u70 70),Z3203,Z3203⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z4822 u48 48) u112 112),(R Z7846 u116 116),(R (R Z722 u70 70) u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5559 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),Z6448,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3351,(R (R Z7024 u70 70) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,(R (R Z7216 u82 82) u94 94),(R u1 Z40 1)⟩,⟨(R u22 Z1027 22),(R Z4999 u76 76),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z1919 u97 97),(R (R Z5811 u48 48) u112 112),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2855,Z6711,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z328 79),Z3862,(R Z7351 u94 94),(R u79 Z328 79)⟩,⟨Z1291,Z5147,Z1291,Z1291⟩,⟨(R Z2135 u97 97),Z6012,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3084,(R Z6815 u116 116),Z3084,Z3084⟩⟩,⟨⟨Z579,Z4510,Z7665,Z579⟩,⟨Z1409,(R Z5286 u84 84),Z1409,Z1409⟩,⟨Z2330,(R Z6172 u82 82),Z2330,Z2330⟩,⟨(R u63 Z3234 63),(R (R Z6915 u70 70) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4876 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1655 u94 94),Z5611,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2610 49),(R Z6515 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,(R Z7045 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R (R Z7239 u82 82) u94 94),(R u65 Z126 65)⟩,⟨(R u22 Z1093 22),(R Z5024 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1958,Z5835,Z1958,Z1958⟩,⟨(R u113 Z2943 113),(R Z6730 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z385 88),(R Z3982 u84 84),(R Z7435 u94 94),(R u88 Z385 88)⟩,⟨Z1307,(R (R Z5189 u48 48) u112 112),Z1307,Z1307⟩,⟨Z2210,(R Z6043 u70 70),Z2210,Z2210⟩,⟨Z3113,(R (R Z6836 u94 94) u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4694 u48 48) u112 112),(R (R Z7709 u94 94) u116 116),(R u15 Z633 15)⟩,⟨Z1447,(R Z5447 u106 106),Z1447,Z1447⟩,⟨Z2358,(R Z6219 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3255 127),(R Z6942 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4909 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1796,Z5662,Z1796,Z1796⟩,⟨Z2671,Z6588,Z2671,Z2671⟩,⟨Z3493,Z7106,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z166,Z3747,(R (R Z7269 u82 82) u116 116),Z166⟩,⟨Z1168,(R (R (R Z5051 u48 48) u76 76) u112 112),Z1168,Z1168⟩,⟨(R u40 Z2031 40),(R (R Z5870 u48 48) u112 112),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2989,(R (R Z6753 u82 82) u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z452 65),Z4182,Z7488,(R u65 Z452 65)⟩,⟨Z1343,(R Z5232 u84 84),Z1343,Z1343⟩,⟨Z2240,(R Z6087 u70 70),Z2240,Z2240⟩,⟨(R u127 Z3162 127),Z6873,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z688,Z4758,(R Z7788 u116 116),Z688⟩,⟨(R u22 Z1505 22),(R (R Z5528 u48 48) u112 112),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2399 u106 106),Z6286,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3292 127),(R (R Z6987 u70 70) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z917,(R (R Z4927 u76 76) u84 84),Z917,Z917⟩,⟨(R u40 Z1825 40),(R (R Z5728 u48 48) u112 112),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2745 113),Z6627,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3542,Z7141,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R Z7186 u82 82),(R u65 Z22 65)⟩,⟨Z980,(R Z4976 u76 76),Z980,Z980⟩,⟨Z1897,(R (R Z5785 u48 48) u112 112),Z1897,Z1897⟩,⟨(R u63 Z2814 63),Z6688,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u22 Z255 22),Z3829,(R Z7321 u94 94),(R u22 Z255 22)⟩,⟨Z1265,(R Z5108 u106 106),Z1265,Z1265⟩,⟨Z2105,Z5982,Z2105,Z2105⟩,⟨(R u127 Z3050 127),(R Z6782 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4406 u48 48) u112 112),(R (R Z7640 u94 94) u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨Z1397,(R Z5268 u84 84),Z1397,Z1397⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6148,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3214,(R Z6900 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4845 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5568 u48 48) u106 106) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),Z6460,(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,⟨Z3359,(R Z7029 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3690,(R (R Z7224 u82 82) u116 116),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1069,(R (R Z5005 u76 76) u106 106),Z1069,Z1069⟩,⟨Z1924,Z5816,Z1924,Z1924⟩,⟨(R u40 Z2871 40),(R Z6715 u70 70),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3868,(R Z7389 u116 116),(R u79 Z340 79)⟩,⟨Z1295,Z5156,Z1295,Z1295⟩,⟨Z2142,(R Z6019 u116 116),Z2142,Z2142⟩,⟨Z3091,Z6821,Z3091,Z3091⟩⟩,⟨⟨Z585,(R (R Z4538 u48 48) u112 112),Z7680,Z585⟩,⟨Z1413,(R (R Z5296 u84 84) u106 106),Z1413,Z1413⟩,⟨Z2341,(R Z6188 u82 82),Z2341,Z2341⟩,⟨(R u63 Z3239 63),(R (R Z6921 u70 70) u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4880,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u98 Z1751 98),Z5623,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2635 113),(R (R Z6524 u94 94) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3437,(R Z7051 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3725,(R (R Z7244 u82 82) u94 94),(R u65 Z130 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z5029 u76 76) u106 106),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u40 Z1978 40),(R Z5846 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2953 113),Z6736,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4034 u48 48) u112 112),(R (R Z7441 u94 94) u116 116),(R u1 Z411 1)⟩,⟨Z1314,(R Z5214 u84 84),Z1314,Z1314⟩,⟨Z2217,(R Z6054 u70 70),Z2217,Z2217⟩,⟨Z3120,Z6851,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z647 79),Z4726,(R Z7721 u94 94),(R u79 Z647 79)⟩,⟨Z1490,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1490,Z1490⟩,⟨Z2368,(R Z6228 u82 82),Z2368,Z2368⟩,⟨(R u127 Z3259 127),(R (R Z6960 u70 70) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4913 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1800,Z5679,Z1800,Z1800⟩,⟨(R u49 Z2706 49),Z6596,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3500,Z7114,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3767,(R Z7281 u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1217 88),(R Z5056 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u40 Z2037 40),Z5890,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2998,(R Z6759 u82 82),Z2998,Z2998⟩⟩,⟨⟨Z469,(R Z4206 u84 84),Z7577,Z469⟩,⟨Z1369,(R Z5238 u84 84),Z1369,Z1369⟩,⟨Z2245,(R Z6095 u70 70),Z2245,Z2245⟩,⟨(R u127 Z3166 127),Z6877,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z692,(R (R Z4764 u48 48) u112 112),(R Z7809 u116 116),Z692⟩,⟨(R u22 Z1509 22),Z5536,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6330,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3299 127),(R (R Z6991 u70 70) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z941,(R (R Z4932 u76 76) u84 84),Z941,Z941⟩,⟨(R u40 Z1835 40),(R Z5737 u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u22 Z2766 22),Z6659,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3566,Z7158,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,(R Z7193 u82 82),(R u65 Z28 65)⟩,⟨Z990,(R Z4981 u76 76),Z990,Z990⟩,⟨Z1905,Z5794,Z1905,Z1905⟩,⟨(R u127 Z2837 127),Z6696,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u22 Z263 22),Z3843,Z7339,(R u22 Z263 22)⟩,⟨Z1282,(R Z5120 u106 106),Z1282,Z1282⟩,⟨Z2121,(R Z5988 u94 94),Z2121,Z2121⟩,⟨(R u127 Z3061 127),Z6788,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4426,Z7655,(R u15 Z531 15)⟩,⟨Z1401,(R (R (R Z5273 u48 48) u84 84) u112 112),Z1401,Z1401⟩,⟨Z2313,Z6156,Z2313,Z2313⟩,⟨Z3224,(R (R Z6905 u70 70) u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z735 15),Z4858,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1606,(R (R Z5577 u48 48) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z6476,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R Z7033 u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3696,(R Z7229 u82 82),(R u1 Z92 1)⟩,⟨(R Z1074 u86 86),(R Z5012 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1933,(R Z5821 u106 106),Z1933,Z1933⟩,⟨(R u88 Z2900 88),(R (R Z6720 u70 70) u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3876,(R Z7396 u116 116),(R u79 Z346 79)⟩,⟨Z1299,(R Z5173 u106 106),Z1299,Z1299⟩,⟨Z2149,Z6027,Z2149,Z2149⟩,⟨Z3095,(R Z6826 u116 116),Z3095,Z3095⟩⟩,⟨⟨Z589,(R (R Z4634 u48 48) u112 112),Z7684,Z589⟩,⟨Z1427,(R (R (R Z5303 u48 48) u84 84) u112 112),Z1427,Z1427⟩,⟨Z2345,(R Z6200 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3247 63),(R (R Z6929 u70 70) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4890 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R u98 (R Z1762 u97 97) 98) u106 106) u114 114),(R (R Z5639 u48 48) u112 112),(R (R (R u98 (R Z1762 u97 97) 98) u106 106) u114 114),(R (R (R u98 (R Z1762 u97 97) 98) u106 106) u114 114)⟩,⟨Z2660,(R Z6532 u94 94),Z2660,Z2660⟩,⟨Z3455,Z7064,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z152,Z3732,(R Z7257 u82 82),Z152⟩,⟨(R Z1153 u24 24),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2016,(R (R Z5853 u48 48) u112 112),Z2016,Z2016⟩,⟨Z2961,Z6742,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4106 u48 48) u76 76) u112 112),(R Z7458 u116 116),(R u65 Z434 65)⟩,⟨Z1330,(R Z5223 u84 84),Z1330,Z1330⟩,⟨Z2224,(R Z6067 u70 70),Z2224,Z2224⟩,⟨Z3124,Z6855,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z658 79),(R Z4740 u76 76),(R Z7725 u94 94),(R u79 Z658 79)⟩,⟨(R Z1494 u94 94),Z5510,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2382,Z6244,Z2382,Z2382⟩,⟨Z3264,(R Z6977 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4918 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1812 u97 97),(R (R Z5698 u48 48) u112 112),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2727 113),Z6608,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3512,(R Z7119 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3794,(R Z7286 u82 82),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5062 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u40 Z2046 40),(R Z5911 u94 94),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R (R Z3015 u106 106) u114 114),(R Z6763 u82 82),(R (R Z3015 u106 106) u114 114),(R (R Z3015 u106 106) u114 114)⟩⟩,⟨⟨Z475,(R Z4234 u84 84),(R Z7584 u94 94),Z475⟩,⟨Z1376,(R Z5253 u84 84),Z1376,Z1376⟩,⟨Z2252,(R Z6103 u82 82),Z2252,Z2252⟩,⟨Z3195,(R Z6881 u116 116),Z3195,Z3195⟩⟩,⟨⟨Z696,(R Z4774 u84 84),Z7833,Z696⟩,⟨Z1513,(R Z5544 u106 106),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6408 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3319,(R Z7007 u70 70),Z3319,Z3319⟩⟩,⟨⟨Z962,(R Z4952 u76 76),Z962,Z962⟩,⟨(R u98 Z1846 98),(R (R Z5748 u48 48) u112 112),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u22 Z2773 22),Z6667,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3577,Z7165,Z3577,Z3577⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39350 ok39350)
