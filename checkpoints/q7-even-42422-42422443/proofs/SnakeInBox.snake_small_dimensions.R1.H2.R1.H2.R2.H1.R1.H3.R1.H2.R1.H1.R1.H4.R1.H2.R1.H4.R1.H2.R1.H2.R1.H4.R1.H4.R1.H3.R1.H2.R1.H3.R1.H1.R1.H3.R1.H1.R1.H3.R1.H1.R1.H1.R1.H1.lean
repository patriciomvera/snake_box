import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s31818 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 90166933291044) (lf 57349)) (node (lf 58827831894059) (lf 13825114190) (lf 58827831894059) (lf 58827831894059)) (node (lf 62127843434513) (lf 134155384815628) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023655) (lf 74772159496200) (lf 2023655) (lf 2023655))) (node (node (lf 900799099506311300) (lf 138553498820732) (lf 828755795293700138) (lf 900799099506311300)) (node (lf 33538930286629) (lf 8855419039062914973748) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825608357357961290) (lf 105014367158308) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105595) (lf 90163980304396) (lf 2105595) (lf 2105595))) (node (node (lf 810733704834072708) (lf 123157516566552) (lf 101162049568824) (lf 810733704834072708)) (node (lf 1126004372998013082) (lf 981902379933450326) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942147) (lf 882810542673657912) (lf 942147) (lf 942147)) (node (lf 3490079) (lf 1098993765584617484) (lf 3490079) (lf 3490079))) (node (node (lf 221199) (lf 123158993797148) (lf 134148204068924) (lf 221199)) (node (lf 118211393167559) (lf 105013293678600) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639371844329750628) (lf 111063493050442) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3211601) (lf 134150351650876) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1138823) (lf 11678277678) (lf 990882084149657636) (lf 1138823)) (node (lf 61026049810471) (lf 7084360467899201519662) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410953375891) (lf 9932890192) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753999134904) (lf 7231862342004387381256) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 15944059559941) (lf 9664364560) (lf 7453376411968333201450) (lf 15944059559941)) (node (lf 1098979476296319140) (lf 112163609329722) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029609626) (lf 1004413778718703654) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067521) (lf 93463857414156) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429905047) (lf 100066027552796) (lf 8117477220718175928376) (lf 14429905047)) (node (lf 1564735) (lf 131955086458964) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 6375997500) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 90169886441508) (lf 3457327) (lf 3457327))) (node (node (lf 1564815) (lf 138550143057966) (lf 8117540277710028996676) (lf 1564815)) (node (lf 119310502125705) (lf 74773770788872) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911023) (lf 14966128720) (lf 16040911023) (lf 16040911023)) (node (lf 3277145) (lf 972888580119265354) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000343173) (lf 112163273736244) (lf 7231952430489609371686) (lf 10000343173)) (node (lf 131954281660560) (lf 1008908583192444980) (lf 131954281660560) (lf 131954281660560)) (node (lf 12544308438262711230546) (lf 14966489196) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16846250203) (lf 8117396129536604045320) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745222791) (lf 1080943082922999824) (lf 828760194950823986) (lf 11745222791)) (node (lf 135802102669479) (lf 1135017070146060352) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218701) (lf 1004413778987139114) (lf 139103322218701) (lf 139103322218701)) (node (lf 3252619) (lf 972878680487821324) (lf 3252619) (lf 3252619))) (node (node (lf 6107127827) (lf 7084360458003596869660) (lf 990893080339775544) (lf 6107127827)) (node (lf 12953526433) (lf 8043744299713359953998) (lf 12953526433) (lf 12953526433)) (node (lf 7449944167) (lf 909834883244310596) (lf 7449944167) (lf 7449944167)) (node (lf 3326269) (lf 93468421324842) (lf 3326269) (lf 3326269))) (node (node (lf 303139) (lf 12214501430) (lf 111057922818122) (lf 303139)) (node (lf 129207314784459) (lf 105014769303564) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577896691) (lf 1099000918718709842) (lf 16577896691) (lf 16577896691)) (node (lf 3228003) (lf 120956212019292) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11208351879) (lf 117661435977814) (lf 7969885243834116915238) (lf 11208351879)) (node (lf 102816619585683) (lf 123158725558324) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191327264458147414166) (lf 891802892548751396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329235005) (lf 74774039101448) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3422740499) (lf 688152) (lf 909824986633027634) (lf 3422740499)) (node (lf 106115288719541) (lf 1135030264285593664) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827031) (lf 1004410480989077554) (lf 1827031) (lf 1827031)) (node (lf 3293453) (lf 107759387836428) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569869) (lf 8855274910680699322396) (lf 972888576092618812) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 8855419057754612645974) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 197919610052710) (lf 1004413780866187334) (lf 197919610052710) (lf 197919610052710)) (node (lf 3211591) (lf 891813891221798968) (lf 3211591) (lf 3211591))) (node (node (lf 1026919682161262724) (lf 15033958464) (lf 134148204068944) (lf 1026919682161262724)) (node (lf 120960038027460) (lf 14965932044) (lf 120960038027460) (lf 120960038027460)) (node (lf 13724936101522781667380) (lf 1098999263142862940) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 3375473) (lf 801730898994544676) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548869) (lf 3441023) (lf 882795693897973796) (lf 548869)) (node (lf 10994736881380117200906) (lf 14630469716) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 184725470322704) (lf 122606687780902) (lf 184725470322704) (lf 184725470322704)) (node (lf 16577880247) (lf 801722106659618824) (lf 16577880247) (lf 16577880247))) (node (node (lf 109960827576452) (lf 123154966183952) (lf 828755797172748330) (lf 109960827576452)) (node (lf 11363716799950966136882) (lf 7084387493895012302902) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 138003542139091) (lf 90167202013220) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105535) (lf 90166933094412) (lf 2105535) (lf 2105535))) (node (node (lf 810733704834072708) (lf 113263120072728) (lf 882806687403638840) (lf 810733704834072708)) (node (lf 68723839311931) (lf 1080983770759037018) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 972882535221231672) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 134148204068876) (lf 3227941) (lf 3227941))) (node (node (lf 1319067) (lf 8855364982673246896156) (lf 891820485338775620) (lf 1319067)) (node (lf 118210990497927) (lf 860280996443275272) (lf 118210990497927) (lf 118210990497927)) (node (lf 1957999) (lf 122609103372362) (lf 1957999) (lf 1957999)) (node (lf 3342673) (lf 945863683820109892) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204363) (lf 1638467) (lf 8117540260117842952228) (lf 1204363)) (node (lf 11745452175) (lf 1008911881324724270) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970752647314) (lf 122609640570962) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 140753864687800) (lf 6789167505832317108232) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 1206980094371930122) (lf 7084360451406527102992) (lf 909820590465564714) (lf 1206980094371930122)) (node (lf 1499191) (lf 123158994042938) (lf 1499191) (lf 1499191)) (node (lf 51133398294557) (lf 1004423674323501094) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050849) (lf 97860561813516) (lf 17249050849) (lf 17249050849))) (node (node (lf 48932092846089) (lf 13691486236) (lf 972878680488017976) (lf 48932092846089)) (node (lf 516143) (lf 1080981572004216918) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 118760074313788) (lf 7047258149) (lf 7047258149)) (node (lf 3277107) (lf 828753600833847334) (lf 3277107) (lf 3277107))) (node (node (lf 2214830097) (lf 13423247412) (lf 1098986069003403332) (lf 2214830097)) (node (lf 110514207752328) (lf 122604674187272) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129856946281) (lf 134153237332048) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473755) (lf 120956211920976) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 1135006070465912884) (lf 7969822193439333613606) (lf 13221666949)) (node (lf 32439150206995) (lf 7600923348458071916596) (lf 32439150206995) (lf 32439150206995)) (node (lf 65426781003847) (lf 860278799299035172) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072701) (lf 882780298319200264) (lf 2072701) (lf 2072701))) (node (node (lf 1187857) (lf 810733698323546136) (lf 972875381952970802) (lf 1187857)) (node (lf 9076653869361651925142) (lf 123158994092096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520908) (lf 972882534281707562) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3318163) (lf 107756703416332) (lf 3318163) (lf 3318163))) (node (node (lf 10537361547) (lf 810733700471226396) (lf 1098979471933669432) (lf 10537361547)) (node (lf 565315) (lf 8855419053356566134862) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 945863686705791044) (lf 7986798631) (lf 7986798631)) (node (lf 3440961) (lf 882803393432158258) (lf 3440961) (lf 3440961))) (node (node (lf 1351843) (lf 105565599039546) (lf 9002983996548232970314) (lf 1351843)) (node (lf 120410416439435) (lf 122607492284428) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880275) (lf 118754235899992) (lf 16577880275) (lf 16577880275)) (node (lf 3211625) (lf 134150351650920) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13356032135) (lf 138552156323875) (lf 91266713518118) (lf 13356032135)) (node (lf 6863008549520194945170) (lf 963882482523619380) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777753) (lf 1004413778584485924) (lf 1777753) (lf 1777753)) (node (lf 139105067245789) (lf 97866467393548) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10134659219) (lf 16107044888) (lf 97863514849330) (lf 10134659219)) (node (lf 105565532897460) (lf 117661436018774) (lf 105565532897460) (lf 105565532897460)) (node (lf 1153045214564942040) (lf 1004418177570586674) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375385) (lf 108858899480588) (lf 3375385) (lf 3375385))) (node (node (lf 10478164998020038606860) (lf 864776895999770652) (lf 120952453726268) (lf 10478164998020038606860)) (node (lf 125907840311429) (lf 1080987070501879898) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742763) (lf 1004423676470984774) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 990893083024130104) (lf 3342663) (lf 3342663))) (node (node (lf 56628003266567) (lf 13826064462) (lf 118754504409176) (lf 56628003266567)) (node (lf 61028197556295) (lf 118760074313740) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980549875) (lf 14966161512) (lf 16980549875) (lf 16980549875)) (node (lf 3195253) (lf 7305739405685070168100) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 548875) (lf 13423370264) (lf 891802891542118436) (lf 548875)) (node (lf 12550758539) (lf 119861129461846) (lf 12550758539) (lf 12550758539)) (node (lf 50033618214931) (lf 122607493087282) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577896665) (lf 81372987916296) (lf 16577896665) (lf 16577896665))) (node (node (lf 5033271307) (lf 7895909104260166680592) (lf 972870983906459690) (lf 5033271307)) (node (lf 99517816152213) (lf 963880283634581558) (lf 99517816152213) (lf 99517816152213)) (node (lf 138003542139035) (lf 1099000915631702052) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056383) (lf 909818389160312844) (lf 2056383) (lf 2056383))) (node (node (lf 3691192343) (lf 138551887888408) (lf 7453376419664914595896) (lf 3691192343)) (node (lf 35738221977629) (lf 113263388557390) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925351) (lf 122607895412792) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 828752501322219556) (lf 3162407) (lf 3162407))) (node (node (lf 1826977) (lf 1008923974744850460) (lf 945863679390908484) (lf 1826977)) (node (lf 127008023044231) (lf 1004411577682149384) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449731119) (lf 115455096930384) (lf 7449731119) (lf 7449731119)) (node (lf 3277139) (lf 107762072518724) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7158066364012550996100) (lf 688163) (lf 1098968476817391652) (lf 7158066364012550996100)) (node (lf 131403384971431) (lf 7084369478396991160372) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610195) (lf 122610043224152) (lf 64327403610195) (lf 64327403610195)) (node (lf 8389615675) (lf 6789203534629336137736) (lf 8389615675) (lf 8389615675))) (node (node (lf 3154255887) (lf 112159850397712) (lf 93465736773674) (lf 3154255887)) (node (lf 65424633258023) (lf 1008923976758116410) (lf 65424633258023) (lf 65424633258023)) (node (lf 1567303803656110108) (lf 105014501408806) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2105537) (lf 97863514603532) (lf 2105537) (lf 2105537))) (node (node (lf 10330573028832560988168) (lf 119857237147676) (lf 1098979471933440056) (lf 10330573028832560988168)) (node (lf 1564847) (lf 131956429389936) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 14966128700) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 972868788909965350) (lf 3424567) (lf 3424567))) (node (node (lf 4362346513) (lf 119858847760436) (lf 990900775847329862) (lf 4362346513)) (node (lf 58829979639883) (lf 12819005452) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323209296) (lf 972892981051457618) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3244381) (lf 972892978165776466) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1543577607) (lf 963877535526600768) (lf 91264834306086) (lf 1543577607)) (node (lf 92487031319406406334308386) (lf 1008911881727377460) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 119311441748167) (lf 1004400584444756004) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732019293) (lf 74773770502152) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 18143082815497) (lf 123155771523096) (lf 882803388868755506) (lf 18143082815497)) (node (lf 35737953558581) (lf 1008919579114192960) (lf 35737953558581) (lf 35737953558581)) (node (lf 1135028616763637916) (lf 105014769844266) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3211529) (lf 115454224334860) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 9297969746852769595420) (lf 990899676335603772) (lf 14698111123)) (node (lf 1614019) (lf 981902372551442516) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 107759119622212) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 945853788215459890) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 131953878499386) (lf 1098993765584617552) (lf 1351717)) (node (lf 8634004080183119200394) (lf 107764957872140) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16309182643) (lf 122610042896472) (lf 16309182643) (lf 16309182643)) (node (lf 3342697) (lf 7305658340891777351716) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13745036271621) (lf 123159128334414) (lf 7231925411090868355114) (lf 13745036271621)) (node (lf 8929061901273685835922) (lf 927840484922605620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709622509769) (lf 122606553006116) (lf 123709622509769) (lf 123709622509769)) (node (lf 140754468946140) (lf 111060607123468) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12013723795) (lf 927840484519739416) (lf 1098976173398753330) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 138552156946556) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564909216) (lf 122607492726834) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522841) (lf 118753162035212) (lf 3522841) (lf 3522841))) (node (node (lf 87971467575444) (lf 112163609083932) (lf 115455700910140) (lf 87971467575444)) (node (lf 1026930679425286276) (lf 122608700391487) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943787) (lf 122608834936902) (lf 16040943787) (lf 16040943787)) (node (lf 3260747) (lf 107762072191036) (lf 3260747) (lf 3260747))) (node (node (lf 127005875364007) (lf 16107765872) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717255) (lf 12818645004) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443547829) (lf 134153237332076) (lf 16443547829) (lf 16443547829)) (node (lf 3342709) (lf 828752498369429540) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1138821) (lf 810733698323603484) (lf 909817290051633188) (lf 1138821)) (node (lf 1400997) (lf 138553095848026) (lf 1400997) (lf 1400997)) (node (lf 102158438002440724053245970) (lf 107764958527556) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248985273) (lf 1098959682066612232) (lf 17248985273) (lf 17248985273))) (node (node (lf 13624369291) (lf 102264245534736) (lf 7453367404769078444074) (lf 13624369291)) (node (lf 134702591025317) (lf 864793388674187322) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003407790235) (lf 105014501015590) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958111) (lf 801734195516096524) (lf 1958111) (lf 1958111))) (node (node (lf 12282159251) (lf 123159932780568) (lf 891813888537444408) (lf 12282159251)) (node (lf 11658630518499585720348) (lf 1135020369486250062) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1990891) (lf 122608700391484) (lf 1990891) (lf 1990891)) (node (lf 3260715) (lf 90169886244900) (lf 3260715) (lf 3260715))) (node (node (lf 1826971) (lf 9298239962830412316700) (lf 107759387934788) (lf 1826971)) (node (lf 8486466154191170060422) (lf 74773166686216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194287) (lf 120952655151184) (lf 16175194287) (lf 16175194287)) (node (lf 3408215) (lf 972886381096009798) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630585349) (lf 1835171) (lf 6789203551122010554406) (lf 4630585349)) (node (lf 1974447) (lf 8043600170231632674868) (lf 1974447) (lf 1974447)) (node (lf 51133264076869) (lf 9932963935) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980599003) (lf 7231952413996934955016) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956871) (lf 7896134284241535614992) (lf 7231952437086679138354) (lf 9731956871)) (node (lf 101717107957927) (lf 109964048367680) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 860288695306485802) (lf 123709890977949) (lf 123709890977949)) (node (lf 3187075) (lf 882806686598234124) (lf 3187075) (lf 3187075))) (node (node (lf 1946378259) (lf 6641611578635998052380) (lf 972878681561825336) (lf 1946378259)) (node (lf 11806208975238779568160) (lf 981897974504915022) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547813) (lf 134148203995196) (lf 16443547813) (lf 16443547813)) (node (lf 3326265) (lf 93468420964394) (lf 3326265) (lf 3326265))) (node (node (lf 12953329809) (lf 102266795671606) (lf 972886378143219782) (lf 12953329809)) (node (lf 12175328519691862294538) (lf 90166329114636) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679219) (lf 122609640210514) (lf 7852679219) (lf 7852679219)) (node (lf 3318163) (lf 1098993767732379730) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 119860190535770) (lf 882796791798988838) (lf 9597689991)) (node (lf 100617462112403) (lf 927851486481334324) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116164807) (lf 122606552842276) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889492573) (lf 909801896888844296) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 9731956873) (lf 12885426200) (lf 882803390747803698) (lf 9731956873)) (node (lf 1405158271937331252) (lf 8043744292016778559552) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 778327) (lf 1004403883919212594) (lf 778327) (lf 778327)) (node (lf 3178765) (lf 7248248844) (lf 3178765) (lf 3178765))) (node (node (lf 8043618171440365453450) (lf 900822190524940316) (lf 108857020432444) (lf 8043618171440365453450)) (node (lf 1613893) (lf 131956428636244) (lf 1613893) (lf 1613893)) (node (lf 1621357445551800420) (lf 122608700719172) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3260741) (lf 97866467868722) (lf 3260741) (lf 3260741))) (node (node (lf 10773348927598900822020) (lf 113262583201856) (lf 120953259130960) (lf 10773348927598900822020)) (node (lf 120960038027460) (lf 111063492804620) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727329300565) (lf 120953259155548) (lf 68727329300565) (lf 68727329300565)) (node (lf 3260781) (lf 6789167521225479897124) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1188963496839159812) (lf 123159664943190) (lf 828755793951522858) (lf 1188963496839159812)) (node (lf 64325255864371) (lf 123157382594612) (lf 64325255864371) (lf 64325255864371)) (node (lf 123159866687688) (lf 972867685841567780) (lf 123159866687688) (lf 123159866687688)) (node (lf 1007735) (lf 9932963852) (lf 1007735) (lf 1007735))) (node (node (lf 14161436819) (lf 123157382332440) (lf 101160438956088) (lf 14161436819)) (node (lf 138001260044443) (lf 117661166649428) (lf 138001260044443) (lf 138001260044443)) (node (lf 876647) (lf 1098983324385181746) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 134148203872268) (lf 3490077) (lf 3490077))) (node (node (lf 270363) (lf 123158725361692) (lf 1098997064119550012) (lf 270363)) (node (lf 12027736550504854511682) (lf 134153237332063) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1126030764498567338) (lf 122609103142986) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3457359) (lf 118757188632636) (lf 3457359) (lf 3457359))) (node (node (lf 1035923583015338118) (lf 14631403610) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 999912930287337614) (lf 7248535564) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986896983) (lf 738665108095467528) (lf 7986896983) (lf 7986896983)) (node (lf 3219847) (lf 891802890870947876) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3359103) (lf 90167201726500) (lf 90117)) (node (lf 10994520702000933650442) (lf 119860592590926) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 184725470322766) (lf 90169886367780) (lf 184725470322766) (lf 184725470322766)) (node (lf 2023639) (lf 74774038544392) (lf 2023639) (lf 2023639))) (node (node (lf 900799099506311300) (lf 702640708586242064) (lf 7969822195638356869162) (lf 900799099506311300)) (node (lf 64325524332597) (lf 9298140896832749518900) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357961242) (lf 90166933577764) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105591) (lf 882795691481792524) (lf 2105591) (lf 2105591))) (node (node (lf 85771907383428) (lf 123157785034776) (lf 101162318004280) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 123159665246294) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942115) (lf 909832140437930040) (lf 942115) (lf 942115)) (node (lf 3522847) (lf 118754235842572) (lf 3522847) (lf 3522847))) (node (node (lf 778267) (lf 1135019266753396764) (lf 134148204101692) (lf 778267)) (node (lf 127007486189767) (lf 122605479723016) (lf 127007486189767) (lf 127007486189767)) (node (lf 1639378441600868458) (lf 111057654505546) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244369) (lf 891820488291565636) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204359) (lf 13087801408) (lf 90166933454884) (lf 1204359)) (node (lf 11142328850567594852366) (lf 9297969756748374245422) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970954113218) (lf 14966489168) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153056760913395896) (lf 738665111048454152) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 9887580933094851559428) (lf 119856431841296) (lf 891806190077001770) (lf 9887580933094851559428)) (node (lf 1098979476296319124) (lf 123158725607482) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956382669815962) (lf 105014501179430) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969217) (lf 945849385739436044) (lf 8657969217) (lf 8657969217))) (node (node (lf 963870385950048390) (lf 102265050841116) (lf 909828286778523704) (lf 963870385950048390)) (node (lf 532543) (lf 138552156323924) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 14965932092) (lf 7315726437) (lf 7315726437)) (node (lf 3506479) (lf 90169886474276) (lf 3506479) (lf 3506479))) (node (node (lf 1826959) (lf 100067638165556) (lf 972885278900027460) (lf 1826959)) (node (lf 119310502109321) (lf 122604674154504) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040714415) (lf 7248412735) (lf 16040714415) (lf 16040714415)) (node (lf 3293529) (lf 111060607369290) (lf 3293529) (lf 3293529)))) (node (node (node (lf 11074084997) (lf 107214463991860) (lf 7305739406784581795878) (lf 11074084997)) (node (lf 1466419) (lf 9297996781644673400884) (lf 1466419) (lf 1466419)) (node (lf 12544308438262711230532) (lf 134153237594228) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16846250171) (lf 828737105206640648) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892706439) (lf 8855401004873196158992) (lf 9002839868166017318962) (lf 13892706439)) (node (lf 100617327796375) (lf 927853686309896256) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890863261) (lf 93464864358442) (lf 123709890863261) (lf 123709890863261)) (node (lf 3260675) (lf 101162049536012) (lf 3260675) (lf 3260675))) (node (node (lf 6107127819) (lf 900818891990007836) (lf 9003002001051137835064) (lf 6107127819)) (node (lf 17248559289) (lf 1008923978100293710) (lf 17248559289) (lf 17248559289)) (node (lf 7986815079) (lf 1004413780731969604) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 93468421357610) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 117659958689846) (lf 1098989367538090058) (lf 319523)) (node (lf 120410282221707) (lf 122606955347980) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846332147) (lf 990910678095855704) (lf 16846332147) (lf 16846332147)) (node (lf 3309923) (lf 120956212052060) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355835527) (lf 119860459233370) (lf 909818389563260966) (lf 13355835527)) (node (lf 133603213631667) (lf 1135017069340753972) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571222) (lf 1004411579561197604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68726792364093) (lf 1098953083654373384) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422773267) (lf 14362001432) (lf 945853783786258482) (lf 3422773267)) (node (lf 12416639157) (lf 9298239982621621616704) (lf 12416639157) (lf 12416639157)) (node (lf 1827023) (lf 97861904097330) (lf 1827023) (lf 1827023)) (node (lf 3326221) (lf 1098986069003108364) (lf 3326221) (lf 3326221))) (node (node (lf 10478164982626875817996) (lf 9297996768450533867548) (lf 111057654333500) (lf 10478164982626875817996)) (node (lf 125907840344261) (lf 9298140915524447191126) (lf 125907840344261) (lf 125907840344261)) (node (lf 197919610052708) (lf 108858027147334) (lf 197919610052708) (lf 197919610052708)) (node (lf 3227975) (lf 101165002522680) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 131954281152576) (lf 134148204101712) (lf 1368103)) (node (lf 14765629636) (lf 115461539381260) (lf 14765629636) (lf 14765629636)) (node (lf 13724904574675183108148) (lf 1099000919389798492) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 3457393) (lf 9002812838871671652388) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 90119) (lf 3473791) (lf 882795694166409252) (lf 90119)) (node (lf 12550791339) (lf 1835092) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 105014770171946) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 828743704423890952) (lf 16577781975) (lf 16577781975))) (node (node (lf 1138699) (lf 85771570872336) (lf 882798990016872490) (lf 1138699)) (node (lf 101716973740197) (lf 1008908583326662710) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510733439131) (lf 122606553235492) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056439) (lf 90167201529868) (lf 2056439) (lf 2056439))) (node (node (lf 98966516703364) (lf 13422460952) (lf 7969876246530466807864) (lf 98966516703364)) (node (lf 33539064504349) (lf 1135026966287581274) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990885) (lf 105015709335608) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 134148204101644) (lf 3260709) (lf 3260709))) (node (node (lf 1319063) (lf 123155771981852) (lf 891820485607211076) (lf 1319063)) (node (lf 127007083520135) (lf 860285394489851912) (lf 127007083520135) (lf 127007083520135)) (node (lf 7584211047) (lf 1098989367538212938) (lf 7584211047) (lf 7584211047)) (node (lf 3162451) (lf 972885281584382020) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1597579) (lf 1638595) (lf 972867686445547556) (lf 1597579)) (node (lf 16040452267) (lf 927851486078681134) (lf 16040452267) (lf 16040452267)) (node (lf 8929206034056095482002) (lf 118757188632639) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056315) (lf 765686707470549000) (lf 2056315) (lf 2056315))) (node (node (lf 1206980094170578948) (lf 112163608985616) (lf 9002920928561263624234) (lf 1206980094170578948)) (node (lf 31339772796967) (lf 1080976073238118458) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 105014501376038) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050817) (lf 97861903990796) (lf 17249050817) (lf 17249050817))) (node (node (lf 10330428900450345598984) (lf 113260167282716) (lf 990893079265935416) (lf 10330428900450345598984)) (node (lf 1581247) (lf 1135024767532761174) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 122610311200828) (lf 7852630117) (lf 7852630117)) (node (lf 3326259) (lf 91269397708838) (lf 3326259) (lf 3326259))) (node (node (lf 4362346525) (lf 13691682868) (lf 1098986069003436100) (lf 4362346525)) (node (lf 118760746303624) (lf 1098983321566609416) (lf 118760746303624) (lf 118760746303624)) (node (lf 70926084186217) (lf 134148203995216) (lf 70926084186217) (lf 70926084186217)) (node (lf 3490139) (lf 9932963920) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 1135014320561684532) (lf 828753597881057318) (lf 13221798021)) (node (lf 63225878454323) (lf 864790090139303988) (lf 63225878454323) (lf 63225878454323)) (node (lf 103366625961301253300994070) (lf 860280998322323492) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727732084845) (lf 74772159889416) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9346855575561) (lf 819740897712504856) (lf 97863514685490) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 1080976073640771648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008927827197264028) (lf 1004423674591936554) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3326211) (lf 108856349261836) (lf 3326211) (lf 3326211))) (node (node (lf 12550643867) (lf 8043591149838238384156) (lf 107757508788284) (lf 12550643867)) (node (lf 581699) (lf 9298140911126400680014) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1004418178778546244) (lf 6912794663) (lf 6912794663)) (node (lf 3473729) (lf 891810592686915634) (lf 3473729) (lf 3473729))) (node (node (lf 1368227) (lf 13423296570) (lf 990907372917112912) (lf 1368227)) (node (lf 129207314768011) (lf 105015708942348) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577880243) (lf 122610042863704) (lf 16577880243) (lf 16577880243)) (node (lf 3228009) (lf 134150351650924) (lf 3228009) (lf 3228009)))) (node (node (node (lf 7305658333200028598407) (lf 138552156323907) (lf 1098969576328790054) (lf 7305658333200028598407)) (node (lf 8929061901273753084066) (lf 123158993993780) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106603545) (lf 90165322702884) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224719069) (lf 101165002326028) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10403094675) (lf 16912449560) (lf 97863783284786) (lf 10403094675)) (node (lf 1531963) (lf 119860459274330) (lf 1531963) (lf 1531963)) (node (lf 1013431976714764448) (lf 972882534818578482) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3424537) (lf 111056043720716) (lf 3424537) (lf 3424537))) (node (node (lf 10478164998020239958028) (lf 1008911880116764700) (lf 6979977276) (lf 10478164998020239958028)) (node (lf 1026932878649893058) (lf 1135030266030424154) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8255266859) (lf 108858631249990) (lf 8255266859) (lf 8255266859)) (node (lf 3162443) (lf 101165002719288) (lf 3162443) (lf 3162443))) (node (node (lf 10847144907794593103878) (lf 1638484) (lf 1098997064119681112) (lf 10847144907794593103878)) (node (lf 43435743043599) (lf 118753631862796) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662517) (lf 134153237332072) (lf 16443662517) (lf 16443662517)) (node (lf 3228021) (lf 7453313358275015016484) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 286739) (lf 15033983000) (lf 7969885242734605287460) (lf 286739)) (node (lf 15772115115) (lf 15034138710) (lf 15772115115) (lf 15772115115)) (node (lf 63227757748243) (lf 105015709696056) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577896633) (lf 945837294735736840) (lf 16577896633) (lf 16577896633))) (node (node (lf 5033517067) (lf 8043483056850111528976) (lf 990885382684377130) (lf 5033517067)) (node (lf 134702322573477) (lf 1008923976489680950) (lf 134702322573477) (lf 134702322573477)) (node (lf 138003407855819) (lf 860280998456541222) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 91264834125836) (lf 2023663) (lf 2023663))) (node (node (lf 5838675991) (lf 13690896408) (lf 891813886658396216) (lf 5838675991)) (node (lf 68723839311925) (lf 963883583645859918) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990887) (lf 1099000916973879352) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 90169886081060) (lf 3326247) (lf 3326247))) (node (node (lf 1269911) (lf 1008926173768138780) (lf 972885277557784644) (lf 1269911)) (node (lf 8486466157489772093634) (lf 909832137216704520) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194347) (lf 122609640030288) (lf 16175194347) (lf 16175194347)) (node (lf 3342675) (lf 1098986071150985284) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1089541) (lf 14630469667) (lf 6789167522324991524902) (lf 1089541)) (node (lf 8781505959233624260750) (lf 918834391621746740) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995625029) (lf 120956211945564) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255135803) (lf 801715505831755784) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301739535) (lf 123158993698832) (lf 1098971775352045610) (lf 5301739535)) (node (lf 93694038668630720082395158) (lf 1135030263882940474) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1567320846287716380) (lf 122606687453222) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 17248952545) (lf 97863783038988) (lf 17248952545) (lf 17248952545))) (node (node (lf 84628054252200188107210760) (lf 15033663516) (lf 7969939296925250109496) (lf 84628054252200188107210760)) (node (lf 1581121) (lf 138553499156604) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 12818677820) (lf 7852564517) (lf 7852564517)) (node (lf 3522871) (lf 91269398102054) (lf 3522871) (lf 3522871))) (node (node (lf 10805813393) (lf 15033860148) (lf 108858631127110) (lf 10805813393)) (node (lf 12175328519692063694914) (lf 9932890124) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 17181843694) (lf 990907373118521426) (lf 17181843694) (lf 17181843694)) (node (lf 3277149) (lf 990907376675291218) (lf 3277149) (lf 3277149)))) (node (node (node (lf 2617319431) (lf 13691846819) (lf 972868784883204134) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 8855301945472603127860) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748119) (lf 860288694903832612) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732019261) (lf 74774038937608) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 44531361882121) (lf 12080021528) (lf 7748515314347014651954) (lf 44531361882121)) (node (lf 31339772813337) (lf 123158187900992) (lf 31339772813337) (lf 31339772813337)) (node (lf 1135030266232406172) (lf 122606955888682) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3227913) (lf 118753161871372) (lf 3227913) (lf 3227913))) (node (node (lf 12550627467) (lf 6863008536317934354460) (lf 107759119401020) (lf 12550627467)) (node (lf 1630403) (lf 123159664312404) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 122608700686404) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 972875385979732018) (lf 3178821) (lf 3178821))) (node (node (lf 1315079680977813508) (lf 138550948364346) (lf 990910671452045392) (lf 1315079680977813508)) (node (lf 8634058123378647646346) (lf 122608700391436) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224480056519836713138) (lf 1098997069152944216) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3178861) (lf 747687703466000420) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1188959098322862084) (lf 15033720916) (lf 7453286339975785627690) (lf 1188959098322862084)) (node (lf 1482805) (lf 8043708256622689763380) (lf 1482805) (lf 1482805)) (node (lf 15101272279) (lf 945846088077295652) (lf 15101272279) (lf 15101272279)) (node (lf 139105000128732) (lf 9932767244) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14161207443) (lf 98961684070424) (lf 1098976173398786098) (lf 14161207443)) (node (lf 102816351084699) (lf 963883583377424462) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 105015306715186) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 120952453726220) (lf 3375389) (lf 3375389))) (node (node (lf 120957017759898) (lf 109961632448540) (lf 990910671452045372) (lf 120957017759898)) (node (lf 1026932878448541828) (lf 107764958093380) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16846250187) (lf 1098987168514957382) (lf 16846250187) (lf 16846250187)) (node (lf 3293515) (lf 108861583835196) (lf 3293515) (lf 3293515))) (node (node (lf 127005875298439) (lf 16913072252) (lf 127005875298439) (lf 127005875298439)) (node (lf 113813078204559) (lf 6980100108) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664461493) (lf 134148204101727) (lf 139104664461493) (lf 139104664461493)) (node (lf 3252619) (lf 828752498637864996) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 810733699330375708) (lf 7969903257133114802212) (lf 1204357)) (node (lf 1392804) (lf 16107962480) (lf 1392804) (lf 1392804)) (node (lf 102158438020455122562727954) (lf 122608701046852) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443449529) (lf 6567779555349635563528) (lf 16443449529) (lf 16443449529))) (node (node (lf 13624500363) (lf 105562780467216) (lf 882798990822244394) (lf 13624500363)) (node (lf 134702591025301) (lf 7896071256936496496698) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956933029675210) (lf 882810541465698342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 828755793682972684) (lf 1958079) (lf 1958079))) (node (node (lf 14429642899) (lf 131956428636184) (lf 909828285167910968) (lf 14429642899)) (node (lf 11658900736126696767540) (lf 117661435084884) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1990851) (lf 122609103093820) (lf 1990851) (lf 1990851)) (node (lf 3309867) (lf 945846091634065444) (lf 3309867) (lf 3309867))) (node (node (lf 1237135) (lf 102266258800686) (lf 1098986069003206724) (lf 1237135)) (node (lf 8486466157489704943750) (lf 122604673957896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 122610311200848) (lf 16040943823) (lf 16040943823)) (node (lf 3424599) (lf 108861584146502) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 1835075) (lf 801731997163995174) (lf 2483134469)) (node (lf 1581201) (lf 9297978767246163886132) (lf 1581201) (lf 1581201)) (node (lf 64327672078421) (lf 14966489192) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980598971) (lf 7453313342881852227592) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892722831) (lf 8043708236831480463376) (lf 7305739413381651562546) (lf 13892722831)) (node (lf 101717107957911) (lf 963880284305670208) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766861) (lf 122606955495466) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195139) (lf 891813885987192844) (lf 3195139) (lf 3195139))) (node (node (lf 1946378251) (lf 900815593455075356) (lf 972878681830260792) (lf 1946378251)) (node (lf 96718788228421268288241696) (lf 123159127425102) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15369543845) (lf 134155384815676) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 891806194640404522) (lf 3391803) (lf 3391803))) (node (node (lf 15100813457) (lf 105565330604086) (lf 945866977925791818) (lf 15100813457)) (node (lf 120410416455883) (lf 122606552645644) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986896947) (lf 115455969452114) (lf 7986896947) (lf 7986896947)) (node (lf 3514795) (lf 990910675210174552) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 15034024099) (lf 882796793409601574) (lf 10134560903)) (node (lf 133602945179827) (lf 109963243061300) (lf 133602945179827) (lf 133602945179827)) (node (lf 118211661586583) (lf 882810541331480612) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926889492541) (lf 945830694042075144) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10805715081) (lf 1638424) (lf 9002893911361545863218) (lf 10805715081)) (node (lf 1405154423445291032) (lf 1008923977160769600) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 778319) (lf 105015306321970) (lf 778319) (lf 778319)) (node (lf 3195149) (lf 134148203708428) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 918836589034422300) (lf 972886377069330492) (lf 1286173)) (node (lf 1459221260487139394) (lf 138553498501204) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1621357445551800420) (lf 1098986074036666436) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293509) (lf 1098976175546335282) (lf 3293509) (lf 3293509))) (node (node (lf 10773348927598900822020) (lf 12885590080) (lf 120953527566416) (lf 10773348927598900822020)) (node (lf 120960038027460) (lf 111057050353676) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727329169461) (lf 122610311299164) (lf 68727329169461) (lf 68727329169461)) (node (lf 3309933) (lf 7453250307880231714852) (lf 3309933) (lf 3309933)))) (node (node (node (lf 110510650499207) (lf 123159665205334) (lf 7231952432688632627242) (lf 110510650499207)) (node (lf 33538661834789) (lf 1135006070466052148) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794139) (lf 1004421475165995044) (lf 1794139) (lf 1794139)) (node (lf 1007711) (lf 9932996620) (lf 1007711) (lf 1007711))) (node (node (lf 7748434236364146507923) (lf 1135006070465789976) (lf 945857082320977976) (lf 7748434236364146507923)) (node (lf 855786745484361882) (lf 119860189937748) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942183) (lf 1099000916571226162) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 972892974139195404) (lf 3522845) (lf 3522845))) (node (node (lf 270359) (lf 1135017067730141212) (lf 120953259130940) (lf 270359)) (node (lf 12027664488512300269574) (lf 105012487356424) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930667) (lf 1004418179181199434) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490127) (lf 120956211920956) (lf 3490127) (lf 3490127))) (node (node (lf 1035927981061849222) (lf 1835212) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998050958) (lf 14966161420) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896951) (lf 828737101985054728) (lf 7986896951) (lf 7986896951)) (node (lf 3391869) (lf 90165322678308) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 1098968476816998436) (lf 155653)) (node (lf 10994736881380318601250) (lf 15034073166) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 184723389923344) (lf 122606553563172) (lf 184723389923344) (lf 184723389923344)) (node (lf 2023607) (lf 738671711876317192) (lf 2023607) (lf 2023607))) (node (node (lf 109960357789828) (lf 9663873040) (lf 8117396148228301717546) (lf 109960357789828)) (node (lf 64325255864357) (lf 1135030263480287284) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357895706) (lf 122606553202724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105583) (lf 90165322481676) (lf 2105583) (lf 2105583))) (node (node (lf 98966516703378) (lf 109964048203800) (lf 1098979471933276216) (lf 98966516703378)) (node (lf 35738222026805) (lf 1135024767264325718) (lf 35738222026805) (lf 35738222026805)) (node (lf 106994141370981130044981282) (lf 105015709139000) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 1098997064119549964) (lf 3178789) (lf 3178789))) (node (node (lf 188431) (lf 8043708243428550230044) (lf 891820483728162884) (lf 188431)) (node (lf 113812943986823) (lf 860277697908342792) (lf 113812943986823) (lf 113812943986823)) (node (lf 1639378441399517284) (lf 122609103339594) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260753) (lf 909834886801080388) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335431) (lf 1638435) (lf 90167201890340) (lf 1335431)) (node (lf 11142328850567594819598) (lf 900825490267832366) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 981902380672499858) (lf 115461539922002) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 135256306548920) (lf 9002749773083725561864) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 9887580933094851559428) (lf 15033565200) (lf 909820588586516522) (lf 9887580933094851559428)) (node (lf 1098977826827436180) (lf 1135017069743407162) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810525) (lf 1004418176765280294) (lf 1810525) (lf 1810525)) (node (lf 2105597) (lf 1098971775351734284) (lf 2105597) (lf 2105597))) (node (node (lf 31337759301641) (lf 105563585773596) (lf 909828287046959160) (lf 31337759301641)) (node (lf 516155) (lf 981902380201885782) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 115455096930364) (lf 7852597349) (lf 7852597349)) (node (lf 3162419) (lf 1098968478964940836) (lf 3162419) (lf 3162419))) (node (node (lf 8191210140627507527822) (lf 102266661453876) (lf 9002983993249698086980) (lf 8191210140627507527822)) (node (lf 118760746303684) (lf 105012488142856) (lf 118760746303684) (lf 118760746303684)) (node (lf 8855513644349823500462) (lf 7248535632) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359067) (lf 111060607402058) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 963877534721294388) (lf 7453313359374526644262) (lf 13221568645)) (node (lf 32439284441139) (lf 900825490670485556) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 134150351650911) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 828737105475076104) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892968591) (lf 8855419019271705673744) (lf 882803388063383602) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 112163071623232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218653) (lf 122606955659306) (lf 139103322218653) (lf 139103322218653)) (node (lf 3285391) (lf 101162317971468) (lf 3285391) (lf 3285391))) (node (node (lf 6107389979) (lf 918833290499489820) (lf 101162318364728) (lf 6107389979)) (node (lf 1153027620231119008) (lf 8855401038958056620110) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 107758515519556) (lf 7047274567) (lf 7047274567)) (node (lf 3375425) (lf 1098971777499824170) (lf 3375425) (lf 3375425))) (node (node (lf 352291) (lf 15033876534) (lf 7969939306820854759498) (lf 352291)) (node (lf 129206375243915) (lf 105015306240012) (lf 129206375243915) (lf 129206375243915)) (node (lf 16443662547) (lf 990910671653404760) (lf 16443662547) (lf 16443662547)) (node (lf 3342691) (lf 1098999265290518620) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11208417415) (lf 15034056867) (lf 972868784883367974) (lf 11208417415)) (node (lf 133602945163411) (lf 927853685504589876) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061472918) (lf 909832139095752740) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658288700) (lf 90169885884428) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570256915) (lf 14630469656) (lf 972875381953134642) (lf 5570256915)) (node (lf 12953526455) (lf 113263389507662) (lf 12953526455) (lf 12953526455)) (node (lf 141302345474265) (lf 97862910869554) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457297) (lf 108857020432396) (lf 3457297) (lf 3457297))) (node (node (lf 10478164998020239958042) (lf 900825489059872796) (lf 115454224498748) (lf 10478164998020239958042)) (node (lf 112713432342661) (lf 1080987070233444438) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925227) (lf 1004418178912763974) (lf 1925227) (lf 1925227)) (node (lf 3260743) (lf 945857086750343224) (lf 3260743) (lf 3260743))) (node (node (lf 30239724199943) (lf 138551351017536) (lf 990910672257384536) (lf 30239724199943)) (node (lf 1695823) (lf 115455096930316) (lf 1695823) (lf 1695823)) (node (lf 112434676543674628493180980) (lf 12818677864) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3482023) (lf 828752495416639524) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155655) (lf 3506559) (lf 9002893903664964468772) (lf 155655)) (node (lf 11745452171) (lf 16107044948) (lf 11745452171) (lf 11745452171)) (node (lf 50033618231379) (lf 122606956216362) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 81372987752456) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812045835) (lf 7084252365015470014480) (lf 909820588183748650) (lf 1812045835)) (node (lf 101716973740181) (lf 9297996782744185028662) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003542139083) (lf 1098983323445657636) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056431) (lf 828753594659684364) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 117661166649368) (lf 882806689014251576) (lf 1237015)) (node (lf 68723570860085) (lf 131956429357168) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876163) (lf 122607895380024) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 765702106538917924) (lf 3309861) (lf 3309861))) (node (node (lf 1319055) (lf 1134992876326518812) (lf 909834882237677636) (lf 1319055)) (node (lf 127008023109831) (lf 860288693024784392) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 1099000918181838922) (lf 7584211023) (lf 7584211023)) (node (lf 3195219) (lf 990899680093896772) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1335443) (lf 1671331) (lf 972867686713983012) (lf 1335443)) (node (lf 11745419407) (lf 123158725509166) (lf 11745419407) (lf 11745419407)) (node (lf 51133264076883) (lf 118760074805336) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389615731) (lf 7453250292487068925960) (lf 8389615731) (lf 8389615731))) (node (node (lf 1206980094371930116) (lf 981894679593959440) (lf 990885382684540970) (lf 1206980094371930116)) (node (lf 31339772698647) (lf 123157785247802) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718556701) (lf 91266445205542) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105585) (lf 945853783786012684) (lf 2105585) (lf 2105585))) (node (node (lf 10330573015638421454856) (lf 10469670940) (lf 101162049732664) (lf 10330573015638421454856)) (node (lf 1564859) (lf 123159933714522) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 12818645052) (lf 7315693637) (lf 7315693637)) (node (lf 3375413) (lf 882796796362391590) (lf 3375413) (lf 3375413))) (node (node (lf 2214797329) (lf 12080283700) (lf 909835981749305414) (lf 2214797329)) (node (lf 118760746287240) (lf 1098953083654496264) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129722695761) (lf 134155384815696) (lf 62129722695761) (lf 62129722695761)) (node (lf 3539291) (lf 9932996688) (lf 3539291) (lf 3539291)))) (node (node (node (lf 882795696851320965) (lf 112163273785402) (lf 828753598149492774) (lf 882795696851320965)) (node (lf 32439284424723) (lf 7896071253637961613364) (lf 32439284424723) (lf 32439284424723)) (node (lf 103367511432038939215151126) (lf 1004396186398179364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732084829) (lf 945830694041911304) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 44531361898509) (lf 864776894657298456) (lf 97863783120946) (lf 44531361898509)) (node (lf 9076653868811560468630) (lf 1135019269169315904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 105014769811498) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3350935) (lf 111055640952844) (lf 3350935) (lf 3350935))) (node (node (lf 14698127515) (lf 1008905283046899740) (lf 945863679390810172) (lf 14698127515)) (node (lf 614467) (lf 1135030265225117774) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1004423676336767044) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 909824991196430386) (lf 3506497) (lf 3506497))) (node (node (lf 1400995) (lf 13691732026) (lf 115455700910160) (lf 1400995)) (node (lf 8634058124478226456770) (lf 12818284556) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846315731) (lf 118760074477656) (lf 16846315731) (lf 16846315731)) (node (lf 3260777) (lf 6789149506826970382372) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1122313) (lf 138552156905596) (lf 972868785957175334) (lf 1122313)) (node (lf 8929043885775664726162) (lf 1080976072835465268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 189121973370964) (lf 105014366961700) (lf 189121973370964) (lf 189121973370964)) (node (lf 1153060609606975708) (lf 9932603404) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12013707411) (lf 864790088797028376) (lf 1098976173398556722) (lf 12013707411)) (node (lf 33539064487979) (lf 15034056904) (lf 33539064487979) (lf 33539064487979)) (node (lf 9445746397716005191840) (lf 105015306682418) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473689) (lf 111057654333452) (lf 3473689) (lf 3473689))) (node (node (lf 121506572230805) (lf 8855301932278463594524) (lf 7248412732) (lf 121506572230805)) (node (lf 918844288368394372) (lf 1135039062526099568) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7181262891) (lf 122608834904134) (lf 7181262891) (lf 7181262891)) (node (lf 3195211) (lf 101165002752056) (lf 3195211) (lf 3195211))) (node (node (lf 10847144912192639614982) (lf 14631370842) (lf 134148204101736) (lf 10847144912192639614982)) (node (lf 100949364644900102929465358) (lf 122610042732556) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549861) (lf 134148204068959) (lf 16980549861) (lf 16980549861)) (node (lf 3277173) (lf 828752496758816804) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469269532) (lf 891802893152731172) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 15034171482) (lf 15771984011) (lf 15771984011)) (node (lf 63228026183699) (lf 122607895740472) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577667257) (lf 990873291009523720) (lf 16577667257) (lf 16577667257))) (node (node (lf 11476787339) (lf 1008892088101863440) (lf 93465468174378) (lf 11476787339)) (node (lf 134702322573461) (lf 900825491073138746) (lf 134702322573461) (lf 134702322573461)) (node (lf 120410684874907) (lf 860285396503117862) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023647) (lf 91266444738572) (lf 2023647) (lf 2023647))) (node (node (lf 5838659603) (lf 15034056728) (lf 7969885253729721565240) (lf 5838659603)) (node (lf 68723839311901) (lf 981897982155374670) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 107764957872188) (lf 1892547) (lf 1892547)) (node (lf 3162411) (lf 882795696850763812) (lf 3162411) (lf 3162411))) (node (node (lf 1269903) (lf 1080987066341130268) (lf 990899676335702084) (lf 1269903)) (node (lf 7896134315035445444742) (lf 1004413776705437704) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194343) (lf 118760074313808) (lf 16175194343) (lf 16175194343)) (node (lf 3375445) (lf 909835986312708166) (lf 3375445) (lf 3375445)))) (node (node (node (lf 872488965) (lf 14630469699) (lf 7453250308979743342630) (lf 872488965)) (node (lf 1581231) (lf 819754093865517108) (lf 1581231) (lf 1581231)) (node (lf 64327672045651) (lf 122610311659612) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599027) (lf 9002812823478508863496) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301985295) (lf 1080976070419546128) (lf 1098971775352274986) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 9298239979323086733370) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977997) (lf 1098983323579875366) (lf 123709890977997) (lf 123709890977997)) (node (lf 17248821441) (lf 1098976173398310924) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330573028833030774792) (lf 131951865233436) (lf 945857083797553208) (lf 10330573028833030774792)) (node (lf 35738222010401) (lf 1135039061183922288) (lf 35738222010401) (lf 35738222010401)) (node (lf 6778560549) (lf 7248535612) (lf 6778560549) (lf 6778560549)) (node (lf 3211577) (lf 801734202092830762) (lf 3211577) (lf 3211577))) (node (node (lf 12953329821) (lf 131953475846196) (lf 108858899562566) (lf 12953329821)) (node (lf 12175256455500754599946) (lf 14966489100) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1990771) (lf 1004423677276291154) (lf 1990771) (lf 1990771)) (node (lf 3293533) (lf 115458653880402) (lf 3293533) (lf 3293533)))) (node (node (node (lf 4764803079) (lf 13423370324) (lf 91266444918822) (lf 4764803079)) (node (lf 92487031319405306755432466) (lf 9298023803242437673012) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415303) (lf 1004403882979688484) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926889558109) (lf 882780299124572168) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10035389081661512728588) (lf 12214255640) (lf 7969876243231931924530) (lf 10035389081661512728588)) (node (lf 35737953558553) (lf 1080969471202066496) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 1099000916034355242) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 120952453562380) (lf 3293449) (lf 3293449))) (node (node (lf 14698111115) (lf 7084369465202851627036) (lf 107759387836476) (lf 14698111115)) (node (lf 1663171) (lf 123159932780628) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 107764958199876) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 990889784489246770) (lf 3195205) (lf 3195205))) (node (node (lf 1315106070263537698) (lf 13423345728) (lf 118754504278096) (lf 1315106070263537698)) (node (lf 8634058124478159274122) (lf 108858027065356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 1098997064119607384) (lf 2007157) (lf 2007157)) (node (lf 3195245) (lf 747687705076613156) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1188963496369373188) (lf 15033983060) (lf 801734197529428010) (lf 1188963496369373188)) (node (lf 33538930286643) (lf 963869282075836468) (lf 33538930286643) (lf 33538930286643)) (node (lf 14564384969) (lf 1004418176631062564) (lf 14564384969) (lf 14564384969)) (node (lf 140754468896988) (lf 115458653700108) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 12013756563) (lf 963869282075574296) (lf 882806686598266936) (lf 12013756563)) (node (lf 138001260109995) (lf 981897981886939214) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 97863783407666) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 6979977228) (lf 3391773) (lf 3391773))) (node (node (lf 120956816408724) (lf 963880281889751068) (lf 118754235842620) (lf 120956816408724)) (node (lf 1630279) (lf 115461539487826) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 1099000917913403462) (lf 16846250155) (lf 16846250155)) (node (lf 3342667) (lf 9932767292) (lf 3342667) (lf 3342667))) (node (node (lf 819750800901554310) (lf 13826097230) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131405532684431) (lf 14966128652) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135041812513980596) (lf 134155384815724) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3449251) (lf 9002839860469435924516) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 878300893853155356) (lf 945846087204864036) (lf 1335429)) (node (lf 1433647) (lf 16913268860) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 122608835264582) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17248755897) (lf 6789140484234552836104) (lf 17248755897) (lf 17248755897))) (node (node (lf 909820593553129611) (lf 13422952464) (lf 7748515309948968140842) (lf 909820593553129611)) (node (lf 134702322458773) (lf 1008911882130030650) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191345281055680184474) (lf 1004410480183771174) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 882798990016725004) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159239) (lf 138553498501144) (lf 7748542339243313807416) (lf 12282159239)) (node (lf 11658900736126696767516) (lf 119860458373204) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1990819) (lf 5369225276) (lf 1990819) (lf 1990819)) (node (lf 3326251) (lf 972867689398337572) (lf 3326251) (lf 3326251))) (node (node (lf 1564823) (lf 105564793733166) (lf 7969939303522319876164) (lf 1564823)) (node (lf 119310502125765) (lf 1004418174752014344) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943791) (lf 12818645072) (lf 16040943791) (lf 16040943791)) (node (lf 3178841) (lf 1098987170662613062) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630618117) (lf 1835203) (lf 9002812839971183280166) (lf 4630618117)) (node (lf 1974465) (lf 900822192135553076) (lf 1974465) (lf 1974465)) (node (lf 64327403610181) (lf 12819005548) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315739) (lf 828737103596027912) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745222795) (lf 1008919575892967440) (lf 828760193340211250) (lf 11745222795)) (node (lf 135802102669491) (lf 981894682815184960) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733389981) (lf 882810541734133802) (lf 121510733389981) (lf 121510733389981)) (node (lf 3219847) (lf 909828284765110284) (lf 3219847) (lf 3219847))) (node (node (lf 3959660571) (lf 6715425576528734748700) (lf 9002983986652628320312) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 1080977167783460942) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 134155788124324) (lf 1004411581708681284) (lf 134155788124324) (lf 134155788124324)) (node (lf 3506491) (lf 909820593149919274) (lf 3506491) (lf 3506491))) (node (node (lf 15101075617) (lf 13423263798) (lf 972888576092667978) (lf 15101075617)) (node (lf 129206509478091) (lf 105014500835340) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255332403) (lf 122609640243282) (lf 8255332403) (lf 8255332403)) (node (lf 3162467) (lf 118757188796504) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208302727) (lf 13690896419) (lf 882796793678037030) (lf 11208302727)) (node (lf 102816485367955) (lf 963880283500363828) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116164759) (lf 1004410480049553444) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366109) (lf 990866690986868744) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87970662170760) (lf 1671192) (lf 891810588123512882) (lf 87970662170760)) (node (lf 1405158271937331224) (lf 8855401031261475225664) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1843423) (lf 122607492366386) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 107757508788236) (lf 3244301) (lf 3244301))) (node (node (lf 33537051025421) (lf 837755298235498524) (lf 108858631045180) (lf 33537051025421)) (node (lf 1459221259480481796) (lf 1135039055815114836) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621357445551800420) (lf 1098986069003329604) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3342661) (lf 101165002358840) (lf 3342661) (lf 3342661))) (node (node (lf 12148056197) (lf 117660629778496) (lf 1098999263142838352) (lf 12148056197)) (node (lf 13758972100) (lf 122609103093772) (lf 13758972100) (lf 13758972100)) (node (lf 13724936101522781798484) (lf 120953527591004) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3342701) (lf 6789203550022498926628) (lf 3342701) (lf 3342701)))) (node (node (node (lf 110510650499205) (lf 1135024762163740707) (lf 7305739408983605051434) (lf 110510650499205)) (node (lf 64325524299827) (lf 8043744285419708792884) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398278219) (lf 990882084351082532) (lf 51133398278219) (lf 51133398278219)) (node (lf 974959) (lf 134150351650828) (lf 974959) (lf 974959))) (node (node (lf 99516339626131) (lf 109963377033240) (lf 972878680487854136) (lf 99516339626131)) (node (lf 1126004372998078634) (lf 15034024020) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942187) (lf 105015708975160) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 115455700910092) (lf 3359007) (lf 3359007))) (node (node (lf 778273) (lf 927853683893977116) (lf 120953527566396) (lf 778273)) (node (lf 12027736546106338197510) (lf 74773166129160) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930661) (lf 972888583004946506) (lf 68727060930661) (lf 68727060930661)) (node (lf 3539279) (lf 9932963900) (lf 3539279) (lf 3539279))) (node (node (lf 8486322024707295297670) (lf 16107798640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998018190) (lf 134153237331980) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986667575) (lf 74770817318920) (lf 7986667575) (lf 7986667575)) (node (lf 3416479) (lf 972867685371576356) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 882795692287361060) (lf 286725)) (node (lf 10994736874783047434250) (lf 138552290541646) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1513271052884099088) (lf 105014501736486) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880279) (lf 765693309640589320) (lf 16577880279) (lf 16577880279))) (node (node (lf 109960827576454) (lf 864770297587499024) (lf 828755796904312874) (lf 109960827576454)) (node (lf 64325524299813) (lf 9298239976024551850036) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733439179) (lf 105014367191076) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105567) (lf 972867685371379724) (lf 2105567) (lf 2105567))) (node (node (lf 98966046916740) (lf 123158187737112) (lf 7453367412465659838520) (lf 98966046916740)) (node (lf 35738222026781) (lf 123159933681754) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 101161445752888) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 7248609292) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614215221262) (lf 1008919576698273820) (lf 7969885260326791331908) (lf 86441664369572614215221262)) (node (lf 127008023060679) (lf 1004392885984198664) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639378441600868452) (lf 111057922941002) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3293521) (lf 107762072289348) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1597575) (lf 1638563) (lf 1098968476817162276) (lf 1597575)) (node (lf 11745452199) (lf 918839888777314350) (lf 11745452199) (lf 11745452199)) (node (lf 1089988771729391762) (lf 115458653806674) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140753998905528) (lf 6789149491433807593480) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 1206973497100812292) (lf 138548129792016) (lf 909820590197129258) (lf 1206973497100812292)) (node (lf 1098979476296204436) (lf 963882482926272570) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 68725718605909) (lf 990896932522786854) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050865) (lf 828760191729549324) (lf 17249050865) (lf 17249050865))) (node (node (lf 48929945346057) (lf 13423050780) (lf 945857082321141816) (lf 48929945346057)) (node (lf 516151) (lf 123159665279062) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 122609640030268) (lf 7047258181) (lf 7047258181)) (node (lf 3227955) (lf 801732003069575206) (lf 3227955) (lf 3227955))) (node (node (lf 2214830105) (lf 105565196386356) (lf 107759388131396) (lf 2214830105)) (node (lf 972888033719779464) (lf 74774039224328) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1974385) (lf 14966161488) (lf 1974385) (lf 1974385)) (node (lf 3391835) (lf 118757188632656) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 981891933230809140) (lf 828753596270444582) (lf 11074183301)) (node (lf 63225610018867) (lf 918839889179967540) (lf 63225610018867) (lf 63225610018867)) (node (lf 48934106587207) (lf 134155385077876) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298289549712696230074) (lf 9002839845076273135624) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7600842263877932630150) (lf 10469212184) (lf 97861904072754) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 963882483328925760) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053652125) (lf 1004418177033715754) (lf 139103053652125) (lf 139103053652125)) (node (lf 3293443) (lf 1098979471933243404) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 7600869292068403839004) (lf 1098979471933636664) (lf 10537361555)) (node (lf 1597507) (lf 1008926177123582030) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 122608700489796) (lf 7047274535) (lf 7047274535)) (node (lf 3408193) (lf 97866467475506) (lf 3408193) (lf 3408193))) (node (node (lf 417827) (lf 138550679928886) (lf 972888577166475338) (lf 417827)) (node (lf 129207314800843) (lf 97862910623756) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662515) (lf 118760074444888) (lf 16443662515) (lf 16443662515)) (node (lf 3178857) (lf 9932996712) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13355901063) (lf 131955086458947) (lf 990883183661285414) (lf 13355901063)) (node (lf 133603213598867) (lf 112162266316852) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798001593970114710) (lf 909817291058266148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 93468420816908) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570453523) (lf 1835032) (lf 990889780731052082) (lf 5570453523)) (node (lf 12953526453) (lf 13691846740) (lf 12953526453) (lf 12953526453)) (node (lf 123709890961569) (lf 122607492530226) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490065) (lf 108858631045132) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280076) (lf 918839887569354780) (lf 118753162035260) (lf 85837127663781805736280076)) (node (lf 125907571875973) (lf 1135030265761988694) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315742795) (lf 990900776048754758) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 972878684514615352) (lf 3293511) (lf 3293511))) (node (node (lf 56628540203047) (lf 1671368) (lf 990910672525819992) (lf 56628540203047)) (node (lf 44535523139655) (lf 122609640030220) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936101521842143284) (lf 7248609375) (lf 13724936101521842143284) (lf 13724936101521842143284)) (node (lf 3178869) (lf 7231952429390097743908) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 155659) (lf 3539327) (lf 7453376408669798318116) (lf 155659)) (node (lf 15772016811) (lf 16912449620) (lf 15772016811) (lf 15772016811)) (node (lf 63228026216531) (lf 105015307042866) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577650871) (lf 882786899952435208) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885787659) (lf 702640712344371216) (lf 93463857561642) (lf 2885787659)) (node (lf 134702591025331) (lf 112163609296950) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733373595) (lf 1098968476817285156) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056415) (lf 91263491948556) (lf 2056415) (lf 2056415))) (node (node (lf 1677910035) (lf 119860189937688) (lf 882806689282687032) (lf 1677910035)) (node (lf 68723570860061) (lf 138553499123836) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 105015709368376) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 801730903557947428) (lf 3326245) (lf 3326245))) (node (node (lf 1564833) (lf 8043744272225569259548) (lf 7969903274725300846660) (lf 1564833)) (node (lf 118211393151111) (lf 105012487749640) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584210991) (lf 115454224498751) (lf 7584210991) (lf 7584210991)) (node (lf 3227987) (lf 107762072485956) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1597587) (lf 13826023502) (lf 90167202086948) (lf 1597587)) (node (lf 16040452263) (lf 6863008549512073887796) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369477) (lf 118757188690008) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389615707) (lf 765686708812726280) (lf 8389615707) (lf 8389615707))) (node (node (lf 1171471) (lf 123158725263376) (lf 93465468338218) (lf 1171471)) (node (lf 65424767508519) (lf 1135009369000935482) (lf 65424767508519) (lf 65424767508519)) (node (lf 1567320846287716436) (lf 122606687420454) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2105569) (lf 972875381952888844) (lf 2105569) (lf 2105569))) (node (node (lf 10330573028833030774806) (lf 117658213859356) (lf 101162318168120) (lf 10330573028833030774806)) (node (lf 1564855) (lf 1080983771027472474) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 6980100156) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 91269397872678) (lf 3424565) (lf 3424565))) (node (node (lf 4362346521) (lf 117659824472116) (lf 945864778902536262) (lf 4362346521)) (node (lf 1663051) (lf 1099000913752653832) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242064) (lf 972892974139195455) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3178845) (lf 134150351650896) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1105927) (lf 963875884313002048) (lf 891803990382575654) (lf 1105927)) (node (lf 92484965266054652776169490) (lf 8043645206227906461748) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103367511432038939215052822) (lf 860285396368900132) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084797) (lf 972852292208787464) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 44531361898505) (lf 109961631989784) (lf 1098976173398392882) (lf 44531361898505)) (node (lf 1515577) (lf 8043708263219759530048) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811278492) (lf 122606955855914) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3178761) (lf 5369200652) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 8855247889082935050268) (lf 972885277557686332) (lf 12550627475)) (node (lf 680003) (lf 9298239990318203011150) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 107764958167108) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 97866467639346) (lf 3522881) (lf 3522881))) (node (node (lf 1466531) (lf 15033909306) (lf 115455969345616) (lf 1466531)) (node (lf 8043708269824413548682) (lf 14965768204) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315699) (lf 118754504335448) (lf 16846315699) (lf 16846315699)) (node (lf 3309929) (lf 747687702123823140) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13745036271623) (lf 123159128072270) (lf 6789203553321033809962) (lf 13745036271623)) (node (lf 8929061900174174208146) (lf 1135019268364009524) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 189121973370904) (lf 90166329475108) (lf 189121973370904) (lf 189121973370904)) (node (lf 140754468946164) (lf 107762072190988) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14161191059) (lf 109963242799128) (lf 8117540267814424346674) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 131955087179888) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564941984) (lf 97863514972210) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490073) (lf 115454224498700) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682645) (lf 9298023790048298139676) (lf 134148203872316) (lf 121506840682645)) (node (lf 8412634141899923931268) (lf 105012488036360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943819) (lf 108858899685446) (lf 16040943819) (lf 16040943819)) (node (lf 3244363) (lf 1098979474081218616) (lf 3244363) (lf 3244363))) (node (node (lf 100617059360903) (lf 1835208) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929432590) (lf 122610311200780) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980549813) (lf 134155384815720) (lf 16980549813) (lf 16980549813)) (node (lf 3309941) (lf 7969822192339821985828) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1106053) (lf 10469531676) (lf 891802893421166628) (lf 1106053)) (node (lf 8633913991695749628042) (lf 131956025983066) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 14966489148) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248985305) (lf 81372988145672) (lf 17248985305) (lf 17248985305))) (node (node (lf 11476885643) (lf 98965710602256) (lf 1098971775351881770) (lf 11476885643)) (node (lf 101716973625493) (lf 918839889582620730) (lf 101716973625493) (lf 101716973625493)) (node (lf 138003407855771) (lf 860288695038050342) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023615) (lf 91266713174028) (lf 2023615) (lf 2023615))) (node (node (lf 5838921751) (lf 15033073688) (lf 891813888269008952) (lf 5838921751)) (node (lf 68723570810909) (lf 123159128408142) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892515) (lf 107758515421244) (lf 1892515) (lf 1892515)) (node (lf 3244331) (lf 891802896105521188) (lf 3244331) (lf 3244331))) (node (node (lf 1564827) (lf 1135030261869674524) (lf 107759119499332) (lf 1564827)) (node (lf 8486430125394151096454) (lf 105012487913480) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194319) (lf 118753631862864) (lf 16175194319) (lf 16175194319)) (node (lf 3391829) (lf 108861583917126) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483101701) (lf 1835043) (lf 765703201487142950) (lf 2483101701)) (node (lf 1433745) (lf 7896026217641687826484) (lf 1433745) (lf 1433745)) (node (lf 64327135158341) (lf 12819005544) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599019) (lf 828737102253850632) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731956875) (lf 927820693713305616) (lf 828760191998033970) (lf 9731956875)) (node (lf 93696104730988573316399126) (lf 112163609378880) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103322218715) (lf 1099000915765919782) (lf 139103322218715) (lf 139103322218715)) (node (lf 3162371) (lf 101159096745996) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 138548935098396) (lf 8117540271112959230008) (lf 1269787)) (node (lf 70922862567481) (lf 963883575726997582) (lf 70922862567481) (lf 70922862567481)) (node (lf 16443547845) (lf 14966161468) (lf 16443547845) (lf 16443547845)) (node (lf 3277113) (lf 828755799857102890) (lf 3277113) (lf 3277113))) (node (node (lf 15100813469) (lf 138550545711156) (lf 1098987168514834502) (lf 15100813469)) (node (lf 12175328513094792527882) (lf 105014366601228) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679251) (lf 115455701016658) (lf 7852679251) (lf 7852679251)) (node (lf 3342685) (lf 115458653913170) (lf 3342685) (lf 3342685)))) (node (node (node (lf 4765048839) (lf 117661167542358) (lf 91266713354278) (lf 4765048839)) (node (lf 102816619602099) (lf 112163609280564) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441649815) (lf 105014366797860) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889558077) (lf 891787498379329544) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10035389081661512728584) (lf 12482723864) (lf 882803390479368242) (lf 10035389081661512728584)) (node (lf 35737953542169) (lf 1135012667535818816) (lf 35737953542169) (lf 35737953542169)) (node (lf 778331) (lf 860288695843356722) (lf 778331) (lf 778331)) (node (lf 3326217) (lf 6979813388) (lf 3326217) (lf 3326217))) (node (node (lf 14698373275) (lf 7084387479601361141788) (lf 1098986069003108412) (lf 14698373275)) (node (lf 1728707) (lf 1135026961187029076) (lf 1728707) (lf 1728707)) (node (lf 1108016365720617126) (lf 107759388057668) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227973) (lf 97866467835954) (lf 3227973) (lf 3227973))) (node (node (lf 1315106069256880132) (lf 13691781184) (lf 1098997064119550032) (lf 1315106069256880132)) (node (lf 121509793849541) (lf 122608834625548) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727329415253) (lf 120959097700444) (lf 68727329415253) (lf 68727329415253)) (node (lf 3244397) (lf 747687705345048612) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1188963496839159814) (lf 138546787287075) (lf 9002812842170206535722) (lf 1188963496839159814)) (node (lf 31339638579237) (lf 981883680853753908) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101272265) (lf 972882533879054372) (lf 15101272265) (lf 15101272265)) (node (lf 1056863) (lf 118757188632588) (lf 1056863) (lf 1056863))) (node (node (lf 14161240211) (lf 981883680853491736) (lf 891813885987225656) (lf 14161240211)) (node (lf 138001260109979) (lf 123159128375374) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 122607492759602) (lf 942181) (lf 942181)) (node (lf 3473693) (lf 7248412684) (lf 3473693) (lf 3473693))) (node (node (lf 120957017759892) (lf 981894680399265820) (lf 118754504278076) (lf 120957017759892)) (node (lf 47834057990151) (lf 12818645087) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 111057050402890) (lf 15772246187) (lf 15772246187)) (node (lf 3408207) (lf 115458653700156) (lf 3408207) (lf 3408207))) (node (node (lf 1035927981531652258) (lf 1671252) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998051014) (lf 12818677772) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023543) (lf 81372987359240) (lf 2023543) (lf 2023543)) (node (lf 3187075) (lf 882795691481989156) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 112163273539612) (lf 972867685371740196) (lf 1597573)) (node (lf 25841409253391) (lf 138554572243056) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361377491) (lf 122609103700042) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753999134936) (lf 738665109706276872) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 15944059559947) (lf 13691387920) (lf 7969876238833885413418) (lf 15944059559947)) (node (lf 828761849185206420) (lf 8855301948771138011194) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029675162) (lf 909832139229970470) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067569) (lf 909820588183601164) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642887) (lf 98966515908636) (lf 7969903268128231079992) (lf 14429642887)) (node (lf 11658900734477227950108) (lf 15034056788) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 8929278100447367282850) (lf 12818448444) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 990882087907852324) (lf 3359023) (lf 3359023))) (node (node (lf 1826967) (lf 15033810990) (lf 9002956971651933814852) (lf 1826967)) (node (lf 110514274869385) (lf 105012488110088) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911055) (lf 6980100176) (lf 16040911055) (lf 16040911055)) (node (lf 3227993) (lf 111060607172682) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630814725) (lf 878304193998700596) (lf 828753594928267302) (lf 4630814725)) (node (lf 1974417) (lf 918836590645035060) (lf 1974417) (lf 1974417)) (node (lf 64327672045637) (lf 9932996703) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315707) (lf 7969822176946659196936) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892706443) (lf 123154966675472) (lf 7969822200036403380274) (lf 13892706443)) (node (lf 101717107859607) (lf 123158725656640) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766813) (lf 1004410480452206634) (lf 139103053766813) (lf 139103053766813)) (node (lf 3227907) (lf 101160438923276) (lf 3227907) (lf 3227907))) (node (node (lf 6107144219) (lf 6862999529118679597084) (lf 990893080071340088) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 1135020364117213262) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 909834889686761540) (lf 1892455) (lf 1892455)) (node (lf 3277117) (lf 93468421128234) (lf 3277117) (lf 3277117))) (node (node (lf 1008911880453062800) (lf 13691699254) (lf 111057654382666) (lf 1008911880453062800)) (node (lf 113813212455051) (lf 122606686879756) (lf 113813212455051) (lf 113813212455051)) (node (lf 7718199347) (lf 1098993765584724050) (lf 7718199347) (lf 7718199347)) (node (lf 3195235) (lf 1098997066267263064) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355786375) (lf 117661435715670) (lf 891803991053746214) (lf 13355786375)) (node (lf 133603213615283) (lf 981894682009878580) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798002144061571270) (lf 891817740586237988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366077) (lf 74773770665992) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1204243) (lf 13825064984) (lf 9002902918560800620594) (lf 1204243)) (node (lf 1405158271937314840) (lf 8855419045659984740416) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1827035) (lf 882810542271004722) (lf 1827035) (lf 1827035)) (node (lf 3260685) (lf 972885277557686284) (lf 3260685) (lf 3260685))) (node (node (lf 33537319477261) (lf 1008908581581832220) (lf 111056043720764) (lf 33537319477261)) (node (lf 11953940565910645915652) (lf 1008926177660452950) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 197919140266084) (lf 1099000917779185732) (lf 197919140266084) (lf 197919140266084)) (node (lf 3162439) (lf 882806691967041592) (lf 3162439) (lf 3162439))) (node (node (lf 15369412773) (lf 119859653066816) (lf 7248609360) (lf 15369412773)) (node (lf 14765629642) (lf 6375997452) (lf 14765629642) (lf 14765629642)) (node (lf 13724936101522781798452) (lf 122610311331932) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3285391) (lf 801730897652367396) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79174032212100) (lf 1135026961187029027) (lf 7453313361573549899818) (lf 79174032212100)) (node (lf 64324987412517) (lf 1008923976355463220) (lf 64324987412517) (lf 64324987412517)) (node (lf 50033349713947) (lf 1004423674189283364) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138689183988937637950) (lf 828752495148040204) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 99516339626117) (lf 100061195714584) (lf 990893079265771576) (lf 99516339626117)) (node (lf 1126004372998078618) (lf 138551887888468) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876611) (lf 122607895019576) (lf 876611) (lf 876611)) (node (lf 3473695) (lf 115455969345548) (lf 3473695) (lf 3473695))) (node (node (lf 221207) (lf 963882480913006620) (lf 7248609340) (lf 221207)) (node (lf 12027736550504384708614) (lf 122604673400840) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314408036) (lf 1004423676739420234) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178833) (lf 9932996668) (lf 3178833) (lf 3178833))) (node (node (lf 1400875) (lf 16913105020) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 134148203995148) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023667) (lf 882780298318807048) (lf 2023667) (lf 2023667)) (node (lf 3506557) (lf 990882084149493796) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p31818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16b4203436d887e10dc7b39137226603bc1b647118a420d72362c5210e22442c92387570d821b740158e3f1d82022c3624711805638fc76080350116148429d8fef1fea1c2436086dd0d8b075c89445018cba16120ebc03501a6029a015d261227a143c286850b0a0e34240eb80210052022c01584fb09fa140c2db85b9226642fc3b5910b0a763fbc89d8501223e026c8418ec10076497438286b90e221c5410486c505d6412413882a903da015c88a839f0732116c22c82ca8a03075c89d9261227a00ac2db91330a0213f404580290a4214342858429225211ec2d683b9242e16023b5c02b0a02498489e876b226e10fc290835b0eae1b043eb924c8ed7498489e802b0a0213f40eb80290a421dac88f836d22520d6c89d92518eae16b436087d70b011dae0eb9261227a00ac2db91330a0213f404580290a42143428592470ea61ae43b583b908f610a2926d261227a00ac27e913b0a4249cc2c2436d8a1a142c21b9256805744ec0eb852100563fbc29d910b248e1d5c360836d0fae447c04d90830ad249421b6c56703ae00ac7f7853b2216498489e8521225216b42c08349011600a4290850d0a161f4c3eb86b90d821dac3ab83b906b611ec21b924c8057075c93085210382074429e836d069a159c015839f225244542d685450b02499e28286c98fa61fdc3de402b8ace00aa1b6d261227a447c760803b06da412436287150d721c1492e46c583ae447c04d90830ad2070404580210a1e141c103821d03f10db60eb8ec10076026c841856924c2074429e81c100420064290850d0a0e151c7fa87050d721ef4282834b222a0e7c1cb83bf06d9075e7b381d70a1e1434930913d24ea3fbc93486c92216011401880df0382148428480ed217e16e40ea87050d721c9412a82eb24ce420c10b86c5044e4122362c50924c244f40eb92751fde49a4287850d0d92442c022803101da42fc06f81c10b72148489d81d50e0a1ae4392825505d6499c8418217043a03bc89986c5086a44dc3de8711069e151c28281eb0ace015c88f911507ae0e7c1b65267a4ea3fbc0e09261227a075c287850d24d21b248858045006203b485f85b901be148489d81d50e0a1ae43928253055203bc89987bd069e141c2b485050a8e07ec82441d5838207520edc1c10076076a362c70b0d8a1fb493390fca4fb16b493bc5670b0149a6287850d04fe3d9c85f804101da00c2364c6c900823d9a364d2751fde00fc0eb9261227a1484287850d006249a43ad86c90e1a00fc0e081db04fe49dc7b3527b838249e614381daa4eb075c930913d0a1e1434021913b0062493c29d910b2276148493a8ec0a4ef03b485f5275807a49a43ab86c10fae49cc2c1526986920d847b3843701de44ca931c5690b01491632f858283af43f402e90490386498489e852103ae3fbc143913b24c607520ebc1d70a76491488541d7a4d2017482481d72216017c88a834b0a4244ec1ae87570d821f5c930913d21fa197c9278582a4e7197c87e527186ba1614937c75724db1fcc3eb41d78386148429d81d71fdd49ae29d8feea4d344ec931c52124c5499e143865f0bc949960ad8102a4c71c1c35e87c900be44542a2924f0ab9494e9298714a4c314e47f78537221600fc1a4852106ba14e47f78537221600fc290925f8eb61b243868ff4a4bb070429081db050e43f292dc60f02420b2292cc1c103b5495e8998487085149563b592538fee1d4a928c581249f16b4894402ba27644e4290850701160d3489485ad0056160490b83b6805700ac01083e507ce0e5c88a524d885244ca925c0210032020a924c76b0fee1c12923c34906ba491601e8ec0a487183c090846282171dac3fb86d8820b18e424f40898216006c08240878112005c043523d89ba13c22c3c3552479160e2c384f50b05490691b8100a47f159c2c2523d8aee026c1e8523b9f020a647ae523989f2157291bc0eb01d206921fdc5a307f519d61a8836c8ce719cc3408674a3f7073c14a91faa443002400192208e27138c1fd46cd8d9a1c4a3b3c7b90ecd485690a8714a46b1fdc3b5523386a20dca3afc6b90ebd48c60768106a45f1d7c3fb87c6a4230d44908522d8fee1c52915c7610ed91ce636687388f231b143c8522980120004913c54506f9489635e87c88e531b143945223806a00e476e47618d7a1d82910c567076d487e1a88370a43b0edc90dc7730e3548662c292178ed648563fb87d2a4271a7c2d852118a6e0dca907c0ed02111dce3648772a41b1fdc38847278e4e1c5e3f98716a417151c2af520981de0422372c7e50dc9481e08d811f0061481608e81190061480e31c814d093d480603481fa867b0c8c19e51ff812a08a410b51fd851a03b413651fb81da171c13651f98316064c0b950c38296052486151f78d121a1c0b6816f034947c68f891f7217a09f489851f7850609d487651f1a18e43e413c916ea16f06340ca81729feb07040eb4fdf9fea3f7c85b5005a3e2401413a82811fc1401686382771ff53f7e7ef900504ee433a8fac6890d0208441804ff59fea0a0c13a82811fc53f7e13c82851fbd42de7fa90b6a18703b4018851b04dd3fd67fa827d050e3f727facff504f6430a85bcfe5216e09fc88251f3a20216b488151f1a17a3fb413d90f8a3df10bc21c8fb29c0b381401a80371cc93816702803b1bed) (ReplayFast.packedGroup 6 0x1fdc3c5467f901619fa403c80f0cfd200e403867e8f8b203433f47c3901219fa3e0c8030cfd14163e085048f7f1efc28247bd8f7a1412381c7c50a091c063e18504830f1c040c346ff8dfe061a37ec703030d1b2e37e8186802b1b2c00a46c78d8e0052361c6c300291afe35f80148d771aec00a46b78d6e005293cc1c10a5649e297dc04924650bbe19282ee85e30c94178448389ae120a226c4d90899112e26c844a889f136422743ef89b60fba1dac34d07690ee61a683b887670d341d9441b869e106a70ac32d1c290dc61a88370820b137c08244f189ba13c21a2c32b06894b0e0e592c2a59b0d4496652d1839a4b4295dc32d25754b2e1ab92caa53715b494d525d8ba2497297cc52f03b51b161a586c4a40712fc9014233866208ca0f0c1c903c10ffe27183fe86df0d441b7449b89be126a1b5c35106d50f561aa83d4879f0d541e743cd86aa0f328fec1cf23f90fe627183f887ef138c1fb43fd89c60ff2163c32f058d0b2e19782ca859b0cbc166442386ae108a181c32d06050bf619682fc85f70cb417d41fb839607ea0fbc1cb03ed07f60e581fca3ff07348ff4269839e09a2136c1cf04d910ae1ab842a884b0d5c21241f5839607d21ccc3530731119e270846688cb1384232446389c2118a162c32f05890b2619782c884e3073c138426b839e09aa137c1cf04dd085e0e6821687370d4c1cd439786a60e5a1c9c35307250e561a9839487a30d541e843d386aa0f4a214c3570851117e270845e88c3138423044ed89ba13b2251c4df0945127e26f849e893b137c24e44a189be1282275c4dd09d513a626e84e889df137427752e986a64ba2960c357258149ce29c9272a533072494c524389c2490a0bbc1cf02ed496e197925aa5ef012490852f580824b1408046eb8fea1baa979c5ad1fd907e62aa81f88e631fd439852f1829605c2977c1f503ee005c28381e0a5db178c1af875b0fdd4bae2a98620a5d301a42aa839a8183073c31d863504e102f606080bd00610d7e1a4835ea3eb054c8fa52e795ba16ca972d2e5086210f47c452e59f6210dc7c552e393aa236c16a89bc884f0d5c2134f2d9e6210f479652e183560c1c96fc13d02c94b760aa80b703491bee3a886faa5730514319840d0905385631d82fc95bf4ae478a4371808a0dc256ec5950b26147a56acad515ba103456f4df79c1a38540b08df6a5b7017496cc04100fd109e2e88426a5af05240b852d58d4e19ba969c4e10c160e1c232442781f2109a968c3550aee147a17fc32d05fd4b3e021805d00fd1c763a1871c86e70f5c1b952cd80960dca965c0ef08514b2600f802700fd4b1e0208103258b008c03f4c7b98fe31d42168c7aa58701740fd52c189be138421152bf8aa6153c34e4253838e094a95ec35701de109a95dc63b05fd4ae678d84331e3d4ade2b481c50d910d163558344a56b0d5c21352b38f9e1b563dc86d48d9b0104042454981620892158c5490b760ac428281ed0d9a1f12180c32d06014ac6196863b06014abe0a58172a55b4a9495545a18a4e157a2cec5a10b3a147a955c1c5011e0822278c6b309e14aa6293835ea54f15a40e2808f250e0824952d22d0db14a8e0238100a5431a2c3408626a43b0d342b6921d25354a7e01e8360a53b0cb42e185c705f94a6e0e2809304110d862968360a4a714b42b48349038a023c01e820924a60d823adc7b90eb54a6629d804b03c14a5e34686810b654a5628885130c8d21ae2aa886aa5270cac35a81bd06894a4635a84eea51f1aac338528d8b1e0ca40588222a5171a8419d527383920a749395289869214b41ae5287811e075a942c52b0cbe1612941d13d0d4a1a72940c35309c613841cd526b8d6a49aa93fc093040d1c963fb8724a4eb072414b9273808e0782935c4dd037a13c2934c0bb01b9403680685330a5e46aa806d00b0a564032930d261233214c48f152618a5614b48cd525d81f210aa15ac3270569495e1b68754a49f00e41ae524d86a6018c062839a83f3072c034822f03f1491e018920504ca0b2238fc8050e3d48060c781a101b91bd63fe86f4a27b18dc31a851ea26715bc2d24d09839607e2435c1cb2401219e19583448faf18e425f867087f7138c06283fa8da3137c19686450d3905de2e880f904d905d60ba818902ed1b2628286c90b09076629481d88d8b152c02b837e8a2b025c28b85150a22085c0a780308d833fd435ec0730c531c1c1b6c7f90da100ae89c802b1c7e1af41b6911f227614843628fef1fea1c2436087d70ace18a4927857e8f93056c23d864909a11c563e3855e8d8b00ac71f853b22161af41b6911f069a148489d856724e218a6930913d24e644ea312c6290d06189235ec039006e49ac885436d8d8a498489e85210a1a14241b68349069e442c899853b1fde44ec38a83d3090e124c89b91290cba16b443588670d4e19b21b6c52106da442c29d8fef22763fd489485ad0a421c1c38486bd0d821f243eb876b8aba13e42c0471587ae44dc894865d0b5a3fd4388c5830d7349b4384436da4c244f438887570d821f5c1b69137225244ec32e85ad0b050db6930913d06da00ac38887550d7a1e043a986b90f160d6438a847b090e44cc7b385b70836037c07390bf0ed60eb4573476b897a14f4023829102111c56362802b1c7e143428483d507ca44ec8948ec101a6)) (q (ReplayFast.packedGroup 6 0x325e1d18370945f28bca048c949467178c3ef870a945f503c624832f0656503464b8c99065e0cac518832d145e1a443448309060e28ec49e8671098e28caa07d40f2825325e197832b05d2325aa0ec5b90bc5506e2f194118fe21c3c92c4c97a8220caca0b8c96a8331714965541791a60b544d35415865e0cac17454138d120cbc34b832b05d21882a08d409192a0cbc19594111892503613b940ca823502464a832f0656503c65a82792819503e9398c06a81b0ba464b540b808614e40f05409865a0cbc9e08c06a80f0cbc198940580ba07d2a01c58f0b5d50060c6819502e14ffe9ff8a45061228f29ffc30d06262a529fecb0d15ee100445753fb807e497c1ad45cb8b9e172a9fcc6b326054fde0c984a28b2302d42c853f5836605ca9f9c1570c8a127a9f8c6af0c454fbe05b80b900614fa635793e8a7031aa49c05301a6020cfa9f6c13d0c620bba9f5c4c127d51fce0de87f2a7d71aa433853e9836e13b29f3c1bb24794f963878702a7c74814018825905914f8612e82fea7bf12ac2548b5aa7bb058473b40f78242119a079c0f701e606929edc1af06261a8416b833aa7b30cb40a581a4a707030c2cb9382a7af052c18053d5829a0f0425053d38b4603141fe53d18092041a9e7c2f10e771cec3a353cda73a0d729e5c14b25754f2609f84a902c94db63e0936ca78f082c180536fa6de03529e2c1a702c94ec69d88164a787010404053bd822e4ef29e0c0ed04d14efe0908464a77b136419285fd048a0ad615a8733100d4eee1ab835509394ee61e1815509414ed61dd93b4a76f045c2fe924ea76b1a0434284a12767065438952b981ae4ae40b253b18df21cf29d7c6330cc94eb609f8482a757065425053a9a44a1efa9d3c7610db54e9601e835d2747029c9d0c6e30eb94e7e10480530d8e1c6a9cec55f273748943aa539982ea42dc0b980dd008201ec0a453978082041a9cac64304260c029c9c04124e200c29c8d27100fd4e3e0228674a71b1bac3a4833ea63b18e498e538b80824e2691b8106a70f055c17f5385822610342255383870a0ff29c0c4c109dd4dfe0db84c326891206206848082cf0cf40b3937d8df21d323fac7f509094dee99c835e898b1aa42625379808e07829bbc05d00611b0e39486c2a68f04f49a34149828e05240185347861e4d1a9bac11102654dce0a68172a6e3171495e536f8dca1bfa9b6c7e10b5d4dae0a592b0a6d31a0c3458670a6cf16149b2c6e30fb94d8e10b821aa6c31aa49afc63b0ce14d76303869c8b2316441f645cb8b961a729adc59104454d660da92aea6af157c9aad2250e0d4d4e01e80aaa6a3017c040534f8aea085a9a6c639096e19c29a5c6b70e0a4962994c31526514d260ff928ca68f18c417853458d6613ba9a1c537243d1fb619e86670f871fb43a3444f8f861e6c2275341829a4c7299fd2250fa94cf61d783eca6771aa42609302a6731c3c3ae5337a40a0b2a99ac64509454cce26984a08df71e9437946338df620020a2c1450c660bc2998c16725720352997c05d1a114cb62cc85b2a657044c09953298d420cf2993c14d09414c962aa8398a647065406e5321827e12ac98fc62f09094c761dd84a0a63714bc98cd2f9262f1ae42c2531587760fea989c1b7098613ba988c38107f14c3e1c083fd0d261192378c12d0de21eb2986c1ab26171a8c19e5309897213ba980c6e70e9913162629300a60f010c0f053058fc616c2981c1bb09dd4c060db84ee8ddf1bbc3a652ff827e18bc97ec40d09054b7611d8086a5731b9437b52a98f221d62948c62f09054a2e0db923ca4ff1d6c380471d8e3a1c0a93dc3e307ba0eec266527180b2016c0d2524f830e1f12923c53125d9489e2cb85b2a43b0e0423250c38166035a407c0f90ba209ba406c6650a56199a38ac5310e29202e197924690130d2493842b183860ac2360c0370d8120169728f928a0314ac28047fd839e430a3fdc4df25b91fe626b92b88fef00e495447f5812648721b9c35506e5152619485488fe7137494847e586464a2a1b0c34906c11eee1a4924e8f7315b493f47ab8696489a3a8c53324f507660e081d8849f071c12741d38382074a19fc323067d088e1948222840b07141024209838a0822103c1c5040d0de61a5837886ff0d2c1bf41ed838607b20f5c1c303d508961948224876f0d341db42b7864e0ada159c3270565080e0e2820284ab071c12a4251838e094219dc32306750ce6191833886bb0d241ae435b86920d6a20cc34f08310dee1a5837a86fb0d2c1be4417869e105a20ec34f0839121626b848487db136c1f6448189ae120237ec7510df91d3e3a8874e8e671d4439946f18ea21bc20c3c7bb030d1be63dd86f88ef71eec3bd47438f761eaa373c7bb0dcd1bbe3dd86ee802b1d0c00a47418e861d02387c7430e1d1b8e3a186e28daf1d0c36b472b8e861caa363c7b90d8d1ed63dc87b48f471ee43d147878f721e1a370c7b90dc11f8e3f287e28ef31f943bc47218fca1c82397c7f50e5d1e6e3fa879a8fdb1ff43fd47a78ffa1e9a3cbc7fd0f2d1cee3fe873a8f8320143e046cb900a1b2a3d2c8050f491f7e3ef87ec8f671f7c3d947a18fbe1e8239fc7df0e7d1cde3ef87368f631fcc3d847838fe61e0a3b7c7f30edd1b763f986dc8f031fe43c047358ff21cd23dec7f70f791ade3fb86b68f17) (ReplayFast.packedGroup 6 0x37bca9985b70a620d7c3ac87df0bba37a432f8d30aa97056c0445549a88a3612aa3c4372a6754cc61d554589c2138c02f839f0729550e06983e7117555060ad80aa88571464215553f89ba2d6aa9ec4df09c654ee04d857707a954e62e3826eaa6f0f5c1e755358c921332a99d5211b710f3e26f84e3079e0f3400c8509246554c634786870ce124764688919095624729adc5c70be902d605a935aaa5f0e84a8c46d38dba1b4aa96c6a30b1a06c4200952ba60a0cfaa94c6dd0d7d4c16982874a8f871f0c33255278c5201e2a92c6870d2a187aa91c4e109be16d42db8be701de10aaa90c4e109be5472951c0ed2545547e2e292c0aa3b03bc212551b97ae4ba45df551980be0e52a8bc64502ae0c023f6c6a10c5e1fb2992c06926495266a4c835aa647062499155158d5e4c0aa89c05703d552e604894b8aa2309543939428a8cb02442b39464aa1f1ab430f950d8d2616caa85d267289d541e20584a52a0d13c623b84f0aa1318e424d5507893611f458e55058a523fd2a81c60308bd54062bb83d2a9ff148ca5a93551fe953f635685b2a9f70da41b389e68d871b0c12a54f981a602b2a7bc00b014553d604880a681cb0d3c072808d0d6d53ce264814d09a553c60a684a2a9df180c23c54eda6ae3fd2a75c7051fe9539604894e4a9d3056ca2254e78a8a01541be54e58ace0edaa71c2b903f5538615c826c8be71a2c34185f30cdd03de30780f6a9bf0e4c1cd805f07594866048856724320eda6ffc03b006e37faa6ec21102a60beaa69c0e704f60954a699258a9af537427b81d50e0a48b439294d6a9bb0944a1d87290e16074aa6dcbc528c209cc13b9415179553662e284872595535e128824f09fa003c10454d58a6a00fc92c54d38e4a1c12a68d3290d961d120b3c1ab02cd533e07385bf08351c0e51781c3065a0cc40f381e50e061adc2b294cd8116085aa65c00f04a9514e29a803f28a553262b48584a98f0954a62c72b0e052a36392825292a70cb4197832b15122a3418a8952a97b0c3c54c47158e2a52f45db54c3a4da4a12a60c7e70bbd52f65f18bb0a8bb0cb419785c7052609aaa08d20d03d52f8e196832f05224f0238ac1d11a9e2f8c38a8c3688334aa420c537b80a61b02621c32d065e171c147826a97c72f8c5e84c3d8612177a5f1c32f065a4f04139803f28220cbc19693c104e651f42da91fb28822f8c6128bfc8e2b0cb419794bd007e1c5461e93c0984b10dc2f14715a97a00fca20832d065e309438a84371886171c1358c3d84e6517238ac03f065a0cbc38a8c430b8e09ac139937a8e2b51046128349145e151c0e1832d065e0cc42db94c104e609a413580290a32085c60587150f7a15a461e54c1807e4dee9bd81d8a8bb51740ec54bd865a0cbca5e8273297f4f0460c54bda97a07522adc5470ab552f6517854726ad52ee198832b048114062b48500a97311f41dc54b78a8a157a35cc6b90b0152d62a294b38b5a1572a58c07325661572a57c3ab243d52b62b48567199a51a46c0522b85da50ea910c3e7244248ac9144bd9978251a45ec54ab8a8a1572a54c5230a8a16b42ae933f0b01529e91583b6945f28bca0394a58d361a24a51c33106564804a50c5b304811c6ea15871b0dc250baa4fc33106564804120549d8a4e526e1ae9499a90a1d52a4bc5c5256952561768cbca92700fc01c8b84a923146410b548f811e024465e94691a7d52361429258a91715b438e929aa90f521c3aa5489a4e618826a7cd4f0a52149c62d4d4f9a9e14d46405487a44a1682a42d2250ab5520e2a29481a6ae0752a3fc0e70d6d51f6196832f28f703b41385417a82e268aa3cc05500e951de13d8d14a8eb00f41ae93a1285d51ce00b94718046041aa10c03f1fea1c1c9129420a8df023c053546d8ea60d7292fd25f06b951ae3878ff4a8d30cb419894678aee026c10b4cb18b7e4f92655d3a90abd329e9aa855c994715a43de4c9b8f221d9264cc52926ae0762314c6291fe9325626d80b5030d324e2998dea98931c143af87aa945f28bc6584bbd873e0dc2517ca2f1779301e29792590d7248fa517cc93192a31242978c07194e28bc13992f90e1249b42c286631931301e64a8c49145e09cc60394611935327e02f8084980f328c6038cb1193e32ac2d68c9325f6148464a8c49145e09cc2c087dd28c71c3c0ea4c9f994632546248a2f04e6518c64d83d71962327c5de852f192600ec97c809128cb1c143868709246a1b8493683b7014e10042c05463992a3124517827328c314d401f945fa4b25176386945b8eb60d72a2cd37d02c9515e04894558e1a1b840555453a6f64962a28c54506f1513e2d68580a89b1144a25c05f07315126049856d0771511e04881d6a88b02440554aaf860e0c5455754438d121a5c3105441865a0cbca1fc0f90ba209c2a1ec70b285b1f7c2ef4c938ad250b4649457fa4da15faa1dc003000a08243938254a8731c3437080a6996b121c2684c95980e28bc348832d0d120a741488cb5192a326410c8cb10cde324ca1bc65f05da274aa1ac5c704d550ce1838a42a8634d94055542f811e02aaa16c32d066215942b382170136327aa15c2ed285315a495554278dba1c2249fc941127e0c244a854258a8a01541bf54238a6e0dc2a10c5450b41507e22892bca81f16fc0738418a81b03bc08354098a6e))) (q (q (ReplayFast.packedGroup 6 0x155a08acd89022a195401e803b1ab24a6464546558d762ea432a8d89022a02441a6888f0ee61d4c3ae86e30e1e5414645804710ba5504084485d81be03b435b81c719ed1dce35d8ba91b120454447877310ba322a3b9c0470ee52176294885d29d51dce0f092990a421dca434c2190601217632a8091069a070429486b701be041c024877386ba356235dcd8900820454a38888f0082024403f80850192369c05386e30eba1aec6ac852706b91aeea908dbd2a8a0e8c6b888911ba10456048834d2a4236f44478273022a0a5c1468c8b19ee070401d8ba301ce1c1438686b70dc2013c32a8ba9008201fc06480a68cab1384271805500a616866b892e91965045613995211b7a223c0cf86951a22168414e82951a6e322c1648cf7038214a401d8ba301ce16fca6987050d6e0bb4392804f19a6094c15581151965168634386950c41113eaa28c63244231c220ad54b01550dde9d0835c814b307c052888f089e308c1f38c410a4616b4a7294850ed9029660f888f183a02941bb8c1b1882138c27092e9181255145c18053006a551c61481c301220d3422785230ace10543e394b31845105635b84150f790dde447803d0a4e0d743aa9225089e157a052cc1d014a306caa28b83111e1a640d186870322137c61180dd188216cc06985ad1189029644780910a4e00f41ae8753246a19541dc4013911e0ddc0098c35183e311c29280a5183600f421f835f0eaa48942d0844f89c2138c2a3854518124ba460e40a5911e1a1c34a861f014a30a423e844e8cab159c620444f8346064426f8c230caa1aec60e95451706037422746bb89be138c1f38af48cab308c0d1819109be138c1ce83a3183a2e0c06e9542814b0d44048834d09c2137c92e8c11258210940e385130a16037c0118c9725022e0c60e8c23006a0f9c02a86bb0ec2539a009c377034613740c884e310ba004ca9080a52a4a21a41ce83a301ba19546c98d65173a0f9c06988bc8cab0ddc42e8013014a54944348655086a1dca434c4dd09c211e23b9cdad034606441ce83a31aea03745d783e701a622e232ac37710ba029434783df2a0d113e06988ac814b54846bd8d8d086a1a3c343866d1b120f7c32e8b22802721741bb888f0d1e1a1c61d952100260d24293803d014a113c6bd8d8d086616dc1af87530c9a1ef433683e11b121974434464d89c2138c2a3854519424ba46b0444f807a223c29383492a42138427180910c9a3704227843f0fee1d5491294b71aca4ba49058ca48c9b00f421994b924aa0d7a227c88f0a4e54846e08b9d087e19341af8d650ea648d41db83e71b25029642e83771876004c447952109ba138c2278d7b1b8202440528b9d0c9a35941ed8d9307ce2c5a052d521014a034c6c940a5887e00f4293835f0eba1b8c05281611a4d193627084e32a5d113e1bb885d1876004c219803d111e149c1af8755244a13e42d040138026350a20dc4e109c6151c2a28c9d25d234f2009cd5f2a42352c44784690025045611381f48027149421a847d0b6e0d345b884d51952105c20d8013022a32bca5c87710ee61f7c38085dd0a82150c2a2864d0caa113a657c5671ab132a63c587e70bba198468c4c3b86ee5492597c0411653017404248bb89c2138c65b92e91ae921761ef95211b6a223c34c868709c2137c6ef8d9b0b6616b45978b29081a2c82208c4e109c6151c2a28ca925d235a21bbc88f187632bc6788ccf1a9a0f6c01e888f0a4e547c6da8091069a138426f84e31a622c6c58e8b1110ba0d7c207841107621d4c35b87bd009e0ddc45d4d31807a223ca8f8db501221a6434384e11bbe34c42068d530b662ca26a9c5ad1b3534c62b385270772343691a946c999f33c404883db1a1a149c01e8ccf06ba1d7437180ab09ba137c2548b2c9a1b547c26e84df1a9611f45964cf1aa3e35ec6bf8d4308660f6c667c4dd163d32be1ef92f6990b089c0fe4c3baa3e30d460f8c291882148c2b394b9246a1f4c91f8bf58cc6305a5d1c52903b522ee29f92811ad122de2e380ed052a09ba449d42f27420d82447cda1111e22ec343819103321a544498c3b0c4e0a6c0b980889127223c6e588bb190a354ca8f8db909c2138c5fa95371b0a30ec449815b112235b49749545195e2e8c029803501a653e436980729123111c1f388909127137426f80890bde1332448c4dd09c2138c5a1488f917632146a985372a3e36e40d184dd09c20644271940908f20e745d18da11ada30ec024888f1bb60dcc5fa80dd1b0a034c1f388b9116d223e2528c851aa6368445d9409174634c4a8f8db9034613840c8819909be2fd40b980dd01a605844488893081a223a642cd31199e321429a803f1176547c6dc9533085e372c30d8d0d0502517a667c8bb1876011c14e8107011203b40ad8cf117ea34c46f4803d0a5a0d7438d875d199e1b8ca9e95489383276c16a89c0aaa3015c2a5837caa67137450548bbaa66354c34386951176187caa7c4dd09c20e8c23c48bb97462fd4a998d531176068c0c88da101ba034c26e88beaa8f138426f84252582008c2899280917722ec61d4def8ede539245dcdef0346137427081912a4236e421a84311bb6372c23c839d07462fd46d080dd1ada2e8c06988b907ce54dc6c248b989c2137c27188b9081a22eaa99cdef2a8e54cc01e8bf4aa9b03b40238106aa67) (ReplayFast.packedGroup 6 0x13849748bbf0a4654845f3834f008e548c45e88c30fce17745c1c65f179d230e2a381c30a461ef42808567178654f45ee48bd886e10c45e98bed0a7622ee1ce921e8d771a1c34a94888a0307142918ca288372ea4600441181da0a44137850b03c10f3e16b812f0dde0cea0d1c0e70b7e531a052c16101550026004888f079e1044052953d181a148ca9b8c1b007a22ea052c411014a30c45ca8c05001254f460683cf186a068c6238baf0a02306c3ed853b192e1b8461192871705068e44783cf08220024a9e8c0d014a30c461a869903461a1c0c8951f1852106c60d94090b66308c5c180dd0b5a034c35d441b8ad2148c01e88bc814b1a1c34a84690c3e0024a9e8411181a223c1e785230836547c6149537183600f421780a506bd106e208841b2a3e30a220dc411186a10b41e78411083522f65fa88088837223c34c868709ba16cc4618c2288230f3c5ca8009111e1a6434384dd0822106ca9088bd18f616cc63888c38b5a2d6245ec88f2a7a313420d8c7f117a31742b4852318e2513c3ed86e1250e230a45ec569011e148c1a4803d175e3244a908c7508664a7c92987530eba1d5c175878b0dc649b445b80ab0b0a314425594ce8a0b12ac5aa441baa7a3134a9b8b9b18b9104644783cf001222f420895212a7a106c2828c091736331a604d53d0b6e49cc5cd8cd48a0b548434781991a9616dc2df8d5f19c20c0445b441baa42148ca9e8505197e106c6a581c50ad20d3ca858d468a0b54f42828b9b807a148c45dc35d014b15a4047803d0149141629188bb2a42331c1a48437253e1d643ef85dd0cbe32ea208c8bd111e148ca9e8411199632fc1a49521198e10cc94f87590fbe2e6c2db8504973754f445dd27319a9141632e85dc882322f44479521181210449398d5e8823223c45e9521181222ec2b48523069200f420885050b6a2e6c6e084330b7e494c67d82eb01da0a441374b9b8a720a74a9885f49177223c2a3854524e622ea282c03d069215a40e285050f7a1b2436e8753285e12b494f4411838a011c44784df09c610446f18539053a54c42fa85b50a3214141ea86dd00522e6a604c569038a148c6048349175e10446da84370b6e49fc94f4c098ad207142918d4b083635341a7865d0b6e1b225d7c349087e1404937929e975314e493a4b5d8a7649d245ed2732a4254f444786990d1e1a1c26e81992a6e19b42d9929904e60a4418088bd175207142b48b5d1a4e33a432f82ed15652d76291834f0b6e2d74942865f0fb21b243ef8411086a17925aecd2316ba34aa45eccd51b8234ec67d85bf01ce22f25d4ccc7199633145aec65d086a16b45ae45a18ad252a21e7cb95111e310464583cf0a4a30221e7c88f001231045ca8c8b2a4236f4a9e8cd30b42137c2718baf079a15941e78d59007a2ea43a9835f086e30269398df4975307145d44baf801254f45ca8c8b18822ebc01e8c08975f223c0048c41172a322ca9e8baf06ba30266ac83d71bbe334c347868709ba066493992991bea19b414883011a6e33dc176866115652ebe6208c8b2a4236f43ac87df175e0f5c6ef9273253237d413985b7086a178a5d7cc41191635643a995211b7a0d3ca9e8cd3038a168426f84e324e637d42db84370f7a15941ea8029175e09cc9764baf8eba1b8c0238b9a8b43138427185470a8a16825d4c34f245a1ef495585bf0b6e0bac67b88b71be92e763ae86e328dd2e6ea17815b02012e56004953d1723074410d4b7184e6022257acca71fe923161438ba29187553c5c347738a76325a35dc4e109be1dca32ac0e704a919361f39550889f4e8405541158e4a0942052c4dd09be2312009c1a92571002600980a5022a195432685670122002444785232a421a6434384dd09be230c35d8af50c9248642c287db0dc253d4055815b099631c42d983dd01a60f9c227954518c52bd600980a50caa0454447852300121934048856711861aec26e84df099a056c05586e30fba49f463848c389ba137c38687090dc2230a42ec041258a041a35dc115111e148c0048ff48c9b002444781150a4631a47fa888f0e0e48943268523296635e232ac0a5111e045429195210caa35ec326885c8cab004c05281150ace0244a9086550d760024447852309ba137c1ae88c58eba1d5c37188c3a4da02ac2c288c182b654d235dc88f0a46350c20d8d4b069a49cc6af85b70d7522f617695108d77086468c86bb197d22e62a3805303d521761a792730432363468d8cc10b6e1aee32f92b68cab011c00481152a42223c34c81a30d0e13840c884df0caa16cc06e844f0d7635ec6bc85ad01a61dce46088c5081a230a35dc5230d1e1a1c26e84df0122159c35d87730b0a1f6c37080ab02b6133494c829d0cdd1dce29d84dd09be1924266815b1a46197c6d6829d0bea08642e38cc50e36339a35dc0910a4649f49b281d6889f148c26e84e1172a2e745cd80910ace16b493e87d3246a0ee45ac840d16c90026019803d006a00ec0048c691a8619545ca4009807600d401e8115111e002462e844f170d00262b38009000e223c29195210d76106c6a592731abe16dc364865f1a311aee019888f0d0e1a5429d9275243e19545cd922117220e7431346558a760d440e495210d321a3c0d1868709ba066434a84df2a8a49cc0f08291043219bc2e9809d0af2133428f80fd26ee)) (q (ReplayFast.packedGroup 6 0x25be185830d12dd555629388bc911b06bc0d3888caaa703e421454d384ae534c17f4ddf9bbe48f2aa4c68d0d0a19baaa3c34b2a87159c36446558b721952aa0c0fd02e14e66346869327312a561858a94aa7b095ca6e553784220272a9ac09715c554ce01f8f8aaa5f25ac54e830f15c154a6876827b204d549e7fd90c704fe45baa91c0ef02050ace08882b2aa430c244ac551b8a9a0e6aa89c68d0d0a186c337550b8b8e09b2a83c0bb07f153e613f8f5895c715c410b4a9f8a9a0e4a4b6cae312da0c3c54f4a918226044454853a9a79a4ea24b1c30506220c4c4b150618a8e4182a75c907034e25aa92bc52f24ad537e2968d84a9b7018c1cb54d383260b22a67c121277e0b32a63c02902055226a4486e8a97304fc0c354b580b6048aa57c25f1afd4f2618893c8a917537c1d25489827e1b2a3f2c5130a3216923cbc1af062a12b43f287490e9a1bac37c8796a8e3062c2314c95827a3252336c4c70cd94e1e12f9386a8db0b24163811d1a114d062569340a8bf071c0d1544f88ee4f9a6e0c1cb039e0b1a3cbcdc1025d110622087970f31508625694139a4e0c3c09e93b09883167c620541184be0bfa7dbcfb7085e3e429f6c4c326054fae34d8699246e040a9eac46308be047c1cb53cd86ae0d4c22f53bf839e0d5c2e8851ea753481c23253a184c6174a959c4652566117a9cdd2b509454e66251819308cd4dde317813f26831994319c63302c94c9e25f9326a65354a4055531d84ae496a984c121059906f60de9380889b045c22652b78d0a1a4c95b52ff8d0a1a4c17386209387044408989c2a5df0b9431052ed835a2292966c189093d4b06206844ca5731de41f752b788ee187a959c11b08514a7e3778c5c9e2f04440974c7598ea3c8263dcc7b1e2d4a062a28c98a4ff015405694aaa4fb48dc091525d85e6069292bc0372a4d494607a81a4a287198c32f91428c97192c3e0524982ae053c2145203806e306c02a86bca0bf04841654f4b88e6189a701c03b1d8937fea0887049beb008c0404de9806e00ec701457f8afe1c226f1c54b2a25377e0c584649bb706ac18a87e49ba31e9c3a34dcb81e610a20bdc03b02d651ba0bcc03b015205aea138ff482d349241dc413582d205e40b54131826a05ec0984dc182fe05926dec06503f536e640782cc9b6b055c1814dad80d2342215fc065057d369e0298d849b43019c22b83989b37006401080849b27186c29e4d8d80ba016c16642bf857e07ea6c4c0ed04d902b69598072815302b400180a89b0b00e403992570f7535fe0a582fe9af708c42d24d79836605c26bac05f072d068e1a781a29ae3149c9e64d6d8b7e534a6b4c34d2915202e28d880a901314b44044c698e2a31a26b2c03b29fd029604780a49ac300f41ae4d5f8a4652ca6acc03529f1354e291944e9a9b00ec7fa4d4b807a0d7a6a3c5232969350e296923e9a7b148c93e4c958652325269bc4a925fd34c60e492ee99cf14d46734c71852e31c2695c03f1bfd349e18793ec9a4718ec9f54d1b836e4c2268cc4bd27a934460d5932899f712ec98e4cf7897a4d02678c349253d1ee60e287b899d3137c9014ce7807e0d72670c5450a8e417a66ec5270f7533560478569040d334e298835e999f121c1e94ccb83664e62663c3bf017e0fe2662c0410a6e0e7c90f4cc180be0e843664cbf8c1e4efa65dc20b2a2d32de0a6849e99671a4c34685d315b932be0338394995315bc1ea4ca5897a10a2651c54d072d328603181a4993b3d4c13d8f1c99170b8c0fb4c7f8a8e07aa63dcf4b04fe3e7263acf5704fe3f22638d273282531a6a6d8bd098c7172c1374c5d835e04ba626c1cb06a6155489e4883835606c40d788828f1f1ec43c7494d860a0c1c4a64c478aee026c26384bf07a531062cd851e986b12d41dd93b509de06240c684a10d1a1c4a618c0b3080216341f74c29837a1ad42764bbf8132123c1e9466d8d0a1a343364bb58d4a187a5cdc1b324d12e1e0da8866912314ec9664419986a10640048bec8833547c6148b87173610640048bef2a6e2f744488be0970f2e6c618842d088e13742708b52968b16b41f3844716891fde2168b50883330d40048bed176a21fca908c3517362f4c1ba83a5083621fc5cd8bbf06962cbc5c38c5118ea1fdc22385bf01ce10bc20c4b878a4e50823fbcb8718ea10bc3fb4bb5986a21fc5df91fb05722ed261dc28f04d930d661a8c3b17a700245e94c3b80122fec0048c3b08362f842918b9b296a1f443878bbb006e3fd261dd40916ff00245bf4c3588362e6c0048bbb17f600fca7f8be09863547c614c00917cd307629c8c1c984717bc4d64bbf80122efa3b3c7670e19307e29d804b295d307614c81e0917714ec02588ba983700dca824c118ace4a12606c2992815302615c826d0046538a5fac29925311a1e34c86870b652f0e2a28547173700245cd4bb58d2a1a1c3134ba98a720a4c9834b9b89c2138ca8d4b95851a48c2314c62900e92e0e5c18277050233725c1ccff04f63362461c2b904d522f601f925e90ff00245da487da4a20d7243bd39b29651aee2ac8567275117763e38558883700245da85dd111e106c5eb854517f6148c5fd8c011706548ca908be7069e1a3c34384e109be19bc95b8bc32a7a2f742b386c910fe21f420688768bbb2ea435d441b8d762fec447841b09c6) (ReplayFast.packedGroup 6 0x197c68b436189ae136421b85b7169e0d825b0c65d095d2d3e95484169693034cb0b43b389b6135c2b383b296830e7c042498989b61364a2847f78eb21e8423643b581220ed2040c081188913ae0218084810337b40408d8b09d61dfc26d8df30a1f16b420144eb89b6135c91a83b30ace37ca040d6211aba02041eb8df31122587c64787072b6e2ffa040d6211aba01241a884db09ae37846f9808127b648cc285850f1bda16b4201877f0ebe1fdc6ea84eb163a4b2c2168dbe8fef13641d1839d175a50946b944eb9bc2136c6ea84eb163e2c5c598842d27060f246df80ef006102066f096211aba01241a884db09b202041e183c107761fdc4378b3b1686481c4c48dd5085a36fc20f8af7167b0d441b19556931337ccb108d5d09b613646f685ad13120e8c1ce8403175a35cc3bf875f2849262626d8af68fef37cc6f096211aba01246f685ad09b61fdc456c6af26251fdea91810301d6127c08286810d1a16cc4c48b3d095a2d3a275c4e927d213ac3409523259902066f096211aba012426b84d916d202046ea84e927d213ac3419523031636fc23187f681032da4b108d5d1be6012426d84d709b237b42d6808116822d24238937f298e5792040cdf31bda16b45b484d709b20efc040962716c102066f996211aba37b42d68bff00920d445bc84d508e2487c456850f175a34e41f9838f0062020406d92369a73135cb058b0896d337cc6f084db09ae2d1c6f685ad16d2165c2d986a716d6198c69c48ad89ae034c5838b0927f222b2b14caef15ca2bb4b13c6b3244d587e26d961eac4b5804202560389b6580ab11c5bf083958865ff803d09b637cc94487552c3f1e0420185ad1bd901d601b8ff50e1a1b540298074ac3b16fc129561b898e19cab0cc5670771585e01a8072ac2b1da4b09c70f183558462a39486a9af4c1c283932e822b0aac0e994d70e0a13f408a559f838a567ab07c5e90bda3102b06c32f0c0a1a72a80c09b2a0158260349608ac171acc2cb84ef031a0ff2b04c555072d581e3058464a837172c13553b18a66506a9a3c13d27624d1a2e4c5cd0b921a72b02c43f1e3d580e67384032c031e0c3ab55ff8b86170434e40fb85fe03ec322863f084557f60b295fb8dea1d1c19c55f98c0217fc28f55f78d620b9c5c345af8b1a10042d7530183624c02afac6032be70e0490e819b07f9042ea7a810b29c94c0698080d68ddf1bbcab655f18c7218d43458475176a17b49598387227957be2c19365015157b62f48bb480f3180c232407780f2000403b55eb8d5e11dc27455e987262a7caf3c5510d3957961ef83d50a12487c1f155e38a120f52af0c50703c1575e9ff95d6945716342c78a2aabbf14ec90f55dd839608ca52cc40114b1576e26193e8abb306c419e55d795820c1455255d5a6020352ae9c5c50845020e041805900be0ff2ae8c18d032a35e4aa080ff27dd4f6e02486748f870c4c35087c327b536e60908cbf248636b46dc55cf8bde19caae6c3330481164605a85910ef61c8a20cc419111d572e357923cab930c2449155c7a9e635e426955b586a656d2ae2c9cb124e0c1c4ea55c38136519c9f08030aabf24944f2830f139126661848998aa5f557ca9755c18462568aadfca15143a12ac49955bd961e2afc18a8978a74f4e9c05455bb8a4e3582ad0c2112b4135ee2b88d7aa05f14d4817488d835a2232951c29125454e1e3229386ab7300dc0ec55b78a5e3532a27c6af289d52be31f94aea64f18e4993505f8c1e417a6d6c5551b5934663208d18ab6b153428f55b3a4de0d6a5cecb9d06b956c600d8023010956be571821aab5b24a44e6830713ad56ae2b783cca99f533c92155a9803a009404255a7a29e51847fe4805900a4b942178fb8a7d701049f5413382661bbc19c55a58a9a0fc46ba55a380ba563a3d8c4af0f621d5a24ac099092a0562ad0c15306013c6e79284371e3549a60dd92688a9f153c0fb559f8ada1c743dc55998d0a1a34acc559d84ae3852acdc46b142556662f7866eab2f15341d54d7b8a9e35eaacac5670ad241fa35ec52900aa1af24dfc8dd13ae0b544df52a5a50e4a9466a4f659ebe3dbc21b8f64ab270a9cab482a0a05f14b4293902eab2314a42978535234d563e2a78d08ab1b00fc64c558b8a9e08bc68455898a8e3262ac3c45b0945384e7078e13086e3862ac2c5b90bc9560e2db85e4ab03040c152557f93c224cc18389ceaafb17bc5da53d58a5e148c81546bd806e1af492c513387e244ca651cca327aa008c214557b8ace4c62abcc5b70bbd554e2e89552a31714bc92c505da316554482e53678ad2023c9b380a6aac314b480653399ca645fc80191550072337499c81d88347071417681a2a9d75584a7555778d1a1a1433853058d464c149865575a2b6459c8ba91771da635947fe557381e610929eac6930a9a4f5454f46998d361a646e55571835e06ac4674fb39f6610dc7c6556f8a5205eaab6c6a3067d22f629a88bcaad706bc096556981da040a0b1c1a702c5559e2f78620aacb062c0cd80dcaac70d4c1a883a6aac306bc0d588d0aabf557c184831512bd557e5598307132d557610593d68c6718c409e8632890718bc09f84ab0905199e285826e8c6718cc333533382a24ccaa9ac69b0d3215c410b9535012a0692aadc68d0d0a131c3385559895a0592aabd2d30a3d)))) (q (q (q (ReplayFast.packedGroup 6 0x2cac4bf83c70bb629a4afc8aa718820ff40d0869c954f05f426c85d30486097ca098aa68fef1e7c26b84d9164e2c94247848d090e1e7c20283670102135427384e506d62e9c1f983f116ee3684a2581a516e61fdc01c8b6e96ef13542a88b770d392e9e26a8b772bd12dd638795b6969f1a4c1f884668f3f1e7c5a6c4d708e62c7623a8b068f3f11cc3cf47f78a622eb45ba479f810210143cf84870fee10dc6db47f781021e7c58f848709b612d425d83bb16762d3421b8dbb0cbe34923cfc08109b61e7c1eb84b509760eec6ab8b4f16991ebe00c94c68f3f0d9c2028d510f3b4bec61c44058102101429287ae8f07089c6d6477f874212ba236c2371b5910160408525163a10146ab87f71b9e11b421f84371bba30fc6dd877f08a235bc4c4875f0ea60d7401e8bf88eff03bc212848707b911b62928d570fee373c26c835b0ea61d7c3c58989082e35bc6dd845108da311425a8b5288db135c26c8b50880b2fe41b3846d1b9e325c5d384db01a610143bf875f131235bc1ce8bff243d11b658e83670102136c236843b1bba0f5c5fc8d87076a1db43b08781131210146448d6e88db0d9c26d846d0f3a1e7c3af8783131210146b78bf91913034c5de8ba698fb064c2314c798d5e13a2639c0452465318621d8c2e98071e0c3b14bff809230fa58ecb1d06ce4bec61f4b1d8102149426b84d91aae2fe401e87f717b62eb41ae8dcf1b0e36ec3a98b1d0ebe37744c484871ade11445924b1d8a4a1fdc26b84a5087e0d6c5f58c8f083e2c725edc03d1a1a0ed25ead60106b92f1e1d0944c977300ec3a84b4789b6135c26c8b5f07022d1a5d9c6a927cd12be0218c9e89171aa42744367891602041b384ae8807136c1d9840316831e043b648c58b2e53f23dac6ad0f43180c30f478980be2d023c2d46b0ed11776011810288db136423643678a76142c29083670f0a16b464485dd09ae1e246b98aed09722baa3c4cbf902b637746a684d70e0a1c343af87b5131212c46b7843b086a30fc6e7941f1b7517763c285ad17f214ec64487891ade26243b4870f0bb91e263c285ad17f214ec644803b06ce056c1cf8ba701a6136c20287890dae1b8ca7b96168f0b148426d84030f0e1f3c2b145dd918a34d21b3c53b0a16136c2ee8c89177216b4201877f0f0a1d7c91a87a10f6626241da8c6118ce0d9c5d98b7d07ae31f43c78b6118e610ec5ff8c02976714ec26c839d18f211b42188c032a4631ca5bec4db2c510d9e283801706ce0da41cb8aef15da0fc469745dd8a42141c67785dd00922eca2eecbf90b5a136c26b8bc70bba19d4201877f0f121d7c91a870f13120eccadc8bd517b62df46ba95a507762c1c5848d2f8d6616ca2eec5dd16fa00dc8c58707244a158a5e3cbc7176517761cf8bd50a8a26243af85dc978f09cc13f810901da2f1a677c5210f5e136c67787050e1a1d7c3c38989080a35bc06480d3174e33d6022839f26a133be29087af0a42076c139827f187e359c67a4cb587e6536a3d7c4db0b5a100c3c087870faa1f3c3b544af891602045f987af196a376429d8c831a5e379c2578049187112be3c78db70cba136c26b867519de1c343c387b5080a12bc069843b17420e8c6e44cefa5f209cc9048c38996b14ec6418d2f1bce32d497c827304fe30e46778d678092483a65ac53b190600ec6f3852109b61c14386870928ca1d7c3c5878724da360c20280d31742011433a8de70a42136c26b84d9073e35ac1bc837b09f213ec0068585083a192465a8db69a5f00ec6f384db09b2056c69787050e1a1d7c37080ab1ab2002c5d0837b008a35ac1cf86749a5f00ec93c8d2e8f5f14ec6418bf30076379c29084db09ae13641b183691ace056c6b98dd90cba12cc3d787b70ebe1b8c0558d590152002c5d080c906f64d446b54d7389ae12f42618b069acf2fcc01d8de71ace0f5c6c1946525f209cc0448c389acf379c6ec878f1b6e548c61c4d5d8fa648fa68bc5ad1aa1122e2458d570102136c6a885ad08061e043ea92451a2d34e600c807e97cb48642ed92f88ecf1d9c4c4448b8102142c290848b17ca34e421f87f706b61d4c647878b082d34e628585211bba30cc28787f70efe1e046e2875f0eaa26241ad8d67086e507c6d94c8f8ea61d543af87811312143c6ee8dbb1ade10fc6e784510846311626d84d917d60f641dd8b368a1f136c2874beb89b22c6a5f2c48b0102142c29084db17ca00f43fb8bad06ba1d4c3aa875f246a1e044c483b5080616b46dd8d6f1b0e373c243845108452f960408be509151fde26c843d0fee0d6a5f2c50b0a42136c5fc85ad08061dfc3c0875f0eaa26241ad843d086e2f921dac4db09ae0ed2245c081091631125f2cbe517662f54a0f8bea988b14845d08c451bb210fc3dd87590f662d846f34c458a4200e45d68db70a162da49658c3896d3121c6c187bb0ea648d41d98de689170204285852109aa2da46f38b770a7a010c622843f086e376461c8db72596548c245816f272131161ad87530eb248d43c587b30766105c5b08d831b6e376424384db09ae136457d8b3916a22d541c0847107492d8626b8b60975b10dc5d64bffa83e31e25b4c0c90a42136c5b4962506b92eb61af92a9082f135c26c85b7082d2da601e8bf28f1f135c26c85b7086a2da43c7841696f356c40814b6989ae197421a84ae969f) (ReplayFast.packedGroup 6 0xe3c0c9818b247a21941dd958707f10e3e349921d10a630d442d437b8c7a1a743898607078e147a040c37b01021e841c743cb8d0a1a0caf940818d5e02021c7c0810d5e02043a3837b09d212d426c8b1b01020dec3a384e9096a4a2c935838f030605f426c8ac712fe0c54688937d2ab10e3e040837b0e8e13a425b84b506f313645954367986a2faa040c37b080a02041bc888107960e3c26c845506ce0f2c1bd84d910dd0d9e1e5874706f60d9c26c8357083e0f2c1c784d908a90de61e5838f0e8e0dec1b384d908420de422a835109b2107e5a9841f10e62c0a1bcc37b07960e3c202842101020de43c6486f88c22d4a3c6c4d9075611561c08b5286f3136c26c839f27a635ac6db84170f1a1d841bc86c50a7e4cbc6564421884202041b3837b0e8e0f2c22a838f080a30e4437835109b20124077923310e234941c0838510f200c431e93b890e30124457442181021014210837b080a3722437c3bb246601246308c33090e30bc2188c2688ab0d441e5838f0e8e0dec1b384d90a26145c1c1859f160611541fb43cb89b6101451683cb1742360c5f98de701a600d40854421886236da1e5c4db07962cea0a8c15100610f2e5538a2d09b621c443784d916860e3c3a3837b080a0d9c0408dc9075610c41c483871b6e108420f84870a3e0f2c018804918c230ca553c37b145a0eb41c74a2d81020d9c202837b0e8e28b426d8b3b110322046e44a2d89b601146e48b3b246610ec2188dd9187236dc457c4bd2a450e3e26d8af70e8e0dec1b384d50cee0e3c1ab8aa7083e216c6208b0308b20e3431e851f078e0fec3898a2d032a068405d84a10d3a22bc3568b0d15da35cc67d86b1157e56f4aec87450af21c7c9a44b0398820fdc1fe83c70336581c28f4aa789b22c0a22ac3bb164d0e3e26c838f080a0d9c040845516a50e3e3a3837b08c20e3c349879f8d1a0fc49fb8462871f1d1c3cf819b0e260f2408d837b08c20e3c1a9840506ce02046db8455082e1e443ac8aa7080a02046a8885b0a620d7c0198030954f0eec1b5479f86f6263a230c46108be066c34983fc8e8f1d1c3cf837b09ae13645af860308be2d1c583474786f6135c26c8aa716261d1c5b14b25ab96180ca384b138c060dec3cf84630316572a19dd37d06752a9e1bd879f0d5213a491e84c103162a9c4c7c60308c51e7e1bd84d709b21e7c589898f16c61aa42748ad989822c924c7c37b0f3e2c4c3a3c6af0deb49ac26c84d715b24a2c4c7831516de1bd43a38d1096df135c26c818302fa55645a84b1386f61e7c589926b09b6135c0c1817d16de0e0422c8acf16ee2d2cae586af27e206dc27482cf130a129418a95fc96ef135c26d8b1306f61e7c5b783810d5213a458ac4c116292dbeae5818b00f12da626d84d716292cde35793e6963b0104a914b1386f62c4c26b84d90f422c02589c6af0f3d220621e8d5090bf1a1430f479f89ae28523cec3bd0a3d0dee26b84d90f3e0dec58e8b5e88ab36dc21b8b1286f70dec20280811a1a11543ce8b6f07ee0fe4346819509451e76686837b11020fdc1bd8d0d110234941ab879f06ce217c25d879d083e2194620488188aa2cdc2028081073a0e846a88ba10a6210fc5b48dd88f3b13643ce8d2490bf11546868b370f3e0dec202808109b211d45b385db0bb229fc42f839d1aa22ffc21f8dd890bf165c1fd950725fe090222acd0d0f3e0dec1b384d908aa2e9c1ab8d2f10be2d9c4408c8e90bf34341bd879f08aa2e9c697835706ce2ddc69284bb10be216c6474b778f3e2e9c59b840506ce020426c8451164e12ec5bb4d2f89b21c4c1fb819508a22d9c67d8b26974f34341bd879f08aa126c58784bb15d91e7625d8b2688ab1e7c23c837b1a5e0d9c3cf8d0d0f3a0d4c22a885b174d11561bd8d0d1a5e1e7422a8353193e2cdc3cf836702fa1a34a78885b12f22a8c62085d304865082697c36706f61e7c686835708f2114420f83f710b63102692c3f707f21a349d5449b8936127434693b29a1b136c3cf84d9168611d457b4cefa8ca4be264fc15726692cde1b3837b0f3e2cdc57e84db09ae2cec4398b5510ea0e045d39399191f107c6204b378f3e13645a9479f89b61364239879f191e2cdc61a8b1a991f11dc20283670102323c2738b76991f1abc27784770f3e12d42398c8989b22ba23cfc4730f3d2ffe202808107422dbc6a88b6917412e9e1fb871308a20e340ca863d09451e769cc83f68c7b18f4320851e86f72ffc2398ba706f610140408dd90f3a354421f8b1e8f3b10145d383670f39311629984350cc20a1cac14bff974e13645938ba717d611dc1bd840506ce2ddc0404ba789b2136c5d383bb17fe2d0c23b8af297ff2e9c1dd837b080a0d9c040847308ea136c5bb8b3a975b02ec1fe4ba786f61e7c20283670102135c23a847316aa2dde6ec843f1627354461c87f78092487a3cfc4d709b22c4a1bdc4d709b21e7c1bd87f716272d7c23b8b008fef136c26c84b507762d0a1bdc7f701020d9c2028b13090e2dbc26d84d91ad636dc5bb83a31aa214c421b8bad082e00041bd4b7796de1e741d4437b99360dea5b7c39d07422e846a88db7007214c45d64b138f3e2a9e26b84d916491fde3cf84d709b2217c3fb8b2490bf136459347f7891a121c3fb879f094a0d9c04084e5096e12e41aa84db09aa1364589885f1636)) (q (ReplayFast.packedGroup 6 0x38668a80e304e6038462d8a2f065a0cc40728cbd28ce34fc6aa8bd10ace14bc97c948f00764c6438686490cbe1b846ad80ab1832056c187829b052a254c33b8d0081cb0cb407282ed19be04546ad88b71831045607080e505da337c38a8c5b00760cbc196943f1a92038c13985330ea216dc38587df0e6e30641468d01022a30f416c411581c2316c07282ed19be1c54197832d287e352401d875101c609cc517870b0fbe1c1491685b70a660d3ca4781c3187a04543de81e7040d0456198832b04022672072c0e3022a337c072828d18310396197832d022a337ca1f8d49069e038462d87150076523c0718273145e070c5b983211a02074c382870d0e1648b4370873f04060824110821f0ad6093c0f282af055a1b1c07280df04e2171c6ad831902be061c3e283370cae0c6a18cc31f01460c6432b81b1249d093e196832f1371045608a80e118b6093c01d8bd0849f038c13980e118b6353c92c411581c609cc0708c5b145e1c143928115066a340208ac2ab022a001412743358e0a0cd4392922d01c609cc95582091762003c14d867b04a90cd62b48d5481c7038c0708c5b28ee038c517832f282a340415589a281c70cb419794bf19bd038637a8cdf0e9e2dcc517832d06420cbc195878d1a020aac5e882190f0234546aa8cbd151209d4a158335066e088410f87190e52093c12880e301c216f42dd924e8f1b31c460c474f8e9e1bd466f87818432525468a474f865a0cc44cd47478a5e1ae4adb46f597c63062368c32d065e0a34134467b8b72356a33bc2ab19bd094e7db8fbc801b151c155855f0f8e483439281ed001a094a311d365285d181e32f86c88b830a5c311459b838a023c35b450f8096577a26ac0211a71126e0048bee89274e8c3dd43f59eb610dc7a843798a52306c9aa94b686cf37fc7fa418389524eb20bec0b126dd05563d38798825f5224097408181020de41b384db09b211dc2398af281030de493583670102175433d84db09ae060c0be867702aa2b3c249849b16962ce426a84c307ea261226ac36716d1126e1bc836709b6135c58a449398f20de20aac37902aa1aa425b84e882ab19dc0be818309b619ec040836706f2572c93585d50d5e13a425a815515862c641fa8b1082ab0de40db836709b625f20a8c15502a10de61b384db14090d9e249836709aa0f2c1bc8aed09260d9c26a83cb06f2126c3408081276a33dc33586b115fa2c3c1bc849306ce13541e5897909260d9c26a83cb06f202042ea867b030605f433b95bd268113561bc849b06ce1a0404085d50cf6060c0be867709b213549da8cf70cd626445b38b530d620fd456d44d589b20de4593449b86ce1abc1b3849b0d0a020426b86172bea2c1a24dc4d709b21abc5af449386ce185c04043798d5e0d9e1bc8367141511861728b8686cf0d9c239923d03160634987837909ae2bec61a8ae688ab0e04230436786f2135c26c8b5106f20d9a21cc5c30b8a32da1bdc157193e109c1bd43f182ae0dee32282fe867b20043a7833c86f30de41bd84d914250de61bd84d709b20fc423b926b09d24a2c1bc86f515b22d8a1bcc37b186a12dc1bc837b010219ec0c1817d0cee13644bf85d526820c5c18a830f10a229344278a9b0be217aca8b8c41042657e436843f186f60fc461a8c8887eb0c549a043f186f6135c26c8b0086f70dec0c6819b07e20fd426b8b07083f180c23a921c880b0e9463983aa87e30dec0c683f107eb11cc91e43f187e20dec1fa86030342066c26a869d080a0e04576440588ce124c1fb43f587e20eec1fb838d07020d4c1bd819519f6068426a80812bfe066c33d818302fa19dc30186d10d3a190420f83f508c612241ec43f5870230d41dd85d508a2126c25e845487e30dec0cd81950102175433d818302fa19dc349868d0b3e166c1fa846508ce0d5c2e2847508e62bb442d8cf719f6147c4bc8b0f0be24d0418b8a6086f70dec23a8439080a0fc4287871287e31014346837b0872170422883f1193e126ca7883530102175433d818302fa19dc30384bb08ab2c3c4bc84551545181e432960f09a517061fc850f87762bb222ac4ad061e4ebcaac443988e60dea210c53706d5107e29b921f003a147a202cb4d06f5100e2cf838d07f90e3e0b6810286f7020426b837b08061a4c1c785c508c2118c1c0818b247a2c1a1c7c693279a166c04092b307020fc41c78537243e0074ada438f8b2e020426b841f188214e41c784211a2e2c22201c37b0102135c26a871307fa10141c0838d08060e3c2d98b0709ae2c242d68c3925962c9220fc4d710b1100e1aa8537243e0dac00e879c871f355c6e7842f187e4b2c6dd437b871e1c4c1fe83bb0702100c1bd4405abfe171420f437b87fa0e341c08713078e0eec1aa808109aa1014429851f06f6107e2e0819d08c510161aa85c5090e147c27488648807020429b85b3080610146a885ad161a13a42438b24880b020429b840316fa2bb42d684e91b92121c2178db68807355c6e7842f087236ec2438ddc871f0204202838f0a6e100c1dd848707e213a41d28aec871f020420285c50d264f342cd859f071e147a201c0810a6e14e420f84211a8235442d68402884310841d98d8318ce16b4b014421a46a1d4c3b687810a1e339c641441f810214dc2908d871aae2f6c5fc44058d261e7c230438f8d1a) (ReplayFast.packedGroup 6 0x483c7c54347903e0c5c185831110da21343c68822804f20bc017801f06aa0d1c01381071f410d1e017801f06ae041c7d8402789ea20bc28d802f0a1a007c01383471082131c42185f5020e2fa21a3c1c10a3600bc1a3835106a60d541ab8281050e1ff45f78f8b193a3d9c7cc853519ce09bc13687530eb6327c07b82b90ebe218c4308f31081e152caa883b10e011ff628d802f0a1a007c26385f5020e3efa013c35106aa2da4013847d07b6218a013cbf3004e0d4400f91a119ce1d7438794d504f643bc7dd87fd27ea4b22417c82f04e6518427ac35320260d5480d901f07ce20bc5ea80c91d0e00f404880a70db21b8c91a875d09ea0eda5ead2c917e520be5f992c906a20d548c78353230e2f544178bf987ce464a400c257058e0b14345880097e7558c4154bef805e007c0834beb86a20d541ab918f086e47125f4c35106ae4b947df4be38d1619ba5bec4bb16f92f561a983552a0d201623488048ea311e4a7784668e071d443814bd1858207ea5d8c18910cd2e9e23b8c28974306d41a24b9185ce4a4a5bec35506ae54225bbc60327992dce2ed934096df11dc51d4b69829a4eea5b3c25702292d8e2e684228f6b11d43da424d862a09324b1c24d12c650ca5afd131204e0a048b74b5396a60a1c3814b539e4a09f47874b518be218925a6c1532a6d2d2e25d83d496871a9423c862693770b5c16989ba967714d49fd4b39870e183ca674b2b8b8a17d258cc2c324b92c563028ab58d4a189a4ccc487099925b62f8853c840f0fec103496192da26644b08315156926661838998962725f407c9242961f12ec0824b098eae49b42c1411b8236263a583c5c508512c0e34986850c4d2c06ac8902f2016148c8044af78bd217b428f46c78d621b1a579cf791ee210f47c04ad99f2610ec7c642d985b23bec21b8f04959f14e414e85f4958f48942ad4abf81360f72553c5510c060e6a551c39b0a220f5254dd5b30b052a2630282cc899f4ccc2674a61807a290e2938547293528ee35484c109d128b67fe9179053a3de2511c2ed299608224d1c75b06b513d627a835c933b513c03f45978b2e546a4cdc6a50cde1a2c5da49858cea53ec1b5497f8d5e11cc9f3400d8b7209e4006497d8c1e4c224bcd48719b925be243955292af084c3218302927f01541a7875f0d6e104ca124207840e4ba2457c5c9085121e629b85f490df1714424c48708511d4613f82871e8d1c0e7c0827b1eb50fb605981ab0646136cab6952d0e9a52e43a587e30e9a1dec37386a3036216bc2c680b30a460fb406a8567013e161490b96188b83142428c85f489db0b549ba41e99a5207a4616424d927e258c4b7895683d317040f480e1049a4a6463b424d865a170419793c119d607a40708049049a14dc2768dc306e637345f48d7d0a5e00ec43744ed865a170419793c119d609ec344818f094a13b43818a850cc63732381c6910d1219c2126cdd30a660cb42e0832f278233ac2dc827b0d221a241988dcd0cde2fa432f8a4300761d4444088491476288c12687050e1e1c0c66445c184e6170467594411b6221e46e18d29185a2f8c14a8c771ba6311429994630fe121e66948be91b9a21e46e985c119d609cc0f480e10cbe14ac616804917c651f463b850b06e655ec6be48798b8233ac13981e901c20cb419785370b8e51745f4827118ee006c1b98dcd10f235f22e0c6890d2e22bc63b8c2d053a1702457cb91115e00ec5f448af86620cb4a338d7d1b9a159c69482730a5e4964384926d115e4a146e948af8a5e2fa44378c2c90f308846ca41e983d23732439c43f1a9507a619681e91ba621cc67588b7185921ce4398cc917d221e463b8d29110350ac13d922d0e0a4be243cc1e91ba649cc616487390e600f45f448739a520cc419694671afa07a46e9852d185a2fa4437821918ed21be048856704f64be498c87050e1a48d437083b9015611ec18794191ada36c20f4cbe903d210dc6d88d290cbe5104675852d10de35f4a348cc9299221c690a942a90df34a401e88658cbe159c40441e98a5a0d24196833103d23324a338d7d0ace2fa467887530eba30b43878a2f0386219463b8be319d616e43de85471b8d2196196832f25f209cc13f886483d321bc0f48db090df2fa4a208ceb24a60bb469441e990de31dc4388ceb0b72039c0f48cf117d107a62b4852d069228bc0e18753245a1ef45f4808f19aa07a401e86b690e32f8c616486f865a0cbca29827304fe30b4432d3c119d5216e3a6877b08021634059933d07bd2166270935c90a7172c1384851845a342231fd3cb05fe18fc2fa484f864e044437e480183260bfa0b3c6a1027e12ac0b347a1860e4c3409e93ce8f3f11dc935479d8c7e50423ccc46924d51e3631d928e8f03141c28985f48e9f1ac45c344618d621182394c0c50b92372a128c5b905da094237ac5ef0c491b1e172867b8c0a189a110c52f044119deaa980f68b7b0e8c9c745bb835e4e322b5c0e72c390dde29481d486df31a45db4337a4fa069219ac1cd0392086a190c52d0a4e14c48f64319807a4a22051c03d06ee028a16cc42f087a3c02157c03b24b2509c05142ad86ee02a2127c5ad007a2f542044221807633ba10fc1cd2bb9081e921886a840706dcae541e5997e36b482f415f865e046492881158c0a0b22072c14902e1038e025853b06dd))) (q (q (ReplayFast.packedGroup 6 0x305c628c285050234ea60bcb83182b32441418c5897070b3c8fd8b8318a209d462c4c05980a30541408c169937111c6b38c9b281d35a646d82d713a90406020810096fb0bb45be442b88560f526b3c4470d891da65ba87689ac700ec9d84b6981a6124a282c53304fe561226fcb6912f506460c884a52a611376b088cdc8323064426e85052a7d137626e84df10c2358c25389969ac7137c26e8861132514160c884dd1316137426f8504879f06bc1e74191894a06440cc81729abb2ccc59684ab13011ca62d184e306621ca26adc4b726052da6a90896490870b845b494d305921a044214d57a9f23c8a6aac5f10bd600b26a8cdad197d35260768295020d35162dc852b0cbe15a42f287e7245a1c94511481f903e50926a0d35718350f3e08983ce85df04fc1774d3f9f7647bc7c64d29895634a269cc4c107bd1ad635a93129943019c6504d3582ae19149f9842705fd030e06180308be7084c2f9802c9a5f171492492ba9a5304fc9488dd11bb5349620088a49a4308e4a334d178c7219ba68ac6930d0a1882686c28103a9341e16b846b02264a7c19c456180925032279c56309e6158263fc54d2bcd11369068c7f0d6e0874a66415582aa113200fc01f2b852bde00f8af68c7b007c31e4151803e0542072c01f01c9052600f81489a03007cae84cfb803e57c267bc01f2bf133be00f933699d7007cb074c41803e3102659c01f1965332e00f8cca99cf007c9f74ce5803e4f8a2cec01f0b39337e00f939295bb007c56e4cc9803e4a0a661c01f227932f600f92048a3f007c9034031803e00c2016c01f0a3d0076016801d020d32b635385b2985f4cfc2ac4133835e04ca5d8cc2f07b90d560cb83549513073c0e58a8890171a845d8451b8a5a146a16cc04105b100be199802e84a309f4128451d8a3a202a5b3c2e316cd21ce2988872964b11cc5924c218bfe57b2368c0ed0da102060408c20991f02046a24b9981022e62644c0811b3d320e0408d9898ef02046834c6f810231ba5efc08117bd31ce0408da498d302046bb4c6781023642630c0811b55316e0408d62988b02046cb40bd803e087410f80bc8c670c3c3194c3f89564dda61ec1a72ab130e60e28d68901718244054147828e5502619c1ab279130be1f184bd07a930b6338868d0b65309e354934c984b020466142f181023392177c4ab27890806177820105e130662bd87bc97ff02046904bf9829a12f49fa4bf397d60f425f7d29b245a35725eac03d285d2df62df922b1ad920e60da9372856322f48a9420184020ac2416c2e3039e072c013421f843e20e2410c0b32601087e4108237043d209e64b83dc8a2f06c4ab6421f8d5e2084416882717aa11dc5be851d005a009428b84e9247a0eac25a818b031a0e6c214821f0d26118a5f5c4b507a92fa635784ee97ab009400e807e97630c24aec4b7d818a168c10f415582aa1fe25bbc1cf039a38525b5c5fd0c4a18141744b698d161a0c5d882fe9347007c35692e69307184430b869c92c7151c294855e90bf1a4c42f487b8c02155a402d2e5100a3efa43ac313130521b632f88638ad200e44044861895212b45b548578946127431c84d290ab220c19c483d8d4654aa415d32302e1007e00f882a86a3119c23c401f86a2007c23b883c8ddf06bc3778c5c909b3fa47f583e71fd9212e7b588478b5a3db22fec6ad0c3d11362fe844c83731ac40dc8866908b1a94ab348438316219a39ac7350e0d2106191813f29a120fe0d992ae905f1814165412f89ae04ba411c1af2ad9207676e881d1ddd1136206844c903f48bca5b481d886e3be2409cf0d1e6a09fc7a24811861e4b7a393c14125211c062168f8882cf0c540b346658b7e1c9a1d3c1ff04350d4633283a70cca0d44408846b10a90d4623483508ccb11a45bb887b08d2215c1a8d44f06a10e9e43a846b10250d4ea2c95d886a30d441a992c9074d14360d584f5827e059220ec62f0d4219921abc73b1a4d0d560cc869c85b30a6c08342c78a6216e42b5872b0fe23092013c605058d007e1ab83510e0246741aa918f004e143400f81e104e60b64149914f21aa16fc3938219213d0b661a88701234a1c041a88355231e0d4c8c382d92346107427a8bf924311c061aa870122c20d543808027103a47249398fa0903b1c0416c803d17d614c41af85310e022fac1ab8355238a16dc013850d0eb21f7c7d09275223e0a0c2f147fd9ece0a4485f472781ce0bb412a872725351c06380852d0a4e47a2380c2d917e6024401e835d0eba1b8c05380c92591146e1f38d6124aa539227ad1a30cbe453a20ec5310a56468a207c14b05f50b6601382d924e639da16cc3511dbe3c14298835705b2009c286801f03c23bec20782730bc6268c3f7440f8b6e16fc78282931d5d0ec626c84d708390d1e0e0803b01224d2a129c1c10a5e159c9f29258849b0a1c7df402f849a258a013c82f004e00bc00f81071ef1009e27a882f004e0d1c129827b0762339c3ab926d081e0a1c28d802f0a1a007c08485f51f7d103e017801f06aa19240848fa11a863ef2129c02f06a2007c1ab8841081e2df44238843021254cc129852f16ee4964422870d081a1d6c673919c881f20741aa835710960c3c18a883f1046327c1edd26b09990d1e417834707b621021a3c027068e0f6e1a8835507b50ec61a8801f21aa) (ReplayFast.packedGroup 6 0x3e64475495fa4164c3a4a6c95f129a29441858a9c929b25341888a4092bf25ac4a6895e93a7557c18a830713a54c6649b95c912492b2612e82fa930324544c08ac8a61f28744738a0b13c21e5c4994981966626043cb8b1ea61b32747bc530996b62ab41848ad29a2f19cc68b84ca954b26cc50e83171265099e109826705fd137e26f8315060e2a92980c097042d4bbe4a18a45062a298a017c02f2abd4bae28f845100d522be07988ae90b3216434e52e98cbe398a973cdad075130b631c869c8d4f1a9c61652e581fa03fc01852e180ba21ea96fc2f717c14b260d980dca57f4c8c9fa52adaaca20ba955ce1f28c23922156c03d055930ce1978c32a553023c24d4fb78b2616547db4da58326369419b82a4a53f00ec2704b7980822de2947c5930b2a355468a528383c607dc5d1ca2f1745094e1a68252a4fb16cc9138ca89aa335444be4d07835e341a93cc5251b8949c612f826305d149760dd80dca4a70cd40b9817500820522928c193013a32f2920c149066d48de2138804a4570bdc07a82709b2b0c040a78d9505f948a6322939aa43b31fc58f5217865e32f401881a501ea0b3290aceaf03492a4e15292f104e1240690a8901238a2a4a90ac1110265482e47389e105aa2712903c133122d481644781029b972eec6e54b2d965a2c7c2548980a3fb149ca4c51c9808a1e227b3c60b1ecd47160898132a34b13341f151a3865a069257bc33515ee19ba1cbc0091f660e5a807c6890d3616ca7e8c6832a191aee80a8fd1201e148c0e18547069a1aea8cec03f1485463e31094090c4d462e1ea848f07c5461e04c815107a945e629a8da6980719341f38c02a29f12442664b41866a00c2203c3e729ca2d04203513d812e00c2895c2f51be543be5ee85cb0549435678682c8a17f0f8c25a953a88b3116434e509f939e18c450e50318a6214d4ab0903083fb4bac310860503f936d63228db4a05f0f741f183c10999402e28c85110746337a181c14f034a03c41814eaf80423aba804c5c925693f161df871298b31ac462c4fbf80ca07d27decf0d0d393ee61718d550c413ece7d983a89f6f217c5818d5505d1133e26780309f670eb423a951a908b181417188449f431a945eb4f9985aa271a7c4cba303f5216642c860b00593d9e1c385569ea32bdc68a4f31890e54ea787c0f3256939d67378e7d086e39d24ccc4d313320f72786c60d0c1200b2782c5730d393bee0ab81a49dbf184c30c869c9d5f00a40914e7784fe3aaa6ffc5cb23f937ce30a861d0d3937be19a8cc31ba537b60948f789bcf47bc7bc400180020dfa6f0ccf70c410036292800c9bbb374c34588449bb318ec6e94dd58c0a18825e8c55317a1374e2f78dcf8d4a19ba6e6c68b0d021882601cc03080d372e09181a49b93151c8274dc78a8a5272133c2670059371602985472961370e29383e724520d726dfc0ed00612cae29b8b2a9b7736ec74585231d1136ee294852f1e0d36de956946e9b6718f46c54db182a2127a6d5c5d30b393696078812283a751540e94da18cc619848f14d9fa8ca56da6ccd4271b311b7e39f86de82d700ec0b58d99807653d20b4c56702d1166ea37859b0db1365e179821a9b2b172c1364d918382070c0e28fd3043240da24cc4991b1715cc1ea4497892e0d526c3c6630b05360e83490510cc6419a6bed12b21f2198c8974d77a04a40843318ffa9aeb18f42504d738c7205626b7c0910935042e1f3810a9ad705441e1809c9a83054c69dc14f0061344e91284f299ff339c06e47038e063c4a041cbad0105210e12b884299bf4b441ee4cd9817a08ca032c06500c206925b4c03916d13326292920a994300a40834c9180822f4a63fcc7f19223ee421f8f88992310cc21a8f9298ff3ecc7e24c63812e069262cc60525dd31560da92f0846308c45714c518c0611d43134c338c1e04846dc8b130062339c0a981a4982f14bc0ea40098012328260ac009272130160048c7e930700244c14c018012506a457c009115d2c660048b18866f002419b4bfb80124e22429c00910a52fb6004938a82bf00240af4be7801255ca5f0c00918c5172600485c897bb0024aff4bd7801258325e9c0092481172e00485ca979f00249ec40f3801203ca5e1c00919bd2eee00492709747002495f4b4580123322447c009246d1a76004869c834b00240d2433b83560c1c19d92e08d1f06ac18895fb1865106e473959b14150e5e0048ca1072d06460078005014d00260048190833313e41db419183220664447841b178656345dd46878b5a498a0c8c68703225492343cbd32a9e1a3a270d4391745126e97c803b287106465e981910936547c34794092a8a011429b8373111e1a1c00484e089c719341f38def0ec5138627084e317da2fec5ee8be117ce2d145eb4bc98e0e2e0e91294aa96ff16fc12a487f844e086a434c0371931067e2db850083330664628819f0d1e21fc00482d901da2f2234ad22512c51a3e5bf8c17111e2f0c20cc5291a81067e0cf80091801067e5e7841b050e30520cccb830332344c67f8287083631520cccb8318a233640cf86950832078c16591fb180a2e0c6288cd90b8e09cc34a819f0832078c165826b0d1e06644344c51979e09ec60bc41b182b00245dd4bcf80122f3a5c1c41b170630546288b8388320b3c60282cf0d2a067c0f182cb1706)) (q (ReplayFast.packedGroup 6 0x165c6aa92431aa23cc4121849d13560a24396872f0e3e1d2442a8a27016a2b0a24ec875148e251418a8a6e88b705141d0805f01b2036c03e845b05d21274090924315120694079815127ed127602f814501b2036c24e82d980fa039444782d8893b08dc24e44cb963e2cb469f449d9b5a116c06c80db19220ba4a27807d028a0e848e4805f066a086c90b913d0052026c04b83dd0996525c24e8b2d14d62c4458f8de723de3272265c4cb292e215a22dc145066a116c1c38d55278a086a22dc07d028a0a6c02f80db01ca0a3c2f585ef239225b413980d907423c3c11b8335289e086c9e2802d070614549d683dd163e2c9cae38857205105161d0950f0d02116c174860516a609044cc955d028a0484921880f0e760b320a2c3a12a1e2d4c12086811332557402f92d910be116c1748fa10c0a4f040a2873b8f06086a0a2c24124360e848e49383059a09bc91b8513249a08cc0ff8175117e051425e8b1e828b2d6c5698b55155a4c24405873b028926661d0845b27822d4c0df805f2a1e090496c921b09aa217c34082e91f42472429e821b044e08a4107820b1672266415d826f246e0694289815907364c5458f49998e060e848e48a6b07c626644028a78a343041c0724b53846e36b406d845b05d20e8402f807d01b24f048e483350436485c89e802901360f745a9870314d52d4e03e810688b7017c171845b25b20e84a87805f00fe00cc120921b04e6472410d82a5041650fc13888050b6a2d4ca3093b11f252d4e78a92471e49116e06d80d923920e84340944f00fa0b8c29e805f066a086c5668031042a026c04b8cf707ba372c0d2838708b600b42e9828d100a2c7a566c88f01e20a92381cb530e0521d643a8acd062e259a43ac31110e910bead6842e964f2c9c2358914885f569c7b8842f1eed2c869ef8b549623106c8d048b1a18a15ac8a6482190422c4445884011641522673781611f192a8e1e183bb1545521e2d1951aa27b0aec078913d034951f693e83dca8ef0e0c1de802ca707064c9c154719a42086aa35c5ad1805518e0a884a2a42f181490b54598c2a485c1745455a88603c41515453a78a085a333c605059a0b8c3339306a8a31a5c344861ea89b17c42024207840e36b2a24c26f0fca2f82a20c569250950ce5e8932f2b464a5434e533f806203c6078933e88a7116c22983a4a2a345548ab865d22a1509e31e869ca843142410b541b8d2e1a2431354138d5e19ea5acc6050c3d235646a82d111b1246e48d8b58a82307c443d540f8a5253b21e6c56f0799333e66785191091125e24b88aea34703d407891a304d520864588b21158a2c443518820a7f720bc13653f98d4a1882782c4b52a2930b699785070a262e8c33485f48d571aac616456f8ade3c129fbcb07131d4fce6c58ca917ad4fc61eb9210a7df31045d645738ade15cc6f94487890e10926dbc5691b6d2a8e1d28aa329161234602412f822604ba4fac9f513fa100444f52f183664bc29f2c27d050e3f829f1caff15722be452d890b062647127c4c05d2b823e22917c6690d013e265eb8f8892c748bc4b15029965a40a29ecc335168930ce61981cf12f929fe2358a7ea79f0fe41fb93d3031a066ca9a53cd8c76085a9e4cd8d05d14f162ba85711dbd4f0695b86af0c4a1a049ddcbd705d14a2e963928b23ee4fa29dac03f27693ef61fe8586899f0cbc7de44a182a2128404e84ce897f12fc0ba4f999f322792179c2f3292209c29c5c20f27154ee63028ce4a76f1444284851919bd2d9633181612bdd246e48d846b16c94ebe59b93ae9ccb00f473253b5807639ba598d5990aae37ba58bd5990aae2d12459c8b3162e100459849618b5a2582060c0c11ba536ce6f9887b175a36ca340c68b0d02187a9d6d3ad28cd4586a8083f128cd3b4e8bb915b1da6101c8b053b38d261a342e98c40a75f26641f153ad87e254ea798c3dd1e620f8a9d5cbeb07c54e8e18489ce91af235c18488ea82f314a40bc52e1866a01fc970802c95b32b64a3096051e4903e60e680f9287e0844018498d92ba26341848968a737063c0b85029a3425184814539994363494502539398820ff29c8c68b0d1a155a5cec03d17394e3612b90d48c67069c2568632a71707c401652c5aaa6354290dc01b25891ee63dc921b28914e261439460a707062c0b846878a461a1a6a2c27d1a8921060d5884081cb0cd40725377816e0372449c03d11252fce2bb8bf28823011c2084c3b8b8e30ea6adc6a91ab548ae2e7922aa6eb121c1eb850907a600a428584289747078c5d153738aa61a729a0c4d9276d0d4e0d48352825f069c09743ed88020fb25b9c1a72681124e01c8492868f0d341a3484189ae210249fc31716e518fe0a5863e8a07140c49f40fb829e03ea58cc32f16312ce659c8cbe855b149c1564db9869a567a307c60f1b714d1e187934699970cd46654ce59b8233927b7c2871edd099e0a78266a6df266426985d3205e00b256ccad91f152fae5f583dc97e7026c5f9518ba3160f729aecd8d242d4d5e4f0934d93660b5c473534b8592370465e50d5a1aa072c1624d699ad226a22e8c5d12492203a677cdc119dd4d2610a802c84cf0cd41338300a67f03d40d2533d8a3e22bc23349c19382238299bd4f526ca49da99ac33519cd4cce49389f3062a275298cc6ad0c41274e4e993189f33) (q (ReplayFast.packedGroup 6 0x5349818ae3267a11e205ac097016a18741718087046e036cad88d9b05f2187404b8351010e4c0c4fd4351812e021c11b80db01b256c46cd84d309a211cc6e5849102ae56bc6f942f9a5e256bc1a840b58c3a0b8c04b808701b60364ad880b500be472466083dd07c656946f9848d06a2133423983991b964a5417c821a86a343bc54940b58c2a025c043823701b6036411f95b11b3656a405a804506e200c428385090a16016c5dd83510b4a22fc6f98b79093205b41ef435187f20eec1eb84292a2a0d4245fc2e30b4a37cc91582a4816b185430e8097010e08dc171940501b60364ad88d9b2b5225b41ee83e30ae636cc05a93eb02da2f0a05ac68d010e0f8c1ee896d01b60364ad88d9b2b5222fc1dd8c41016a11cc9f68dcb090e05646cb85d2816b11e426680b5054922fe1f18d9b17d627ba3c3c61d25be37ca39dca9d061a2b822e8d4f318fe2b9a24bd3ff2bae298a233ca5f14c6291452e894308131034694424d8c0a048407b81a50ba2125cad182cc816b35e49788193287e119a04bc24d012e02d411f83350c36184c30c83a5008a14dc03f85b313463edc2e38d8c85b342fc1ee42afa2ee1cec8ba424d849a01f403d80db01b2025c05a944f0c36184c45f821b039a4f1416c840905d2324428a913d055e069465e809b0422106c0648fa7129a244a204c1cd0c360e9429b944f01b20324139829b0bde17ac147944d1aaa4e4c9d683df0a7e13341f884092a5e3dd2204d52f1efe264429185ad0ab21f3c3c384089323458c76b8d6f2001244e76991770b5a45d245fc23704991cee2d69166849b025c05a824d04811cb65558acb06122cd2126c61b0c260e94022853700fe09342f585c72791093603f805d243602f419a859d1dbe08cc2ba92e0812f02d404b873b05d2145412686ad16d60e8c6c988be8c0f31fc3968606917f0cd42d9932d2436135456e821b15c6098c65983f10849093639d824d08ee4f02410c3dd1041093645f80b5012e09049e9873b05d2145442e841b1e3a4e6412689b2917f1cec04b83a30c3a02d412093d305d2135445f83d127e6086c1f1822b091a2f5a45fc73b012e21741d1861d2436090410d83dd041608ac4d58be10e050936126916690ab486c42a473b8e76025c26a8335016a11d43019503275201e4022845290eb2abc4c6485795520c24599480f9e363c52405c4e5284e134239dc09724360b8ca5a873b08ee543c12084772b9606340c486af24364adc34093c710a64a2c152473b8e7627ea1e8c3d10a1215cc202473b812e486c05a873b08ee080c963880b054a0b8c407480b90160e92407c4772b9606243578241256e1a049e388528e77025c90d880f01821cecae740c185c60302407c097016a203c146885710ea01141d1807f10be017402c83fd2a1e09040ba823304164e644e9841b22cd21d6407828d10ae109c63f8a0a90af203c1468097016a215c1d183d71016217c1fb939908363e9a42bc80f051a09cc04b80b510ae0e9430e84d5066a08e42d9853d0b26268c938936290af0e9426a824127a6215c10d8bb10a7a402a42bc4cd197654bc78994611ee1215602283a300fe02f442f805d0465203e407885510160f8a42ac2a5101e09cc42a83a307c5215604b80b504824f4c96c805925b60cd442a836310be08cc43d820f005a16d442b841b2732459a42bd2db0836215c43a8663117e244c80f8ef120ca00ecac449138b5a2db245fd3d520563c0c8f5943d25f121d69cc91d290af4e648ea4855816a0e92407c0970e75202e1d1950e8e770a9496386bb808205bc0b68c148c0f2c6c48991c51589125607984951b95145623a8cbe825f0ca40974119932211ac46840f988ea01e204bc09705d201f419a80db01b201ec10d8605227a0abc0d28119234203e2157c193059a089c28a932e81f301ec10d80d901b601f419a809705d244f4648944f0e0626ca04bc237016a01ec06d80d9043601f419a8acd0062025c0d282e31b4a11d4a818445289e03e4665809b011609cc11f80c9280a27ec0ad8ca50b6a181c1578ffb1d9e126c8b642af8d760abc24d8ed71d9a3a3ca358eca8c0f1cec6c8880b055e14bc24d8eeb1dea3be41a6856719c2181a405cfd32046409c8089019204a151c291865f2a8d1cee35d81c1055e14bc24d873b1d2a3b9c7848eed0696152c32f95428e7716b450d42af855e3ba474b8f0712c61b12157c03b055e138429991ec8d77202c35d8fd51d121cec80a46bb8b5a148c35d85450ab21f1c3e787cb0ebe1b8493686c5015234f4748480ba02e3f5c745873ba74e1b1207cc0db01b2086c03e807b016a0cd45668031012e06941718da508ea540c07c958088b70f8c6b584cc885f50445a241458b5a246a05ac14508b60e8405a820300be13548e4842f0702086c9e28bb113f51cb65628b230626299a217c2030c3210bc120821b290e083c1058edf17ba1cb2217c5970b6502d602f845b2436051430c86130742472405a842f05d2086c113820f041608aca9c8edf17ba25f4166818b2b961cb64fd83e30e5a48bc323442f80be47241d0814508b64b6405a921b066a1864167806d04e625b42f785eb1346167476f821b041e082c323802d070e0e0ca4b872d085e2082396c3dd15460f8a05ac3350c321754167824104364a5c2d9922703fe4f146028af71f6e) (ReplayFast.packedGroup 6 0xa5c072868109c20bf40808151034a04cc25084d3093e114c24a413380660ba414b80b501b2036c0468c0d00f60724021828b09c2086434082fd020205440d295cb1ad6147c20d819c82030394ae58101163e54bc5794101ab96469204ccb1f17ce2012046c0330ee6185430e80330efe11a405a823701b6036410c8c0d00860724167806d011a0ba412694d70132366cad884eb197a4d745dd86670f0e545c5e7951327c656c4080813301823e042ed89111582341c58240c181822b0418b8964826701b417c409980660234983850b016a08dca6b80d901b60ba430e877f049a11a4606804303920b3c036807b289e51647878029020e039404c8d172b8e181a098c029008607249288b4d0ccd02660198043016a036c03d808d01b2072411b94d728b200a408380e5260e142c174861d0efe0934787944f08d20864167806d08b60f746b595131f42026431d81a5021a2534098920715a504c611f82cf00da3dd409881331efa3ddc7bf85ad15a904ce09988d10d1e2462098c2cf026102361e889e7016a036c01983d109d62eecad88d9b046e0b8ca0286150efe077c59882970516187410c81c907ba0f8c6d9848f0d1a0bf40ac93ed084a02347ba4425847e2c340468f7d0b5a3dfa1e8c033016a08dc17194050c2a1dfc0ef8b31052e11a403d944f033b00cc02180db01ca0b3c98740b58066021c10c8c0d016a0e8c42a950f048102d6019804300fe017c05a83a5010d02d6019804300fe016402d805f259e486c04384d504323034036861d0c2a11d423b80b505d24c1c08386671b1a1424a8b8427033a0f4c1fc83d1252e4b54264921c87a308641678241104208cc63f9513099106761ee947d07aa4f4c12040b5810e11dc23a86150c3a11a4019804300fe016402f92cf2436135410c8c0d03920b3c036828b05c60a5c0ef80b5033a4a5c96a82fd03d3275c42b890112290676120821d27a608cc1e8868d0b3a0bf433785d3116610949308f7508f654bc0ad8f87033a00f41ae875d0dc650bc05580912149067677587b91d4102d690d84d507ba0f8c24380b5048232cc2e840b5a7a608cc2338daa806700cc19782e904e6067434487011886186c14d85ef03d221d49f380b5239201e420d40b59a9e27ec0648331016a18aa380c0331016086ca288033065e0ba41968331101e0114380480fa8d209cc070880f13ce51841d08c6d18be321c28d8c64901f28bc4078bb690eb1a6c34483312941203e01f958917e1202e019832d0d121a5c198821b28d20f74022861f0e030e8c6cd9421243d18ae0709461176e2e7462545d1a9fa0902217c605085d13862f786811ba5132e8f787011a7d12667c58fb108663eea085d221021510be2ce842e88cf0f8c1ee848d1b15100e5788ab7062a25c205ac3e307ba519c9d683bb25e2133204bc875131a52f456b408d93e6275418489ca8067025c04380db01b256c46cd95a90066184c04680b500820a6c597935d05d10306189831112f502d601980972846025cad8808701b2036c019808d0c362cdc30c8613046e366c05a82e90182514c10d40c1810e08dc97883f101820bce1f189fa818330b416681932576133205ac0972b62021c06c80db0066023430d8b37046e366c2f785eb0436514c97883f1099a10a41f184ca811b0a3c61d95390576365c0d24033812e021c11b80db01b256c46cd95a9016a0ba43028033008232445978cbd179e4d741379491043500ce04b8087046e366c01986a5043619bc2ba93cc8067025c04380c1166e02d41748605011a00cc4fd40c1812e02d41748605011a00cc043823701b6036430e8d9301820484239824d034a11442e840c185d2025c043823701b60364ad88d9b2b5211e498182f309a20304268821b07e22b8c10b85111015030615d8efb01810bce04b808726060ba411b95b11b364bc425c80c11b1a50cc16681931af104c603688d3134e47144d740c1ab5e2f82046c08701b60364ad88d9b2b5201141b8803116524d742858bbb1b2e09ba019c0b505d2181404b8087046e03040198bb5166e22fa019c097010e0f741f180b505d2181411b80db01b2366cad4861d1b2600cc25d933b27e611e42018121049a2d145e38b4e8067025c04380d901b608dc05a82e901820f741f18033024211cc0d2848f099900ce04b808707ba15cc6c9861d08d208dc05a82e901820f8c25286052b62366c1678479090e12d45f583af0552021c11b80d9019256a4036821b28ce0bcc02f8399010a3014019862b05ea1c0c046894914f623cc5258a75062a4712046c499026239d4233808d09c2203a24ccfc91eae3e3c1638fb4826304c446944678dd21bac3d28749090a252c5278ddb15050be623393e285e72eb49c9868d274103061ee92f128ce086a05ac0b505c6025cad882f916f2030404b82e3016a0be45bc8087166e09cc179938f09a62b6457342f3812e021c05a8b3705c60be45bc8d9b2b520bcc24c91c9117f4ebc2d2c80515f912663019503275201149d742f396f2021c11b80db01b256c46cd82f31b950d46817918a85e70bcc10d42f9810e2cdc11b80db2b62366cad4821b05f22f0c0b6814b28ce0f7c4fd42f982e20bce17982a4816b025cad882f9016a030606082a485f3185430e8087046e036c06c95b11b3656a40208bc319822de410d816d0296)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c8c78982831e492cc67ae8f6f1e2121663418858889f00f4227415982b22d7c14182851ff52c9e1d283ad00be4b620accb5f02b23fb2591c281050a3e02133c26d04ce09aa590c04717a52c7e078826888bf0e1c22f4b1b88ee080a588ce4d01a63b422cfc3830b3e0fda586cc410e252c168fa8030955b2ab47ba4afd8036538428994e295e74e440164ae7803637d256cc0bf07f92b5e0a8863c95ab00c405f8fc495a73fec0b08e84959b50f40ea4acb97da05c2562c18d24792b0e0048394952f2a5c0ba4ab3a8ce4f3a557c063018d2ab60b08e7294c329847ba4aab81fe4902554c97115ce12a457545c98bb627ca22cc5c908b12a8e0db84c3255d2a7e14683f0953305cc9579300952f041c0758172952751847404a458a3e093251eca3d148a0c1c4a14a85860a248a533ca4b15320c2c4b44a619e9e09f47d74a478912041c65e80ed05990bde15d82bd05ee0d540d247c5a2d6392c7fd837922b1030e2c787c4817f02fc0614967948e259c1858a9692b30c144ac4a5d84760ba24ccc98d2a4d147e0b7816d0349122600c8ca088b34b2c24484591331037619a81b31a02037204ec09d0a3d29060478492899f21ac0fc84ce86cf151c1b345cf8b9e4f5a17bc1a505ee02d2513ccbd0599272e31c8b62935b283c496831713590e5623b8473072926ee66c8240934b3a040698ffa9333172495e470381121c0a099c1330e771cec1898305156504ce0998a50932f28749d189e08b9b545caa982fd05f617349244993938a239c50d89e102221bba253c997094e264a3f2c63b180105f6194817c82ab2484497893102aa248a250c61b24d5108e21187e50941265696e8032932300f4742498da7ca54a24c3c995112a10044c348598d161a4c34b8858923b468c1364919a7a621ac12742e185c200ca48ac09b05ea085a35cc6b90b01244e0fb8ba30c76078c51781f703ea3efc5d18021004635ca488c2750502313a480c9a5123e0c1c4d3463d8c7a128a333c6670545235e369807682af055c1f8825d2451235617d89d291a712b449948d193fe24a425689f6917f330c33744df89be2e92444c09518c521d62b3931a90c303b45f048578c063d2a402c4770759179e00d90088ba3179c2e8835108ee1acc19a823d100a35a22f3c5d106a211dc2f346a789821a9a26fc4df1711199e2138f648ba3215c3568735105e062c433819320be0cbc33385d11ad1215e3338735047a117242acc5304f6335a410d4fd066a164c2ca8f50901f27841898a1c90171ab419a85e90bda2b742d94805a51e16ca3dcc383071a11e23c3c5451b911dce8a191490cc24502264c3f109911cd619a928f29f911462288a9e8c0f50b43ec44df8ad2137a060c0c125dd179e11f85a7113a181c2f34701a4c61ae6937835c8ccf08fc2d385e70c0e2292315c19b24a1181e315860701a638e45308e268c0f37ec75c80390c0e3a32315ce4301a63b0a303c5471d86527475c45e7a25a44248238a611d7d178634585568bbb00e452145d18b660ea400485968b4b06a444445a3a21251847f6457f847236b22a8c8d711b113de013845c89bf14bc35c925889431724211449f893e0a1413c8e1a893f38d413b8e24892b084c0164487854251ec153445d8262505a22dcb6521f9114e2bf8ff48857442c45e8fee884b43d445e8fe485bf0b7c39a925887a3151443443c988ba3c3a17cd60905f10e4e992880086e31acc9964351960653f219ccf0d05950be682f8393195e1544165424f8b460314119424d802e17720f4c18b06890796293852d2289067610383aa831f03c4138404d86ca01320bbc5e709ee17820acc28721f104c64dd88d4823f21ac6de8078820307940fa8dad03ee047cb0340b581e209ba046c26d02ee046a041cc4107ed00ce0198c0d010651440198083065e0ba43488dd3031e31c40cb8171181a0b3c0468875019202d423b80e301c20c84080832d013102d65768469065a0cbc036847503d102360418033065e0ba43488dd3031e31c40cb81710d360cc460685d10192023423b850f01c20c8405a8101979a347c699824f1a5902d619689d28133137c4ea408d80661dfc041869b065e0cc42e8940710f60ba40ef828b0d22374c0c78c71032e05c434b8c0d0392023403d850f26de0f8a046c083065e0cc434d85d108d200cc17486911ba631c40ce408380660264275805f011a016c05a80db1776010c59495b11b36572c10c8c0d10be020c08095170cce0ba40ef84e115da05341b88350820300cc02180b5013213ac02f808d181a217c041805b00f2036c5dd95b11b36572c5768c0d020214ec1b84101a3160f74284842b24ea169204cc0b501b6023406c80330432303402181c900f602643408101112205446b5803101e6127c1eb84a2820302d404c91c9011a00cc60692990432010c14580db00f614ec93a80e509c20b3c06d95cb29d61a0417e823f00da1334080860308ca0434a978f7b123a04c4569886112d504c619c87490dd604aa080c4cd2a5e04040988b21131504c67bc8861023104068b9916922fa05148bd4099816a01ec06d808d2b9608dc06c80330432303402181c902020b8c98394d70a0e0e946199217073600a409883bf07924e5c04c413394820c245424101816a01ec06d808d2b9603640198219181a010c0e482e90516) (ReplayFast.packedGroup 6 0x56c25f8eb9043641eca058677123912fe08e83d30e263ae488685230c921594384926d097e160a33bc0351c71159638982191a9a3f9a25fc5ad22110f4e08e81e50cee1884389864902b60f4c761803d08a2448c48e9087188e55dc0ba913f097e1d643d9856507c654022b2d13f0c92056c23d84b2897f342c6788433226a506431c898287a704740f286211bba192455a821b28160f4c6fd88631d350f4e324803d1012056c2b29595089e022c93984bf15ca0f4a55ac11d03ca19dc38984c50c92056c56585850fa61f6c3af875b19ba2ad41d784511bf60f7475f8dc31d760e845764ab58cee188408e81e50e2619245848c470aee026cabb90b702ea0f8c55a8ce907a52b2e08e81e50cee18846ee87130c9215942b38acb1612311cabb90b702ea0f8c2448b15156a33a2584cebd223616b45848d60962b0f8c1e991209597159c2b286770c4204746ee87130c921294abb90b702ea0f8c2448ab519d20f4c88e911b08662a6a55ac40b0b8a2ad4a0f8fbc956b4c9ca0c911c953714b42d68a9a8cef19dc9b48ab48cef131426389fa8c432f8c9fc44518122350c9b293528593122496b411d823a37745d0845c823b377419a86a50c0a18842f6811d0c7618dc3348cc3059207c40ba92731bb50b268fc882e823b1a9430286210bd217b43eb8b15065e37743898335098a19c434e84c715ba167462095ab08a22d0c08e8d7b26d60b2408a95390046563a164c2c3066a0b2410d804727050476197882f0326062c0cd811d15963eca228c4750cee11446e94463a706118a072c1b300fa01ec0724713984237d429b833515ca05d49c18197112248cc33586690436006400d8e1b0e26389c10993cb005a2e8c2f7861b27f5389e0cb81750cd6086c70d8669066a260c583c59d15c51c4e6fa8c21032e05d43358ae51122086c29b923300320cd4a008421188e1c4c25f801b160e011400b866927060eac602898f0735386e2e38bdd279608ac57147138a6e1c4c1fd8c4115c6171c9e54c219bea14dc19a92f70092131caad921f26d242dc8fc8d4927960f7c70d821b0aee519c1138e25073a389ca9d8c2128ed389e29b8049243e4bdc2638ce908722cf49b84e2587fa155ca9d843925a1386e9398df495e719cc28f91f715e537d6b0d84c513f52f8e3418be29bcf52ec35d4197832e4e6a0d1c569034526ee10c89ba9bbf54048ff87129bb705d410d8489042d114e29784529ba70be407b4dc98076515c6a6491da85e4d94a6442f785ee2472604c50b0a0e30226dec04326a1067e1a7819e880b10141b543cb9b7a0f2a6dfc20b12312b1609f92fc879711c41c083cb158a0ff26dec3810d0a1a4c2388dde9b670b940194daba8c23ae48878221220d36964df88011b33275c46e82d71355365e2b482089b23113c76d4d8d889e3b1a6c4c3351aa935ce9da8e649adf08ec0194357943a273c49983571a212b362998acc9aaf2f2c6298d0f28d235bc6814ad984e62b622f1c53303aa1c2c3ef85e3283a16dc8714aef9b3256da4c9d20b1325234e4698a0a8c5300dc314412388ae048a572c4c702e922ae57788ab08022b9247ec8fd20c246e26a8d12b04e10b0616081f682e706cc0b980fd01fe339269fcf7927ba3eea3f2c6a52a921f946e74d3b8b5a3c8a415c1b3105534a62a691328247019c0914a918b5a371251ed1e9147a3c0a47ec5450a9641b208bca91121a045c47e41ed8a8e07b2683d5490bc102b6056855e89934f2c2644ce5a66a147a670c4cd1ad6134a66fc52f262e56da66bc63b0d5219ba660c625156a17d251eca3d20552a566028398947b35bc8e34959947a2a541888958917f0cd429e88be84bb097407d4cbfa25e3afc24d8fec99670aac4dc4caf8c76373a33bc67724b50d56335866906a932866ab8fca993b40c48064c91a1f6441421b90f498e314dc3fb4c639fe23b0c8a28d6f2245317e1908c4b989646a429591a69897148c29291aa952b2a544b24a418a5a29025a6c56916992bce348866e92af0cd417f895715e5192e2d4864a988712ac50a45a5834e169261dc6bb25e905f60d6817c8bc319bc2f088be92fb16e486345978d2625f4166811d0b2d220e44188cc986742742b5907091a7234c50e409d813a01e2616c605059107ce0f98ce4980347e42314ab1901e26ca481cab108d6240a5f6c2fb29ba34ea080c1011ecd2fae0fb854f252a4dca5f3c2172602025490a4ad795ae13325e9d0e722d209ec810444f889e35825e3c1f1004d18f631e84cc8c4f1abc23b862696fb0cd46f04b7787064e4a5b6c3a91b5a1742582c26116092d8e294948096a70124ac94379a3623974810837923b12d3e4168b52922314645a74855922221521c7c0eb071d132e23484ca8c170b8c9dc445f8c16117a48ac5771229215e35788568d570cac3554b5f839e36fa1cbc69b072d11360e1844c840319e41004b5b802e4baa5aac1a92661007e0e6801e96a718147dc4b4f8a22337a2f9cb770be50c9e1939340969b09ec5be4af78d4a2bda253c4a713152b561c28ad495b32c8c9188fde870b0e1456c409d8326066c04e4b399eba05847354665a102446c87c91270cca42f20e9c03b03a52ab65568fa8966b06dc0b945cf81da36242e78268859318ac164426b8252384207ac26d04d603d49584b318a261824a364b239662)) (q (ReplayFast.packedGroup 6 0x25e03e81cb00f6036c06c8237280a057c018808b1b5a1454997853f055206e404e899d280e007ca6b82191bba54f478781010c4a028c1d184110586199c07287fb012e33840a3d5bf21fd04066d681cb003e036403d807d24e603946708101074622446b583d282030e941f184691301028e10c801f01b6036403e80c90c4a0a8c1d1920502b622c44ad8321014636340cf8e9a813b08dc03e81cb00f6036c06c940502be00c499785070a26181413994d70372562ca03801f1982041c1d182c91646260c3c0863b0cd20f8c1838f5c803f08ec00f4027834e325200fc33501b608dc03e807b133a0b3c06c80c903461894581941b058e09cc5a885eb003e05240a3803101ca49cc14a821b01360854016853f0202372c0138dad083628f45b1901b20263a1c80f810b2059007e0aa82cf0346189416385eb09c2506c58192a101b608dc03e807b133a036426684d302a2069400f91c907ae518c78783c92752027408082151aa9007e16784e1099a054426992a1046e0f7400f84e106b505560d182cf2836036c03e807b133a0364929920505e601f40d182cf058e2d4491983df160603648e483fd01b601ec92984e128364a844ce83c301e6057c08d8db1138254ec181841b1a7e129c0aa43c380fa068c16782c716a248cc1ef807b133a036c92986250bd6138495080312b420f0c1e28429005a117c1e9c23f07a634fc253917323ca479c4b091d287a708fca97891b2b7e45f48b485ad22f50b1e03e807b133a4d5a0d1c0db046e01f403d899d059e036411f83a10746068c22e832f0c0a057c01882c705920f4c35293f90bd2502c2f686692726086c7c482112892009a1e9cce1157e134a163c3e31b31096e12d8b3083470b3c6ee847507460e8403e807b133a036c06c81a301ca0b1c2f582a70546515410c825b084e00c44e08ce118fd0b1e1678ddd046e0b1c10c89fb06b70f8c670860b24150b1e167821b12da0a7c9c989fb12220f7448a9187003d068e16780db046e03640d187af02064fac305888f03ea510c43d85eb0be249cc016821b122227ea0d1c0fd0062068c939821b013609461ee89fa834703f4018808b01b6494c0ad82cf04e608dc06c80c91b9a3454a2195a119ca2aac15486050d060a84598946d04324af429f88b112b60c8422782511e0214741e981a31d4909460cf8ea3058e3a620cfc35b0e4a09447598ead033e3ac21adc7530fa60d6c21b94411dfd256e4ad86d90fa602a47708ee328823a724adc7251866256c28e856b233d256e392825121a643640cf90d69163256c8ab914d18964554862908b11620d3c2db8569038e53124adc3211b22028c76882c71d511a0e208825b0586086c4b6887b26910b06345868317460b024a2c6a51a2d0c1e4b3830712b60c144a24307860e0c4451f48c18c6e4d8a378c113034e12a43788ac48daf4be438686e10e0a48d401d856701220ee498d80ab08f623022f3c5e7246502b60568e2d1ade02b471690a516123f6c85490a70b5a148c83f86d717424724850908d0a8a15643e5926d0b06197c79e829d21552e8685290a9214e16b411f83dd13f91b5e94c823b07ba3662056cb091fb6032436b903500a62e8494c90990072429c2a3852701592e8636b903516123f6c79e829720fe0a44839829d2156003485347d18daa01ca36bd0a521523a7c23690a100aa0324b0b86d70fa2351c8534b09961238b45d090351792015401b80c900e61b5c3e890a70a5252da5e4c46d21412e865d08b09a14e2c24aaa9098974338b4853803700a603242a3852901592c2685390a52392428474f8d652151114e299803729190b8617092c2840b14747f1820500763ad2102c51d1fc643c4102903d0a8e14a457a90ed21e216b4879430981a645e2102d0f10a3a3f8c5e48e35006e2c241139077043a08e411a8c1b0e0a43cc9168569040a433c5d089e30612114a5e4cb09046e017403f80411eb52c268788b09174243ca584d0f10a3a3f8c2948dad1d6a437c5e48d4c959714a45e48c1a8e3318149fc41d78dc2075a28eceb50a3a4a6486d803d0e3238d487993070a42433c610835c956b037c0844719843214745659077006a2c24a3786e30eba3374878451d97aa38d428e8eb521da2ad4369c0d3250e1b4cb0b451d97aa38d475a90f30e32013c02a805321be40f44358dad043a43b495290770392077c0ee820d0a3a4e2a249cd850016124a5eacbd521e63ad462380c921e243b406c8cf901b6223c021821920ee1a1c3ed86e10206056c0544c47a1e243cc021807f00be437c10c90770ad252a48764c218eae1b7455a4bd58e320a8a5d0c5ad21d92d0e7e89318962b034c5484b0981a643b2565d29921b52ad610c90768d7314b435c4719a1e643c4291871921b6086483b8eb50ad200f443e90ec8e334a6414b8f5a8e2f56dc3a3870709f2521236ec08f0e2e1b7438c4863811e1f1c3e787cb245a1b8438cd26d285202ac18794c88cef19dc18b8315134d19de48f831312491596a1582ed0e321cfc18f44bf807a39f21e9cf0b28ea42d2156d61529cd0476389811d07a6443c762803d228a37740ad82ad097e1d74371870f17aa4d4c8448091043244947f98c47183605d442e8e44897f047438983d3221e07941ae42ada21e451406482ac87a70f4c08e8713221a148c3108ddd0c92) (ReplayFast.packedGroup 6 0x3f2c291824904950b0e34382798a8a30ba125c50f1f25092610c8f45097e1c0210ac0d324f1066691a875f00aa0f9c0cc837c83cb1a3465b8ca88373071ca3f41a38fa61f6c916875b1b2e000c1af40b5816a0bea0cfc68b0d26260a0afd0f5218a09e48ab4155a95a37920a8d359046a085a0a2c74f24e6086c0af815107c601040cf807f00be135496d8087034608e40aa821715320cb46d281450749055619a81548347057c0a883e323f2067c96d92730436090410588b7058a26fc020807f00be09049e983e3243649cc9cb827313ea168a0cfc15f02a2007c0bdc3e313cd057e0a8833524e601040b6816f02be379c00f95b1010a366c5948d49020e2f0c02d82c504e60cac064821b28d2355c1ee89be82bf0cd4939823f09aa1aec198832d0436085c0aac5090a32268a0a8c04118e2007c03f805b00b2054428f900f29750546a048351008231c400f807f00b24b6c97b8537198a0cd493983df0e9e090410d822b0aee33dc7124145803e1aec020807f00b20cd41d083a3036e0514939885d04e617c42f59393066a0f8c4d188b30b45051600f86bb074606dc020807f00b2016c0a28773220a43fc32e9102828b0f8c5798b3282034a645fa828b040903ce1f8802f097a05d205ac32d031206540a58b20815b0a44aa640a7a4ee0244a18409d8296173c17d40979c8e09fc718407d9556481200fcd6f003d01ee2e582f680af09eca30401f812e007c05383a300ae01ec7b692730c4901ee8268ec5228a03947f94057814e47241d180b5012e007c06d80d900f601f40a28057217a430481c90bb0b5a148c6b281a31fba498c10c906e80af0514064815100ae072411d821917da0274056907d21ee21c434340ad815a03ca04ed087220215a4a15922d0fa63dac939809c815b08fc06485ad0a46101c0aa80ad20f22d940d190850b060f5c324872c81e7412c2d0903280af071c0648101069603cc047805720963f342d685230a8a4a7c01d810b049636da02bc08f0696015c0aa8ff10076126c2cd82491b6d05562d685230371040688b90431fd216b42918547194e56da079c0c901e628bc82590330b5a07342039045013600c44478f2881e703240808d0b210e3fc489c81cd01e609cc5fd8f6a81e7342c24d92f901161c14018875f01e6359c89a41019aca314c7ec8101039a026c018888f1e210546823912d2226148c02b81511fda055401d817b06ce56dc04885911891054694c821904e643e484082ed0ad236dca1d8f630b7249cc898414581923afc75d8ec30a4616b47468bcb18063af40d192631d36073404d8031111e39aa053c097003e029c7618ebf1d8a3a3475c85ad233a39fc0a292731cd5051600f8097014e02d47538ebf1d723b0c76285ad1d1a467473f83490a8e071c2938ec70b72042c10c8e9a821715a4933926281e34bcc7f840a7803e02d404b807b00fa042c06d80d901e20734053808b006202440a2888f0006086478881e524bd0516a348d028217025c05a801f01e24434820821901ca3f9a053c0c9033e443c886904102be148c2a3810b014e521436d410b807608647f340f1819203c40cf9109221e42e483d910d0d0e1f4c916942b21e903c6001808f2102421c819907b2112149c2a3887706b902d604b801f01b6036403d807d0192073c05a83a1239205140a8810b011600c40788bcb011e32e2085c10b02be067c7618ebf0b5a3b120afd109221e051e2d6910c8217042c5d4815f042a411c89691292212051c8984215833e443c83d910d2082312c0dcc6870347151c617419f83ca4e920afcec31d1a3b0475c8ec7028f151c21e91fc82172c040858ec31d1a3ae48ce8e7e82174e940854145816a47241ee944f13f502d605a8097003e036c06c807b00fa03240a381451d7d051e06c80db02a2051c896904b222e451489182190c9a1da47f8414781b2036c0a880c9028e4464897904d224a086432689630201051e06c80db02a203240a3911b012208640aacfed02a700eca1c95b6828f036406d8151019208640a34151839e51a404d933e828f148c080803b2b6e3594a329110828b073c7618ebb17963b1474685ad01e2300c018809b1d79042e8868fe72ade41ea072c52900763fd434a8706816b025c00f80db01b2032410d80b501ca421c8259117228a44040e2834b0a9615a45d49147013a197c29587d30d921d7c2db86c5226a111421340e5803e086c06480d901b6025c05a80e51d763a6c2d08ec481cb007c10d80d901b601f40728cb901e2042c79b40e5803e086c06480d901b6025c05a807d01ca343c0788f6d02170a4408340e58a4616b434387d30faa48b4912942905d610442ad8f28816b44bc82391131a0a3afc89690810a46070c2a3834b00ae023c2b480b5014e166c36c875f0f7a1b142da8413088a3c3c89340b5807a44247b180a385224a6204ed2851aa6451a04bc0970a2608dc9974097813a01f403d899d0396007c06d80d9047e032411b9405265e36b40af85070a2a00c404580970146537405a946718c603944138cbf02024a7c76081451d8904067f98e7f1fd2042c7f540e58192318c0dc823f246632fc6d58a6b1fe63f946ee85ad0e5902d604b821a814701f40e5807b01b6036411b940502be00c40dc899d280e007c16181a511121fec0a98149016a2114670952f028d))) (q (q (ReplayFast.packedGroup 6 0x2f045e582ab05da26e202bc0e100ae22f462b405781c20c846a7836f06620cb410d946700ae0f740cb4057865a22dc3378c871a66015c679466f865600cc19688b70cde33f462b8cdb04ee5182337c32b00660cb445b8a2f10aa1a4433794ad19023604685931b1b920aac324815b061e254a348d461189d19be01e805718ca159c43e8c6c8643038451783210e2a19bc5db803f104d19be34486910cde0cb410c8bcd178a2fdc5fe94371781209e5e68bf1178a2fdc5fe821b050e151c2dc81ff04a62f62190c0e1065a0cc419094670432209c6438df1271234ca413c0e1007a22f46328c5710ca32323f5cdc902b6564a190c3210fb6510a190c21b01c20c8434486910cde48043f5803d065a0cac0d08ccd1bd634b432f891d02b6274a0d0c03d145e078c34d81a10656290c2d384ca8fd70c8434486910cde0cb41958d3319a2023c4e9815b089d1f6e1958032832f0cac0cb95ac8f130ff44c3477f8cd219ac5d14145828a2de23b9c05d165e007c96c476988ea0eaa38ec6ad26590fe60529298817f02fc1fc46df8b8e21e2364c7692981198611f88e88c0f08ec55b45e5a6ca4a1a280c5ad01a64cda27dc2192165024e17680931b2d005604f806f0029132e1208219046505c60da8170895f06b444a43e7852e0e92085c5b902150a661738032852f010c02f84af0517007c03f40a585ce00cc17182e105320a5c080828b04e63d647bf8fc71c2e16e429283e70996086473d8f43006a0bb444880a518723f0c1eb8fa4899715142a38f9b10d63cca1f3c299052e040417082e700663e447e385251c2e08641f38e7a814b19840b080a50dbe0c7a1f3cf43011e2da47d642e185c20a6414b81010a020a2c13982190cbe0f9c2c187d90fbe13ec2658f4089f71f643ef865f0ff6132c7ab43e787ce1fec7ab85ad1e9d0f9e79f85ad1e810b8614c82970202140432f852b04e613f42c287d90fbe05dc27e8299052e040429585010cbe0a2c2dc8e690b0a1f6c37082e107ce3d24025853b0a1e0dcc7aa8f4f087605847a98d59074638221f3c4fd05320a5c080852b0a02197c14585b91cd20f9c2c242e185320a5c08085010cbe14ac14584fb05c213f42dc85851cd23d241f3c7db007a516a170c29709f60a6408085010cbe14ac13982e10bca1fbc3f5875b24da16142b38e7119e23e12170c29705320404280828b04e60b843b98f4c85c30b8414b82990202140432f852b04e6181c6a142e1852e0a6408085010cbe13ec295828b1cde3d247c28f872432071c1a68567247e0f9c36487db1f0614fc37094471c1e1dfc1708f2d0a8e3e3a27dc299052e0404280865f0a5609cc27d871d0ff61e242b382191c0e399c2c287db0dc2511c79f478984e60a6414b81010a0213ec3b9c7fb04323cf238ec299052e040427d85b9038e012c280852b051609cc3c482190ee639c47d18f3d1f2a15a4a15834b0a8a1c723b9c5b9038e197c295834d0ace1fec36487730a8a3cea27dc219052e0a2c2808f4d05320404295865f0ace1dcc280829705160a64080852b0cbe16143ea92250fb21f7c139882709f614aca598f4e904f197c29585de8ff7197c295856929921f4c3b4d22d0e4a1da23b9cf571f463d041768bee8ed316e45114501852e3dd47be8299052e040429585011ee239b401e835d0eae49b434387688a0314040218297053204041458f470b72071c2958f7d0f123dcc1a585451eea16b4085876984323ce2280c2971cda383428080d31ee9140614b8e6d04323ce4706829902020a2c7a38f7d006a16e43b48f2b0a021b64a374501a45a335410e8dad1ee60d2c2a285008ed3014c3698f748e5b0f5c8b0471795da13144b844eb977613aa203c4071e311c0694c83a88d8b0b8c4174695998619c2341d3752466006400d8cce8cef14bc5a6426d8236490c13646678862560a2cdc0210b3518a63688dfe83730d3c0dc41698a5e05a2254c1cd160d0e162548ac4804b00941c245cf80c221422e5c3591ae5053e0a78ac88a9b007c96444cf803e4dda1cbc54d072d10be197842e8397072c267401d803a291a2d1c32d1b29166e0128b5a870b005c1c244cb8a4a177a0abd38702ad126626584988af312f441c454b898219ca29ac6af17ad147602492088357069c0d481ab110d12fe5889164894f19dc4f289b7062224da249cb391ed1117e00f8084886f007c4f74413894a0f7c6ae440991c6238447288eb118e102446c4407806e38421e9c2e704810f2657d8aff157221044b9435f86be408c293900686bf14a429a919685ef0eec1ef4279a5422c0c2bc41019f9604047c98faf0a5a0bdc70c87bb0eba1b8c13c8f251cfa4a1c1af43c38a4e124a13cc101117a3e4a080c1011cf9092613c926282033f2c7e48faf0b5a040470c82491e4a0c1e294871682d30244adb81690ace37242558cde82033f2c7e48e7d02020f0c79241019f9239f408082191e8a0c1c7ce88bb0c490c1e02a86d31f5d040616783c31e4a4a6410c810124763d1417683068787306c3839225058e3eba1bed36524c50d7e10c8f4485ef39f41248f251f920bdc7d7435b847a00ca183d2a71f5d0c0e094862885ef14a46a68707244a3f2c163c5290b5a092e91c874684933f247e582490b5a3eba124cfc91f96148c10c8f45049609247c9839f1f5e0b0c7ce424b9f92) (ReplayFast.packedGroup 6 0xdcc6398c6907661dd43b886e30e1e1e4460d8c6f053a53a41d842f798b609fc64792f719120bdc4c443b1809209fc26b84d90a3a154c0848c6705e2037cb1142f78eca1d8c3d9876f076a31cc63483d719060bdc5ff436184fe135c25884b3085a19245958c6685ef135c0b0866309650ab62df80e7076109fe5ef8c6109b231cc295827f1906197421f8c8f055a31bc29d82f70876311445d8c971912316c40f8b9885ef3184639827f1906197421f8c8f01020ab4637853b25f6136c26b8673167e0bdc5ab42ad8102105c622865d087e323c1b08c67055a316c1a4c39d0691105e21d8b610f6e1c3c4ad42ad86c2319c32e84db10e632241568b9884ff3184639836118ce16f46378417191e1d9c634896f05e209fca3047678a56136c48e8922882f0d8463380e1082e31a22decc6118e60d84633852b09b62ffc32f921918d225bc178827d0ff60864612441789b653943ba870f0dc60d84633803b25f251144a9808086c30d84647876718d21e3c64185bd188a10c420b87930e1e0f5c4488c6f12b72ee45ff45bd87ae16f23b3c361191e136ca7287710eda1e443b08417086224746228c6f0a1e32241ce898918b516f62de8891191226145cc8c6f073a306c3b38c5a86c300f41b0495384e6056c28e491da9ca1dd4387852b17c921ce07784d7163a4e5c0ad82730966247497c47b18d764b1a21fc4d710e610fc3d84923876a49546a5491d8e1e1eda48dc4d70cc605842598b750f6d0ad611a8d30831f092415382e3031d091e123862d0569245608a845c9223084c10d48ff8c0a33ba471c6af27d9141632e843b0a0922c645e8e1c833302440cc48af83625752447c58d140113de00f804c892715d434d419f833e23fc16888f2833f0b5c16a8a34820b152c2f78d230a96223c19a84c5098206f43548b6f0bd231c490f8019003654e44578857292e28ec0cf8d390ade13bc0c4818d020a0f5467593930d36313427b8493123e248c49283051eb922be2a5861b1475225629793171fe9155e9b485570d29223e26085370ce513ae69d8f2080af015c275418f80ae063a0cfc057033d01f602b807c911b015c90245e780ae179a444c0571111221e02b8ac282e7015c0b947e580ae1f92441c057152901ee02b807a90ef015c6a8487180ae3392211c0570845219e02b8b1e90cb015c61d486180ae2faa42ac05717cd214e02b8aaa90a3015c522445980ae116228fc0570a3d211602b88608d77015c35d457380ae15ca41cc0572789209e02b8b168adf015c2b747db80ae4f621e6c05707991f3e02b88ae8ed7015c6e5471b80ae3b7a38ac0571be51b4602b8fbe80cb015c032400980ae002235fc05718291a7602b8c048d37015c4c1433780ae0cda34bc05717f51a4602b88528d13015c5f0468380ae2f7233ac057177519be02b8b448b77015c447456380ae1a720d2c057034908be11795a287b30e741ec4553852a483a276c30b00ed137e02b8889042d10f6433861b0ce503d607a8e1486df06bc27643679b5a563c5d6426b84d63e9a0f9c55303e50cc602b9473018e2fea196c27d0201069e0d38f16864314a41b342e1a8ee2c32152c43d0201000e00182088547029460481e083b709ec0ed4249854a02941514215814a4c1a03bcf7d1eea01dc78982491c1a306c03b8f7f1e2616b429787090e0e49b491292631a8e156c10a42c7858e4d54adb42499cda3dd403b8f1306563dc41908f7f19ea35947b940779efa3dd47bf832b1ee20924706832d00ee0e747b980551a8e1f3c36a8b491cd901de7bf85ad06563dc41708f5d049238342918ded0ac61f3c36a807701a639b2124cf7f0a460cb41958f71073e3dd410c8f730b5a092479c432d8656143c7b842e185c24a62195cf7f1eea3df473695bb0eae49b43aa92250b5a14b43b543219efa0c84706801f1efe3dd42d6823f13e10c867bf8f750b5a148c0648e6d046e00d46e28f2b1b5a49fc7b942159e563dcc3c18f38838723ec18a88c88357007cab240c38652030a0d0d299043505560da82e880af1a2434d94a300ae055434b8689231d055602b83f90356055402b81a118e2508c5c041ab80da52920aac1c302aa0cac0d58033175506ae6f88deb18361c1c9128a2f0a8e357c6d44155838608540d583210fb62e7c01b8de502aa3fd410a81a100ae19d4384926d0e1a1b8402b85850cba375c1eb8bf11b3a511c6c04321865600cc0e1832116f62e043688b8b04fe2e5c5d2803b065a0cc42d6822109be519c5c943498fee142ca0f432f8b763172190c1c3145e0c262a3841883871f6c5db8c8d190228bc5c28c8718da00d40e141aba01e06aa10ac5291925070e2d682148357015c022949e83431a6c34494a3201e007ca5d41978356223444140e187ae1a0a02bc0e1069228bc0e1832100ae065c6968de5173e14b401c805303420864a2e8bf1199a33b4047871b0dba056c35f8c3701be011c14e810883430384517836f19020c246ce419781c20c8402b819701c2524c51785471ae1065ea2e8197014a50520cbc219032e08641978b8d0342137606483c2865f28bc26e8b89171e0cbc5c540578642038402b927328ba3034337432f85da0cba337cc370432149c0cb803d181619bc699856910fa347a337cc0f05da304c197ca2f065a0cbc6594197945e0cb41978bcd178a)) (q (ReplayFast.packedGroup 6 0x1514a07400d80fe042c03b8079029a0e7c1d18045001a3b5c3aa90cb08be45fc8b5915d20aa138c8b1837303891d561489306838b45ec82a915d0eaa07148b84755885a326a0e2c1090c490036022807700f2071488181e124e60a448c190cd001a117c82b41c5808a05341cf807900ee1d540e285ad21f20784939829122de431c006845f20a11d562a2854708be413a0e2c523008a01dc93982190ab21f2c936927724c6160c84b908d0cba0dcc849410b80ee05341cf83a3008a456c8ba82af22ee0d2c2a285230eaa55d40e881e1043228b4148909121920714085475580f2001629d800480ff001403cc14d074601e41fc839f003e011403f805b01f2106caba4721808a0a2a13fc05d051501e69358032800b05341cf83a3003e011403f805b00ba0014312853704e60cd42f58b0329fa0aac07c8721005a106c3cf820f043500160a6801f008a01fc02e805b24360e7c1d18625242201e4581882f04fe542c20d80048e4323f48ba8b631ff91c665b18ffa85572c0c43d40058056459c829915b22ea45dc7fe90c90e32351ca7f8277055613f43e380051519020e1de80828e33459c8ad9175295245da13fc6af14761a0c43c414d80ee2de4022850f23920214010805b00b2147c04393f5107e053413f864b04351bfe1c8828a882b00d435b86d90829114e0248d48850b14cc1428a3308a515fe023857e821303bc2e2810888df15042a1846e8aff0294a06443b88761c84111428b8516021222fc043259e017422f426b84d63d8a0bac1751bee24a2280c23526c5116e417845c88570224161402b80563fbc22d8e3f1d8200ec89d913908561bfc89485ad0a021d54042442b80563fbc760803b08b638fc38c857f073e10aa3aac45b1c7e0104161471988b6021c71f457fa27244ec0158fef222a53fc894450180563fbc89c852908b638fc02f805d11fa2bd2015c45b1c7e00ac02191292272086489d8ec103c2420c87e85230b5a498c3e9922d28561ff222dd1390eaa1bfc89d85230e3241240369129075a0eac2d68ec1006a034c280911f08b615fc45a4755a27644a43aa8fef058e3b023aac7550a1e442a3aad13b0a4600e466e875704323b0484186dd21f91c66894913b1d821c0e01a85231629116e1eb845b226d1bfe89c86ff0a4644ea37fc01f1c7e3b0401a9139019244a41d582371b5a44ec54890488d8b55943624097812e387237ec08900ed1b2e076828d27a105664cc8b9502b11a6620b87ac8cff2bac4b884ab15e119ae1ce89848c974f4c55946238cba45a2309c6d1029a2182107c20f0481183e31192628b7b14bc6e442c385863d8a1bed4a729cd0b0e735860f1ebe0df47058f6d1ed616b429185bd1e2208648e48f3705863d822decf6b06fa382c7b6860f1ebe47246b28f6086fb3dac4238f6d058e148c78882190b7a0df479b460f9eda183c2d68f6a8c1f39ac7b595bb1a261d522dec2191cd64a1c79b459d88d218922a9c5db02011476139870289b700f401c803f1bf1075e069852f1a9a1b04386800b03ad13668ed865f23b9135e38c845c898f044c96044b38cd219ac2b144638efe1e02084c047053a2b3c063810888a34bdc02485c70aa60a5426388788723016402d885086ab0d548a7438d935227cc18989d484bf097c1244389a846189217bd16d1ff63b3c36b915e857b1b64a224247aaa634ba10fc901043e249418589c8843f0c4454241cf8476186c0e7803303e30eb459b89ee839f0a3c352861b05d2073c210810513dd073e15c82bd051e4a6401981cf0ac6086cacb82f6839f14dc2e381cf0d1a19a431c863b1986155c1378383003600a46c583df242105c619a8adc82ab29fc47c4121843a087c2ce40c7818e186c08e40c78d4a031c9e585ef26be131c2f684c5024248c497d8041075a2bb2090c6a5018e4d7c263936b029618ec2f684c502e2047417b80330d3a10141d689ee818f047430983350bd217b42f786a5018e167411a85630cde0ba433481f10241031e2f780c724e6122410d8839042d031e38980c70c361a943eb83350bd217b4262864902b605d457286690e3633ac56e95ab02aa35bc41541559166475477891bd08a2464a063c4c5018e106a090c17523f222dc16640c78c36184c35287d7066a17a42f685ef02420ba40aa824719d616749598ca307121c4c11d82c9018e2c9c34c8462848f186c2f486a50fae184c95985ef0bda0cd4090815505d2158c3378669071a0e4411d82350592031c3e78c0082434acc090860f24861674aa98563189a0b32040c081048d030e04080c282fb02040be44b18102192a24bc081249d11be040936c887f0204427443b81021bfa0c3c081030d10e604086ca882f020437e43b5810219fa1d9c081100d0ec6040880286c302043e042f790722bda178cb5f26950ab62a3939c84ff4f6c90f95e307bd076624b840f018102060ec8c730a5a0bdc0408bdf007a09fc9448bdb0ea631a43c583b105e20ab41b043b183b2020405688bd18dd0d86a6c8c6685ef31cc641808117be09fc9398c6f12362ffa0ecc08117be09fc17b8c8f18e233141ce8b991912311401a83b119060ecc63781d90112056c1b096130f6d076613f84d904e60a6c0ec8c770e1a04a43d1846e876709fc14e808904fe31c41ce93e90e262d1c21c8ace876300d413f80490a6e) (q (ReplayFast.packedGroup 6 0x7b6064919904d2401c76e95b70e161cfc8a5824b2b9a0c72055c279213605a48c691610b0e519c8cc8269200e3b74adb870d0dc200fc8a5865f0cc6466c8ca8465125202ac0058f87233209a4803827921363b74adb8705241a00fc8cb91fb02de0aa40f6905900fe0fcc58c4465a296466432f919b062e3e1c14a89aa82d3466413490071dba56dc3829235007e159c0b480910b7a0ee444a87c923290e9e13c83a72135092e134803f200e465ca828707244a169c76e919906be092a1d3c21d044e1192176c4f9112909e61d382699f0e49cc8cd80472332086484d856922963b741349109014a09e4868841105d650a491687d3250909e632f827d05da16e42b2951102b62ad2134d199229649cc8cd865f24c2086484d856904d209e486882ab8b721b2213cd273059e011c10c8291082237349eb920e84d30a0c8cd92731f0d01fe8c2807f232d065629d8215032a325c3124195a81617bc29d804b243e007c26a921b042a502414e819504d2086422f8bbd1122072458185eb29fa0aac3bf802d099609e41e095f706e656fc20d8d3f0f12474a134c21908be14ec025921f003e502410a81c924d609a40ca8b03109e132a134c891020a5024aed926b0a76169494e85f4823750fc08d826890f31114a8e48739ee20cb47a442d185a2250446482d512790b4643988cd05a2232a439c2d705a62552422c20d19b11ea60108019051519be675866e8f1f00ec6cf440b89ce102a35ac4772af904ae065812a8bff282c0dec5ff172202240de89ad00ed0f6e23b83db174d06f60de89f68bff1ad44fb45e78bce158a119c0a50435083e23b86af247a063412083350c4e18941d683ab1606504c30085ff0a6e21ac119820f00591a66120958f1959120e146884488fb0e6c241847d0fd90c867fd8e4b20a245ac01b8053064116960178004838307040e38fe088e33be473b8e84854b0a947d34465a32e416445c8e54851f0a3c340440b868206fa0cbc64914a21694526847108ca576c52989410d6613a4527813f032e1e3c2058b248b4b294445688ed149625040448477022611ac0d68fbb18563e9c25a8a4f027e18bc3668385019f033c34c44658c9211c41e58a490166163420095db01123ea425a8b250c06572c205818b0f1e11943d483752571065e3d6823f11522944359937f11da065c11c8a21065202c420b843f022628c45268471248613a496244af8b4a12ba433c0c72c36279a430c20b049d213e35984770e6a16cc1718fb6907f100486143ff93d2227420089f0812b025404d83fe829b07d4030814c8d7f14e4149935a832b06540c686be8cc326a42e489ea8a9708f4277ca1b09de24d458d89f089df19844748a0d0a9613bc4f1883f13a2108409f8a171976090241fc54b11d2283441f89e28a9721844f18a1f109e24d42a589b506221bf22a5ca1b143e17bc2a589fc90c3287c42789350cc3198450d484f898a286a330c15b172226d43308a1f062e1bf2330c1bd13f913be277823b13c513be50d8a0d03761abc33084ef13fa4c4c9c084b5126a287c50b8847827e108241fc13d084120e6adb8c1b23bd174e2ff85d2900f005c01081ef19dd0e461c893c290070a9c22e46f18a32098c10b44e9896a13a233cc3f90c49153607693d08833175431242a3814a0a8c00b8afc85c30b849c94343868600ca1cdcd111ba24c821c5c549273e088a132c3850cf2131a07dd2b5084e03ea130c1ab003e0eb41b1880305c61814166826116b2073c9ad426183561814166801f075a0d9440182e3003a2a2459b83f906c60eac352838b04ca098405d82e0871706ac544801f075a0d94673854d0d4a200c30282e3003a0b3411d932306c60eac03b802f24e24e54378838b0059098611d8023162609841cd853f105600bc20d84189007007c1d587fd88da4ab220cce4f1ffa10648ba427184e209223fdc32d00ed1f5e5e788668f9f478c8e190270b7a3be23e5c27d0ff51e2e81f91011c6e440c38190f88d2f22b404442ef862e0bba263c46b098d187e29294b68b97141c30f44e38b96138a321c6430f150096011802480fb01f434b45e1866a178237ac3351a0d16ae293887c896316ac25846f1866a2c12366c46b0de105ce0b98d788c3f144c5bb460d87221b32219cfc11f1e10cc7da46099fee527480045f781e23fca2f9c113065d179eace860d0c1217ca210cd11062a4df461e44058baa1a7c25885f70c3d0f1e024888c81c7108407189fb08ee57ac31386af10ae572c58d862525422c0c5a886f5080a134419a8cf70bce062490884a3002e0f1c553442181c610843e0c47713f5108631292f701c627ec3cf8d990585038e21080e327b62c8c15389aa86570a0419547b7827a0d4a3d9c4ad268d1e8e3578dd487274c741c94793806e35b23c8c36307491e3e5278a55090625023c5c21305f900fe3c5803f00763b723c5c991200d1dfe3018475066a4ea402f80308ee332dc1268db08edf159c65540bf866a02fa26dc4db1a56388401a8e828ecf1abc6f047658112031c2e04763866a4e4a3aac5370b8e05c2271d3b51e29112e2a28d708883563c2d9441d836207121fbc113081a1104225433d82261bba0e2c6a1067a10720a6cdad0a9e0ff203cd0511ff645ac0728ece801b0fdc05f80ed2765001603c80050019042e68987d480ff) (ReplayFast.packedGroup 6 0x1c72b91ad1dca437401a807924e6404203ccdc902b60c3ca918d6d235d001e03f800f02c2148c02481d30a6e0dcc2288159074619241a58545000e39647198567038e06a414e8b631c45001e2a2834b00fe003c0b085230092074c29b83730c9201e40038037006a3a14775829d0ace06a203cc545069601fc00781610a4601240e9853706e611440ac864900f243840e3928120320a7410c81a90ad2429203cc545069601fc00781610a46074c22881590c92159c03c8eab038e06a414e92811d0901e603f800f02c2159c2a2834b0a46074c024853706e611440ac839d0c92024403c837d0406049413781c1109a0a6c0d4426f82120fe410c866484070c946358ce328be04246c7412583a601fc228800f02c2148c2b38203014611a42528124840715141a594b7103e1f1c22284490bf24dc487181c70f79074e03f800f02c2028c32f8159073a0e8c024819123c246dc29181d306e63be48e1803500f2409ca5b886309f504962b3809106fa0fac1f480350cb6194c32f836107621e543d38443024a20c42b385450696148c10187bc824b00d402a86cf0db251e40399445035a04940ae8496840701541a592350d6e140c393961883a701fc00781610146197c8f0839d236e0e8c0c881590a760f4481340a382b205841ce83a30c92392c8b59159069615140e980a30a760f447fd40a3a2d601241b9915f0ace080c86380a30e31080e8b7916b0a46071c2dc8caa83a715141a58523009214dc22883731d9e431c8af81c70ace06a414e80791ff506a629b85f50b6a32aa0acc161073a012413985610a9a06a48b5915922ca431c291834b0a8a16fc0e381590a6e0dcc3b7915e82b30124139854d02b106a602482730a9a0c4c18681a902b305641fc91f0835309cc2a685370c36022423b874f0c7e2a720b0d16d02c209cc2a690eb04ea09f4897861b23c505861ce91b523be0e8c024816123820dcc29d90251bd24a020b0c39d236a0e8c73091df0c9201240d485210a52149497d902523c63bdc35f816121d506a61ce91b50746398402481a91122409403c8ef683530e748da83a31cc2477c0248ef700f240940b080a321d50586048803500aa0d2c0b0815b097a511436c875f0372509443c91ce82c30244a918161239e0c3c0dc82bc82c3071ca918103239e037c2df86c280f30154008c3471b92037c932400f80fe012463887f727b6143c29085090a1605640d4800f023e0f5c03c91e31dee40948ef91c103aa02446e48705253e056c187922d241a1c94064929b072242c4730801102c243ac1f88655057d058602486cb04f2153203cc11f0cbe409c77c91c30f9e00ec36b815b061e12d496591d11ada55a4102400f80fe06a403c8c710092143c0ac93db0fee142c290800f07ae080c0b081d31d0a40642b38091250a1f4c3ec92350fbe0ee423d92cb2af240720e9c07f00f231c4024850f02b2003c9ed816107ae080c3fb852104fd058663893db0a1e0f5c10187f70a16148477b902523be47040ea80910e0a4a7c3af80c9072239841378349257a46d422294248023477c008821d044e22e483440118f5e085a007c1a918e20124287815927b61fdc284852107be0bdc14291e323b640948ef8bb902c200ec382870b03a61cfc005800f0022023c18f90b105d6519c226822720d10a16287804918e206a40ac87f70a420a14813902115a60c6c175831f0e7e1d043ec87f10b0a13f42ef431b80f2143c19a8c71009205640d48673050a4084569902727b61fdc1ef85090436026ca3391ff044e08dc50789b7126e10d445692e5203a11e4043859a850b31c49ed850f0fee148417b83df0a1256dc98d803b0e0a1c2c27f85690e7e0a148ee91e1216605840e9831f0016003c175844d28ce089c83542f79df23a1477b827f982e1c24936827f0b090afe96591ce835331c4024850f02b245bc7fd81a91d9e45b4142d31b04ff13f456641a98a1e3fec638804902b20014725916b2b721c24936870d0dc21c1491a803722da45bc68e93db0fee142c290865d22d20f5c17b8ecf22be12d42de94f50122586493b92cb035212fc23f85b702ca094c3798543096109e677b91c10fd64092137cacd0b6e3bbc566803b09fa16dc44a91ce8407478c77c91c310ea409a03ccc7100f2189208fcda109b101e61fc811f18e21a046e7820300f1047e1378049243e141c08f932518e2266c3b983f90f8a080e4f7820324d64cca08fc2bf131e047c171856084df31c431242699c963fec87c916f22ca16dc142406980ba01a41d542558a4a28cc1bb424b8a4640920f6c4310bc507aea91824d15ad064673092e91c9505a6378849504dd02ae022827e80ff4664134919704f2426c8038edd2b6e1c14906807f043a089c1d390590a8e07ac0278f8700820a2a03fcf8704f2426c8a5919902d2197c8cd80ab07ba519c17583e304d200fc125835f200e53648c88d6d21a20bd414a869700fe34a438d9109050226ca0b4c279213602ac1ee946705d605a40f6815b1f0e2dc413c909b01560f74a33919904d2401c76e95b705d605a4064870b0e7e452c12595cd063505a68cc8269200e3b7466f84fd2b6e1c3437087050e4a452c8cb81790322056c7c3816921a209ec12a416984d2401c0448273052a2b348cd40ab84f2426c0b4918d2a0202ac4ff8c2713f5))))) (q (q (q (ReplayFast.packedGroup 6 0x14e07c841a80a32adc2f98ae8809f02f40a481a4806f0d640078001023a2c6c50e4011802214ec0ca804903c203f45a18037199606ac43840378e9e083c50e4011800e012408180890432053c4e992931439002603f800f0c421c4c5f180090d6a0222004c713128a0fe410d836313361c4c339954900920e74365838f0f5e4aec38a86a5269e089c2f04007800e45ac0028e4b1ff600dc8b682ed281d001e008916d22d6148c1ce9159296e1f343ef927322de001c139829112fa177a003d16f22da45ac291853b0ac215348b2957924ea47c2000c00f00fe1924000800707460e740278e4b22d645648b680090a464bdc23a8617296e4dc43e3875f29ce0f943e2829d159e0f7c044848903ca1a0a027c001000e0144007847700fe0e741d18649023e14dc027854d011218fc3a78132809f047c139829d1aee013c8ef8e6107a246d2028c61b023d013e3318378800f003c000807f000e014433180090a6e1924027829b23b215842fa91cb0b8e439c9398d7717a619dc5b190ad0a8e151483387832361013e007800100fe001c028866323a600249398d7d0cc635dc2978d0d0e0e48940278e5d073e4764a5b91b0809f14bc686870b0e6e1c3436a82810cc604a401b830300ea51e416d804f20ce46c4154855503f501460038009000a392c8b38d1d22d2194432c95eb00a635f409480731aee14bc01b9257060601d47fa80510e161cdc8b5940f0a82150c1b083b30e8a1cccaec82df05ba09dc15b4073a2d2459c0849165085a245a029c0051c96002429b8649053618648b583ab0b8217d42e1805324ea3fea029c3090396360a004c11f0c4645ba003d16d23aa047c003902500120a6c0294009823e14dc32485f50012171c13d90ea80a7001c812916d023e4bdc8ed91d50c9235f4140800900a650649b885c518f2234c19a8d1923f22cf2029d2f70a6e476c19a80490bd657ac46983df043642dc950809b0aee0b843b883d48013476c2b091cf2bd610b453c4007a2da49cc08f4001801e01fc0038001001200469398678801347548b680df0092409400491c106e6038429b91cf23c610c42db828704a9002606f90250a5245b477b803b0012478c22890eb1b920c3c6b681c7239d00262948d4d0e0e489401d8da30cae193ca07846f09e5000603f800f000e037c0248523000200242ea853708a20dcc008807900a63bac7428eab006e306c13d8705245a1c940498ea1038e3bbc2df856b04a60aa429f854700e63a4a029c0df0a46000400485d5009214dc1b9807908a20704029901921c220e413d88810e0a1c1c8528725244a071c8dd834f0b7e15ac154807d1832157203ec53f0a8e418c039c0691909014e000803501be148c03683ab00121754024853706e64bdc03c8451014601f47f0805300e6034406540738122159c2c080a70fa60c5c1878725246a039cb0c901d08f65062029c091006a53d436c86db246a0db4b0c807308f6014ca0c82071fa5032e7f08091006a0494a2286d9246a032cb0c847b08fe506480e41259fc2196c329804902b60c5c18781250eea1cac07395232039039e0738b7e824b16a463580910ace148cb0c94e508f630c4a0c8779203a0ed42a1945e8197032c6358091006a48d4b0c94e508f630c4a0c877d203a105c02881b880fb02442b380350a46129441c8dc90e8e054c3828317061e0c540ae92350dae5864a72926b1862065c3bb829b0f4e4a446b690e5217a04a416f40799d9e3fec8af95b71b92159c04887050e8e054c91a869f01a230fcb0c401180fe003c0039273001319e419a864901be000403683ab00f2148c0248161024a0dcc1eb80e10a122efc0ac816f0012004432f902723a23be401b88390e0a1c9403e8b9516a248c203ed027131a08144408d6d0ad642cc17582a90b0e47fc1c0807c80233b3c7fd916f22ca10c42db82690022358a0acc04909a61344044956924d60fc413989d302b1058603c804902b6548c044956904e6056432f830f204e47443c9820482b33fec8b781ed22c904963e7865f1d9e457c2de8ffa800300040c8801f0f61000606f8523009214dc2288373024a05641d5834b0a8a0654002801f038206a40e3800123763bac87090190b7e076c38287070f7a48942bd94aa800307040008eab02c23f820e3d2f7009203bc2e28ca52a4506a6139885c8003159c2a2834b0a4600047428eef1962305a000c5670a8a0d2c2918161203e407422385bf28be1ef43df830f0db21d84000944482c300ec9404159a5ee012429b837308a2456472b91ad1dca43740ca9011007609ec6e486d7061e12d46b69419235d049697b80490a6e0dcc22880df0a460e7c7258e331c0239649398e23007609ec6e486d7061e12d46b694191cb5037e8ef815901be04941cf8e5e82b305648b540dfa3be012429b92f708a20dcc8b58ef521d246fc01a80df24e6408a06fc52f01bd056632f91e0824b04940ca8c1e824b4bdc024853706e611448b591bf1dea43a4811852f0076037e13d8dc90dae0c3c25a8d6d28324732051c37500da0eaa03cd1670cbe475a008cb951331001e03f800f00920e8c1ce816102b2074c29b845106e6001c8df8ef51cbe43a48d9834d012201540e38079053a408c297801080f34f4406f8414800f01fc0e980490a6e0dcc228800f014605841ce83a30a46) (ReplayFast.packedGroup 6 0x52ac8e49010801f40942c1927720320f5c6bb40098b4e000c0088009032a01fc01e809106321d5c93692630432065403f86b909f2527485740098022002411c85a70006003c94c807f0ba2086401e8dad0d7215a48578dc7214500460048239047a45b4008873525322db4410838c802300247e8800f28164c62007c735001308f4019800300120864858808f22da4a5c00792d5047a477c1fc807f012202942d38e61089e17740ad9069005e0a8c17e400f801249cc7d6400987f201fc001803d047208fc2d3800f183a303411e8219002e002403f80a5215e38bc84785dd206e0a8c973869903b1003e00183f900fe024401e80a50b4e003c10c80112166423c1ae926f2489004601e954b0c1d003e00183f900fe00f42d382191e7e00262b486b88007003c02082191dee3a842b48ecf1d7e00240088e7324e63be46a2865f050605dc75587e70fde1044916875b05d6000c66940119d9e3a8477b80e10b9a00442b48ebf00123bd42938ef90cbe0a0c739841105563aaa020c04101c215fc73940e180120d64008881c808308647508ecf00820bac77b856900123bd429380111df2068c94240418082004477c40419dee351475584111ce500de02086fe802349cc739400f9d0a22f4004ce731dba00047678ef70012114c755800f1d0a14bc13d81d50e1249b42c284f90265003e939800980023b740078ef71d9e00247788ef90a56004475f8283006e0654700812901c2177c3f887e90e72489416d82a91dea0eac664886b1d2503862dc85b71d563bbc1488560806f3b3c0088ebf0506000477b852b1d0a3434566870909fa530a008c0011dba3bdc2958ecf00123bc40088e85050e075438587090fbe49b43338eef0ac20a3475585051de603846088eea80232d7476e40099dba39cc01b81251d0a14ec93a8edd006e04947428e730012003c0008010806f3b74739800f1d9e114c755861b1d7e09d477a839d1dca15141d18e0110d23a1414e80370111049676e8145024a09cc2a68e72824b3bd476e81331ce61514092800e828b3be40a28eef0b6e07442388e7300022b320a2cef90a663b7477a81451ce60d24a418ee4828b09cc2b08e7282672d8c77a4125873a3b9208fc3290875042625a83de8207100448440f989120cc206fd3b7176103464568a568197087c19040a7a7a60532051c0290032211202fc13d030d015e03b832d07ea21ca003c05f000e01fc02b80c9014622f403f83c31d09028e003805f014e408a003c05f00ae001c06480a301a20d6400790231dea01b420380cb0e1a1b84a7a91bf07ae2612068c05f01a24094294800706b2003c02b80c91e32480c7cb846d26f63cba068c05f00ae01b40038359001e101c0648f191ce6306c0a9870d00161f42051c007010b54544f7405f800e143c10c80c900fe024402f8ecf173a423a02fc057043208ec00380c900da01fc048922306ba1d743ab86e324da028c02f84dd1d4215a4a6492850c923be4939882b2665017e77a8b9d215d015e02b8007001e384402b8007001e3eb402f805700fe0654064808507ae034477a902315de46fa068c05700fe001c0078195008a034411d899501560a2c06f8fec81a3015c03f8007001e065402280d104762654055828b1d7e037e02d845b26860a9a068c057000e003c03f852300be02141eb80c902d63e7a042c00700ae003c03f81951e32001c02b800f1f5603247398aad02f1017e02b807f000e4e3a02bc0d106b2001c4ca95a900ae03e401f80df0206017c042804102122cec152853d07ba049408f8f62824b546423c83bd0ecd047e020846d0476417c4014109800e03e41ac803f0206017c04280411e31040e45e90230896404207cc0071b36265411d80c908be010c10c809101ce3afc5ce908081cf23fc971405781a2001c4ca80db0476039c02b845f175249cc0c982c525c60b0a073c0d1000e26540a288bd1e31037e00389e681a3034445e8e2281a3034473185310192380410c803d032238bc9b38e6081a349cc708407da36a36b48344007803e032411b800700fa3eb4708852f26f61b0479780551b5a3e5a065cff5107236ea03ec07d000e3c62053c8bd00fd001e00f807d000e2c0403f823725ce007c06488bd1c46369c7e9400780fa007c11b823b2aca4c8c11f835900020cd410d84ef000e07fc053853708a602a413981730536032c109879d257600b486a88eb13ca268429f8f99035e163c7f68b631079032e11d8ddd13a502a629b80890eca122431f8216814f0d6419a8001009208ec00480a7136e129c4c681b301da33fa053c359001200040249565264605ccab4823f09de08dc4d0858f0476279435188eb035e0a84167833f0e8a1c7c1118a1d015e497203ec01f04765594991821900fa01fc94c8173014e49cc00480010522235400340a7814e513c47340a780fa01fc00f83f904d60e74ab29323253205cc10c823b1f5a029c14982fb1bba274c03b40a79c223eac2918e731e7e01dc0808f97006a218c30f407d8432007c04880c900fa49cc0538b9d1d9e3bdc700886d1df1029e04880c9211e42c475090b3063200f432f875d0eb2202437187df09fa02a40ad92a320ea09f42ef40a381923bdca3790b0812314b429391de80fb007c0648fad1ce63cfc5208e1080f300cc9344075805e01da039ca931d91)) (q (ReplayFast.packedGroup 6 0x4fbc1d4821b047e35ec236823b005e01cc57695ad08064d842598cd680e70b641ee93b707c656f404d8b4a805f001c00f800f25564ce403985ad058e00bc7fb40e580d208dc018846d0436022c072801f2aca4c8c0b982e303ea153c00b8023049a487c1d5861b10ee0922078c4b307bd03960188069046e01e62838c8a806301a4045803100f1036e10b80290f5e09c203cc079047e13bc00380db001e16b4801905701ca3b6206dc23b003e55949918173066a036c9ca802d1aaa25b465789fb06c64cca06dc9d309c237bcad695c506c6364a03cc23b00f101f6444934f2a6a1c5203cc01f24ba02bc1679565264605cc171897f289e279c99d8f0500d500c6034821b059e022c00f8237047655949918173066a141c2888031037601e492e84df015e2d9c300897f166e513c5f4888717e6209c0ab806b8812270c4ea892713e621044f640318062007c11d9565264605cc4fd89ef04c24b4c20d84e112bd00c64fd823f09de14fc10d801f046e08ecab2932302e6001c139806b0062003c2d68e5310d2400a035c511042e1ebcabf80768063141c19a82110c361874657807d2b7a11d4018828d153e255c9d684cd07b100c600f8335049213dc12e82f519ce00c434e806a80fb141c05d8c410f720ff2034c0690a22141c00f823b2aca4c8c0b9833500fa0ce406d944f047e13bc00392e313ce47cc99d933281b708fc00f84ef0a0e144419a9565067208ec9918173000e036c97191f31bba4cca06dcddd01b60e1c20d895e81b7007c1d5846912bd01f610d80690a22141c00f823704765594991817308da036c0dd89ef075611a46ee895f21aa095c121807c81b7137c9c686d080d3007c19a80690d8a022c11d9565264605cc10d80db01ee00b42ba80f081ef17c407340f1847e13bc6ee8007066a00b49ca8571090e274c34d91f3166e482a06dc23f09de09cc580896d01b600b49db89be80d3007c11b9565264605cc2e781f71a1249745b38021043608c49a7801713de01a434d959281cf2d4c15340db81b6039ca3080f0811703dc00f93230f3a142c28c8513046e08ecab28173019209cc19a821b09be519c10b81bb1aea0f7c0458def082656b476a8fff093645f207bc513003e08dc28c93230f3a086c10b956509be06eca33850b02e60cd46f785eb0f5e09249df863c81cf001c00f8eb91c724104381910c81b7036c88740e186020bec1498dcc81b7007c0648e451b4e413206cc78b1d6d01b62c88de280771ff400fc437003e4b746b7803b00da08fc06d84ef11b6275435181af067e1d2437580d9137a16741b740d99ade00ec68a84371ade00ec06c40db8f464b8a06ccdcd0a6901f61ab89e080ab08fc277403b8076007c073807d01ee569414b80e107c61834ad887a901b603646b786110c2e1a6c259856f0d061234233864725e249ec239944b0f020e4c02a40f781ce038400f92dd2b62049403e81292b521ea411b80d91ade4b8c6b486110c2e03dc12d85f10ade11e49c993aa8253007c4f3801f01c20f8c3068d6f000e08fc42584ee824b01f443783e281cf2cdc21b40e1803e508a03ed42307b901563b5829f24561a6c153404180860a2a002ce8120063fec00780051c3e1c0c7e7821b1d023fec4d280410f063fe2020c5ad0a4600d493f402f807a0d640078cdd0eba1c3c60d8ff90a8a1822007c00f00ee015403e916b005e49cc20c9180805f14ec44887f7073a45749399181008200bc0028e511dae034c01a917f250e4d9c36c865d033245ec1eb916280fb45fc8a9852d1dae01f42d38d610eae49b4931802e80fb454c8b5807d1dae010c2968055007203846de845f24962b9c8ae90550a3635848b187530ebe55441f288ab27fa0f8c25a9293195226ea070c07d07ce01f48b591530a5a0e848ae8219212a15a476b803d173a358435c84010ea61d7caa8845f20a901f68a9802f0a5a45ac72887bb0eba1b8c03e40559dae45ac03b917f014a00e41fc927522a608642908539212a46040478baf16d245ec4328e50808314ac8bf40399dae00e40028e5122d6010480081d722fd01060208039000a394401a80c90432425446b946e808300e400283f9220214ec728916b025201dc8ba87f7073a457402a86d3005d00ee00f89e68073454c8b580c9008241540708e51007245e4800917f25121d74371803a81c3003c00f8d6f2202010402187a90476039a020d17f008239443b980768083454c296916b0f761d74371806d00821e0c84a807da50e3b5a020d1531ca203248ae805529bd00ee76b9287005f086484a4011894a5454576400fa2d63b5c800917f001e00140eb8e50801f0ac48004009852e06541d24001801e477c00490230b4e22f403e80011f55003e00780030076169c183400f80123c640048239007600442d3800f0002160c3ea92252956156c8088dad1fa5003e0048003001e388c01a803b0b4e00ba01dc009204a14a42d380030472003c01d8e612a0a2b2c020870680fb000c38895b680832b1c03e400f86b6003a008c5290495003e00482390006169c007803d002222f4812802f8d7213e4a4e4011917a408a007c5a700fe038c007902323be1d1cadb85670e1246fc93683d723b2361c002400f801e14a401d95050e121c1c93692250ab6157427c853f0b024cbc834400fa04a148c00787d5244a) (ReplayFast.packedGroup 6 0x257207dd2bd01f5073634681cc834317b40d041d18d161ad2041c00101150206284808280e317ec040401580e200520e7c46b07ed0736345835483971a9421e4097893e025a0e4c2cf122902d605680b48107146404141c789263622053c86b014d07060028ff6837f0e849e941bb8d3606e6090808a83672b7c64c843283574f4c07b41a99f1a3c7c19582c2834b030437e4179aaee05e207cc9590df9001e00380f883470cd40f5404f866a013a0d0c3350cdd06760038aae8333001c2574197866a213a0c8c0070815061e00383fe801b0cd40064083866a020a0bcc3350aad05de19a92e482e70cd434a416b800e132a0b4c3351a81058600383d282b30cd45134157800e26ea0a9c00710c9053619a8ad482930cd46164145866a214a099c33510b104be00386ba82530cd42174125800e486a08ac3350c5503de003939881e3001c69240e1866a268a06fc33519f5037619a8cf681b30cd467540c9866a56d205dc335275102e619a8c40816f001c97640af866a330a04cc3351979022e0038240810b001c0df4069800e227a030c007112d0156003888a80a3001c44d403b800e2262016c335005900e600388a0805f001c4524027800e221200fc007114d00464518007800e27bc4fd8011003e2e6c0d984cf004e00e45d883dd0ae600ba01cc0110076009c01c847500a20b943898469047e13bc4d988e713c21a8c509880f079d0146013803b14b900e64fd8365004e004401d801f26464afc6bc83d7281a00e452e801d8c0a007201cc01f03390046008803b047602242538076805f007c0f84011802208ec01d821f0df9004600f932300a2009a003c055289e009c167823b13de018400888e3000e2b044bd8085096a2bfc585868f005e298a003c01100c227bc0dd802704760b3c003801f047e08dc934925d145602bc3578b3712fe2fa478288ad084611a425280392ae255b43a4874d0e8a1bac3a1871f00d216b40458099121e242c69b890c81331e5c57c81130791022e01c9571004e0b3c003897712e6233c4ba893b081a1fe49958223254e3bf2034c027059e27bc0088237003e4974057897f1e0a22b459b8469007255c4ab6874d0e86249c18a847d13d900e6013823b059e241455d8abd144a04bc4b2401193de181c008803900c22bc201cc8dd004e0b3c3578b371a3611a44fb8797125100460308af100c2181c01382cf11ba2bac411862f0e9a01a401c8a5700221f0c2ed89f680d31be457588dd035e08ec33f8929080613d2030c9ef1ab6131499d8aa9176611a4354802704760b3c38b88dd156e27dc57586a30d1e1bbc19d8a5702222a84acc8a8f0c76179a028d2bb039e32ba01dc027005f00bc1194027847601a401d801f046e5594013806100a2116c0d092e680a300ec01381a101160f7402880270132007c0d9882b17f20b24af193788133009c21540518076009c04c8050811700ec10d4051817201440d0927a8077009c04c806100d200ec04580b90855022e0308099004e01a401d801f043208dc028808b275a0f741b2842b105602a456c89b2811710ac00f81b310560b242a680de8077007c11b956508ba245422d803b011602dc05d83dd0a9a20aa05dc01f0076145411b932300a2109c05b83dd07be1b7c2668dcd094502de28a801f28ce54ec69a83d70751022e01d81cd046e014405d80b90b960d9c663802302d201ae1b1927a804f009c034c05113f500e600f80dc804f009c04c806100a2007cab29323005e00e41f183a908da05cc04584cd2a2e54ba01cc039005f0864017403980c2007c9919565004e0264028803907564a84236830102e603c201cc365003e09cc064839d016e4b2401c806b00d23b0c84392a91fe101a603480068073007c9918051000e0384a978039220641e40398eb70bca1a1a05bc01f046e4c8c028818d016e036410d81c901c23404078d52f011502e600f8b9a804f0264030802701ee20b405c803b01e103de01380bb00a2007c4df8b9b24f60d8c19a82e10bd6189468a839d175903c69f78bad0be23452013c05113f6007c11b9565241620b401d8b67022a1da41d4824304b20d9467392c906ae241c5688ae1153a25ac56d8a291a4e044c013873c817308dc12d409980c202646ee801f047e02e423a8d992aca4c8c22e803b122a116c3028dc1084e2c3c26b83a90bd217b494c93ef043635eca9d80f081731a9433d845c8133377408e842a80c327bc028c061289e143ca2780612526007c92e80b9016e01449718d6903ba182a028cb3708d225fca279293047e13bc04c8ab711ba1a8c0284099a89e08fc2778061003e086492e80b7264603dc9498007267622b42338301013247ca07bc01f24d103662e781f30da1022e00f80d880d7007c06491451c8a3fcc35e911880c301ac0dd801f0d5e2fa411b925d00c2173c0fe802f08c501ae11d808b289e25fc00f925d25c6279c057933b1e0a22b403540e5918e2a8c2a8408b8c0a007cab282ca80bf0c9402f4087803e021a03cd10311263ada039c0731c3e01e41fc929901161cd427740799ca6003c7248e4b00e601e470f408b9c96003c2d68e5280f337f401e85ab0ad208647154073801e392c72985ad060e37f2034c5ad00a900c62568134805f007cab2932302e609cc11b808b00d200c40728079003e08dc160846d066a))) (q (q (ReplayFast.packedGroup 6 0x21347f48545170615643b687c7076e1d7c00587aa812b0254761852f0f1d02562d6810b1a79024e161804500a610648988fed225a33148898d490a8a40145b1402b811a00ac029c3a3010d00ae0468093224a011401591c907121c8402d862527e257ac0294093811a44bc8e49119228a3fcc055904d1c0614a43c2864c811b38f403980931c82025471c8e45058601246fd8e430a4616b46c387d30fba48b4387808d1c8e3524718942b03b6025a046ce45012639042d68d870fba1c3c5dc8e1d015a38c43e5808c812f023470e4093858601cc04a8e39012e14dc02483731c7611447188e431bf639140498e1d04f6088204bc2c3012a38e402480a3015e09cc9188096815f028c70e8dfb012a38e472282211c760f5c07140a380e6025471c8e450126390a04ace4506b2025410c88b0812b37ec71c803d1c5215a472185ab1c79024e0ca889107ae38ec69e87d3245a0b0c0568e310126023610c8e2880f721840454035806a01bc994404d80660eb2025c40d0df6060a00dc01b1bba006c014804d0d4a029402588bf1b9e552414c82e3195a0ea40b0886b0706028c233801b005201346e781d113f50136014867313ce13044f7404b8036377400d80291b9e19cc6ec86350c6e1c4c34080a50322086c8ff83c7031d006e0268713009600a45f18bb5009a0e746e78dcd07f2006c62c834108ee1a944a283630dea21fc489404d809600a45f18bb508ee26cc0258029003631643f285ff1b9e037c4e58be3176a11dc02b80892c3627ea00dc0291b9e4a5c00d80292c36012c5f187c11769006e04580290096373c6e68be3176a0ba423b8635128a006c1ce83630251006e014804b1b9e37345f18bb50ce60644045821d006611dc06f86350c76552435283a9009a01ec34488c3018a493400d95e1015d0136025802917c62ed423b89451b9e3734044808b00660ba4aa4808d01460b340ac819b02d60132046c04b0052373c6e68be3176a00cc1d484770112037c4e5863b0c921e0c4d98c5f14c221cc04a803d1ac21d74371808d00e6384c0ea409590e639d473c87fb15363aca046c0d328de040403b827d1e69012e014804b18b21f94433808918b226a4043851d14c20ad437e832d1c123d5c7ac8f270e0639a2025c0291b9e219c31d80f8805302e4014808d0bde02543c686c7286a30a40ec804b03a6031c352867101be26cc986811909da240a05cc029011a025461489ee812b00a404685e90bda184430d80c90fb6072c949818d012a1ee43b14095819200a430886ab0096032c05c804b03b2031c0e9880b0c3603242f686110fb600a4046929301ee101c34d809508ea272c29f86ab0c9203641ec839d165a06a40d940d9880e1f141618fad1e323e7c1408c06819754ec10d40958c3600a494989ee80530234014848b0bda0254046802903b2012c40585e90bde186c23b82c30196022c22e82f90251032e06583e30c6e18e431d868d1bbe086a04ac80b0bd217b40dd8094819704141b540958052023424540298052012c40580b9011a17bc06386a50ce218ec04a821d10fe02be07b80ca812b202c0454029811a17b435280d90052184434d81a10c7602bc3dc8179012a089c9a740af8052036434d880b0bd217b404580c5049e31343b14029811a1a9433880d9009602342f686a501ba00a44f780af0c760e0c0bc887f118100a600c8029242205349a140dd8c720764405808d03a6031c352808501161ca424c404b8bda17bc0f086a5011a17b42f4801b0096011c0b9853f0172074c06386710c7210a421980dd02ea25e449494891ee10376046804b07c502e605c86112812186c04680dd0c4e0bca06ec0b9281202340bd40c9811a55da05cc08d2aee02342f686a50172472405581788173031c2f780b901121c6c043808d03a6037c4e58498817317b42f4808d0bde4da4660408d83ae02342f685e901ba05c409081eb0115023604680c7126502362f485ed01ba05c405c80f7005e037404680c903ca06e418581ed0bd217b40b880b90332069c4e281e91af603d44e741a785a6069a0ccc0b10652031c0cc80dd0b121ba4376871f0dca088c2a480d503fe078c0ae80f503d210e40888a8a83db17a42f68121133d07a617281e9105d03d62f485ef01ea4ac41728189068907960f288e683d7128494941e589822372064c0c90bde13044d540c98bde26ca046c5ef011a26cc26088dd08d249ac0e9846b011a11a425b84c101ba1a4c2f485ed0bde031c53495ad2566091c064826d0c85023604681b98bd217b406e817103710236063808d0f3224ca046c46924d602320aac57110a9023618580dd08d21b1c2f485ef0d26106c04689cf1a5e31f495d40dd8cd217bc063871b01120b0c334871b01ba4a4c35285630c06106c0aa84bb0bde031c06e80890d4a19a42f685630c021a6c5eb85e903d609d40f241eb8e364a4c53541558bde031c06e80890d4a19a438d92930ac6180c300869b17ae17a42f6815504ea106c0f2c2671ea50556ae985ef018e02240e98155135e3ec420689b081bb17b433486a50bde03742f780c7129a031c26095ac83b317bc063808883a7074c0ebc5ef018e1bf20e9cc230bfe031c0ec896903a6075c4c541d98bfe17bc61180c70622299c50581d79a4627da06ecbd70ac6168c10980dc83ab299c0e9c3050622) (ReplayFast.packedGroup 6 0x129caec400d8032003400b40198036006402c8021062a1a84aec8060801b26a44d980590042006c00c805d001a12d4af5405d8e9a1be418a84ab0a19016e00d88fb135226cc23b86af00b2006c46481c31a221d3446e86f92bd613a4252850d11ed016602c89b280af02cc2c686a303620c8c3a687450e961b9c3bd87e3107e0fbc2d7806f0a8a15f42bd8cab0abe18b43e383610ebe17e41bf40438b1636e2018c9b300c200dc01889a68083107c0cd93108063016419984010036016caf584a5006223745378a651252024c1e58d1114d21d243a681130dd61be44fb813508d6010a018c0590036010401888f3129229ec53b8167019a015a018c04100b601640d88401003600c447d81c3119223c447b930b079618bc3a688f50e860e12018c04100b657ac25280590d460ccc00d803112a22a0c09f84a706a500c602080590061016e02c801b11de295c4a189f30082296c4238a5e80b32c6c0684057880200c44a48a5b14ee29c442083cb022629d2018c4010062211c48f40319296297c5398d11062a10841e587490e9a05fc53e86eb0df211ac018804381a655aa020cc35096a57ac52c4037806e4a4a01fcc590d2100de3f981bd05ce006c01b84b5098602241ed926b0c3604042e489a8807b47ec42f8628806f1e7c4f340098012021a019c15d043607fc08f40098012000e1d1803300fe0e8445e8003204640442a2803f1ae1000e1d1803300fe02443e0821907c6000c01b803d06ba1d5c7d680770dba3cfa019c06d037e002c01987c107420e8c1f18037252601041fe818d28020d1493d4041a5261a145c3927b00525522019c7c1074600cc3d481250682017410a8c0d014a010402183e307ba1424285815300b6016433a848f07aa0534a89884908ee36cc2ff89b3099a1f5c02b406d88ee008a02ec3a107461f0402e806d117a01fc580808b07c60f7401b84e31fea1c143af821b014e0f9482e85ad2312554482d40a797e6008a02ec7a906861f041d1805d17a208bc2b184671b66029a036cb0101160f8c1ee8037075e138c275807f1ff63f4c812901100060d743a987570ebe483436e806d2aa1028e9e98082812b0b5c235833c808b4c1420287448003000402240258002009203dc00100f5023e00081aa811b00040c3408b800213ba03ec00102d5014e0008156809b00044c94023800203da010c001129d00660008a86802f0004536400d80022a02005c0010115001605f80ef0019000600d823d002e3f44000862700021acc00b80330b66065c95b8023100900060058095002e00141f183dd00022314a7e8b43099a0214019848f072e0ea2005c095002e00141f183dd000213341e094fd0b2a3624005804d06a1002e000861b26ae10aa002c001002e025400284cd07ae0d8c1b28fd129fa165404281a300322d0c3da85fd07f20254a7e871d04360dec03e815505760b8c0054019812a005ca7e8595000a0d941eb800106c6068c07084cd0bd61d54005c0f300ed001604a801706c60d9446283df000a53f407085eb0eaa078400c4005812a005c1ef8363168603841fc800524e251c2002c09516860fe41ef88c5003100060298095002e0014010836306ca0d649bf80010b4e1cd41a881e1073a26cc2a581310016023c069802e80a7001404a801700420d8c38e94fd168603843aa8b30800b08f404a801700420d8c00280ab0047005c01992970c36028c1d54005812a005c94b802106c6001404682e902e2008c1318d7e8047025400b9297000a0234342802116d60e742c9859905d20fe49bf80011366014c15c844128e6008c63d8c75102616846504053802e02549bf8a0b000a26cc94b808d0cda0ba40108365003a154c50e4005812a005c019929700420fe41b182732a1e0e7438e94fd01c21ed417180530b2652bc10d821723fe348475783df0a3e3814057800f000a1e1c64c40af812a586c00b802106c60384a57937f132d02ae2f580e081470234174875503f2165a010c095002e0f8c25e83dd118a1ab4a7e927d00421ea47d9409783ba077c0f9802c804700840f78216803308e49d6821a802f27bc3599227012a1acc00c801700423f442d9859327564d0c98c802305ce02ba011c0950d6616cc2c98097003200849d5802308e6005c90f850b256a02ac084937f0d4e028a057c0950032008435985b30b264eac00b934326fe09343538661020102ae04a92970d660f5c93e92cd2689006604a937f0d4e006437e823d0181006639a80a504361acc04a85b30b2616546c48b4f06e24a5c9bf82d901560064024836915c6097c0b840aba43e142c06d821102d24f845a040a393aa236c49389eb13e6211c4f64097812a1acc935937f0d4e16cca8785950b2636240d2409593f6025449481b709e2279a04ac095047a279c0cb89fa812b056c11e86fd0127006c24e408f8b4e3aec7618acb1cfd023635693ba80a71ab41719282808b21fc04540259976022a005c00b004a44348878fe700fe0b1c75c4025801601fc8878eb9008a051c01240458a464432015c1330175009610c90f520f615a404792630fa648b4104942b05d642e420882c2801702340ca808d00a6024c015808d001600947f59123058e3af2012c351008a009404a80f6804b021c3908b030049025631293f118f1002e2b380950bee3fc429191c9075e)) (q (ReplayFast.packedGroup 6 0xc5401781af011600644e281110052009ca8b8c430a1a2852014ca1d1a221d34017808b213e273c3d0805f03fe02c405980091232281200cca1d007e24cc68887450e3e00bc0458019139e04f42108a0a8033009c001c25716ce064c17d4001807e006c012808b000600bc55889970002145c3a487450e621c7c013840f27ae086c0a7824304ae1a340ee8053138a078c159400182964e54a5782cf241654f440080970001000e014802313de27ec00180190835000e045802913de00bc00782af0b5a000c76c80d300e500a6045803f004a06bc98587490f3627ec00d802b143a27bc5058029009600d405183bb14260dd49c28a14805300bc045803f106e20ec0d7930b0e961f8c014402b8036009420d89ef011600fc0d7930b0e961f8c01a8a1d005e20ec41b802980422812013c1ff04164a34004402591ce00dc045801b11d61a7c013803f11ba0094aec88ad118e00a4472800711c100a60458027096a30d442d88de804b00fc00d88eb062a0392010c0570089007610c809d18a9006623a8041077e0e041d280810f220d940154009801600dc4cf40079a221d3437c8315095a1432002c0070f82001c23a8007005211dc00484a5000a3774266802d008e008407680310032009448886b116f9006600c801c808f086c0028ddd099a09343d782950bd617c430b861107e212a42b181c7039a19049a7850123fe2f1c0428336805b001c23b80051bba1334252804724e602b40ef838f2a4637341f884a307822df4358801c8053002400282e7049a064400280a5000e002c10d8477045208ac00d847505c61c542668491066d00260028469098600a4004800501fa03fc014800b017a147c23484c3005a086c1068099009900b60148007097a05b40b7800503be02b4939821901fa03fc00580bd08ea34546e6951d00fa174c032814502ee2f1c0a483c5005900a6afb8004803b00fc04589d3005e1a8c49987b7139d001e00389ee80130b8c0264007800e001417182cf006e11a401f84730116045c351832f11b5001e02e803700164f4c004800713d5002601b800b09ca139c00292e30c0a201c00487af05e201244f384b527e60f72004c0fd01fe130c25c8177009e0f341068114800f006c4f9805d006e002c9e98469007e001c0368926800f022c18a879700a243e2002c00500ba0024002800d011205bc003851f0b76115c0918461007e284c505808b012a239a003c0890912001c002800d033600a40ce8235045a08a410d80b5008e49cc056940d003a0724030402987e60942004c00707c627ec02e8004800f0014335839d0fee141c003800901124f441ef81b7196a16ea004c005073a27ba003c005073a19ac04484c313dd00160448063000a08d430a802908ee18741748469007e0b3c004821b10fe08ac1058483059a0434033400580c6186c01480090016086c0da807900f601242a68007152e192c39684c906c6001203dc02900060ea203cc4770051018e014800300c60ea2033c08b0dde239a031c029001200342a6821b004240140548477011d00a6044802927b615849e880eb01d21d442618b34803b00741744029810e002400680630052327426d821b0ce627cc033807322a2003c4f3835d07c21d742bb809b0e1e054460d8001055a3f3a033c9f300ce0c4c1f0803f0aee026c0a840298012003430d80290e9e00fc4f98d6906261092031c06d13dd0026023940d0012018c044810701d21d44036c4c313cd019e4f98313061a2a849ac803e80c74a640bd800980121c02030c15b023a1cec0af8c9100f241e202ec47308ee4c943578037003601841ca839911061444289807b00ba191a030c24d00ce018c0db885117d1017661a89e680b72464503405980ae54b2028c103004d012e1fd8082808b16349094043822611ac096403f93ae00fc45689e0807f00fc4e4801b13ca18c446c8051011624944e9813d13c2010c20089d513b2276c1e58c35187a277402589de8087022c02888d9007e272400d89e5124a274c4f086af027a18c434f8325035a276c2568c3d16e6175c2ec87b30c661bcc37b87a50fc6275423b84e9080a020c4ef85b1043a010c242403f801632ec4f0803f124a2a8c4eb403f93be006c4f2862f01161a7c4ed805111b206b409f893f001a00fc20089d513b211dc1e595cb13ba06240c5811308d634dc20686cd0f3a03ec6d780ce807f277c04580510036279446c81ad0d3e18bc4ed813f127e00344ea84770106572c105818906020bec14792a0806b0e040514031811202b4073896c80430a847ef800c80331ac497f803e802f0c5419187ed038a0114688400d9366003401b89a6801b26a44d9801713561d343738061001a00c402d81b108ee1a5c00c818501ae049c7d34019803226cc00b89ab135257ac25286af08ee13a4030800d00621d343a186e70e8a1a8c02d805903620c8c00d802112a2206440d894b006a10e498f80b101660ebc49c83fb128d00d60d881810282050c457803501ad00864d989ab13521abc23b84e90d2e006c0108a83062a01da010c0191366005c4d495eb094a1d3437c87490dd61d1402d806103620c8c09f84390256058a00cc9b31352005c4d586af08ee13a43a687430e921e6c02d805906660b3c16a885728260b440cf8a3704ca28e200bc00d0d46018402c83330036) (q (ReplayFast.packedGroup 5 0x327c03593be8027006c0ad8003000e022c00888d3141603c40118025016e00041948013187a1bcc21c810d0226107c50940138116163c0ad80b7061e2a944e788430032271450a8111087e18bc08f87ad0fe90046045869f02b6009400180b7000e000400d883b002200242c780b1002e00540108a150c5e007c4e78013154a210c4e28111064e05f40198a13014a1ac46284013811602dc41d862f003e02c441b8b55013e028400980290de60592014c0b10b1e0ca438f87a508724a34242810f0ada0e2a00fc0b1003d0086058883b016e022c00c89cf213e007e1878013061e02c42c7869f00de007c391873d0ffe030c112880d0401007e37c8810803302c4045858f02b602dca8b81ff004e047c39181110df227145058843154a30f200ac0b1000620dc41d815b004a02dc045813f027204ec09e8a15139e0fc4a8b80270e461c7c37387e101aa035ca0180a102ba01bc00a86b700ee1d7438292a3063256dc0e0401782b6234a008c2350001002e00189fa800f27bc001c03700030004357800316364c4c4f34003802200fc00d80250116002c00384a713a6082c0018017126e271c7cc811107da016a00bc0070036129c4e9800b0416000c0088025007e06bc0458315102e205449082d52ada36fc495840100b1001e00f800b00220004012803f003600640038927011606bc985874b0fc61d343a187490f361d1435786a3064611dcaf584e9094a24b4498862f083a1fb42028017080224ac1fd83cb075e12044974017811601142d8892b0cfa0f2c263892e800f009400d803f0002004400f8019011606bc985800b0d5e001c23b95eb09d21294014801707f60f2c1d7839b141228442359166802f06bc0458021108e223c00b40218e961f8c0458835106600845014029811606bc985874d0df21d2437584010052280c4238a00805306bc1fd83cb075e0e6c5048a11026a034c0214007804a006c01f80010022007c00c808b035e4c2c0058029011a27ac61a800713d900a601f8029186a0fec1d7839b13d900a63a587e3007e022c4128829004227a200cc93713e6022c0d7930b0e9a1be43578477003257aa00fc01b13fe00fc01281af003e24a4045930b0e9a1be400580290a1a20444fc8cbb139900a600d88d0803f00fc00f83151251007e00d89fe803313a4252850d143100460008011115a01a2008c00b004a00fc00d801f00aa00e42108007027a004465d803a8003006c0128001143a00fc4998d110e9a1be418a8019001a4d341778a150052022403a40298e8a1c7c3a4872f005e022c0138db504860a242ed8a0a8033287401f89331a221d1438f874d0df2) (ReplayFast.packedGroup 3 0x116004434f800b004a000c0038001003600bc49981b52bee1ac411a874f08c2003400482cf138a0ca42c7811100e2003c0a5801d26b212944fd8579000a315410d8a15141604bc01e80270bb60eac17f872306ea1a343bd8c31039e116450284551425003e04580090b1e2714006883710761a7c4e7909f0c260c3412293bd001e284c23a811b219a40ec2bd857d03ce32aa002c1b5255e001462a40118036000c50e400b8006006c50e8003005e002c00180070002006c0088023046a002400a80b1002500560ad8137027e04f450a89cf0776191417f93950b3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31818 : (runProg 6 (evenMask 217) (s31818,get4 s31818 0) p31818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6421 := (m.poolC false [24, 39] [30] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [40, 43] [30] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h36 h38 h48 h70 h76 h84 h86 h88 h94 h104 h106 h116 h118 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31818 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,(R (R Z7245 u94 94) u116 116),(R u1 Z3 1)⟩,⟨Z1038,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1038,Z1038⟩,⟨Z2040,(R Z6100 u70 70),Z2040,Z2040⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6724 u70 70) u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4718 u48 48),(R Z7427 u104 104),(R Z189 u76 76)⟩,⟨Z1299,Z5578,Z1299,Z1299⟩,⟨Z2316,(R Z6222 u116 116),Z2316,Z2316⟩,⟨(R u127 Z3248 127),(R (R Z6906 u70 70) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4987 u48 48) u76 76),(R (R Z7640 u94 94) u116 116),(R Z506 u76 76)⟩,⟨(R Z1497 u94 94),(R Z5774 u36 36),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2521 49),Z6454,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3465,(R Z7026 u70 70),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5161 u38 38) u48 48),(R (R Z7731 u94 94) u116 116),(R u15 Z732 15)⟩,⟨Z1796,(R Z5958 u10 10),Z1796,Z1796⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6618 u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3690,(R (R Z7127 u10 10) u94 94),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4194 u20 20) u84 84),(R Z7274 u104 104),(R u65 Z24 65)⟩,⟨Z1142,Z5420,Z1142,Z1142⟩,⟨Z2122,(R (R Z6143 u10 10) u104 104),Z2122,Z2122⟩,⟨(R u124 (R Z3119 u116 116) 124),Z6754,(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨Z258,(R (R (R Z4777 u20 20) u84 84) u106 106),Z7453,Z258⟩,⟨(R Z1336 u94 94),(R (R Z5663 u36 36) u38 38),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2345,Z6264,Z2345,Z2345⟩,⟨(R u63 Z3268 63),(R (R Z6939 u70 70) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5060 u20 20) u84 84),Z7663,(R u79 Z557 79)⟩,⟨Z1553,(R (R Z5799 u38 38) u106 106),Z1553,Z1553⟩,⟨Z2541,(R (R Z6507 u94 94) u104 104),Z2541,Z2541⟩,⟨Z3540,(R (R Z7050 u10 10) u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5221 u20 20) u84 84),Z7759,(R u79 Z754 79)⟩,⟨Z1853,(R Z6019 u116 116),Z1853,Z1853⟩,⟨(R u127 Z2850 127),(R (R Z6644 u104 104) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3729,(R Z7147 u10 10),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4388 u38 38),Z7333,(R u65 Z63 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5528 u48 48),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2159 u10 10),(R (R Z6164 u10 10) u118 118),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u127 Z3164 127),Z6825,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4886 u106 106),(R Z7575 u116 116),(R u79 Z343 79)⟩,⟨Z1376,(R Z5716 u36 36),Z1376,Z1376⟩,⟨Z2388,Z6320,Z2388,Z2388⟩,⟨Z3322,(R Z6977 u70 70),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z631 15),Z5104,(R Z7683 u118 118),(R u15 Z631 15)⟩,⟨(R u88 Z1649 88),Z5823,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2595 49),Z6539,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3604,(R (R Z7079 u10 10) u116 116),Z3604,Z3604⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5240 u20 20) u84 84) u106 106),(R (R Z7801 u104 104) u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1905,(R Z6042 u70 70),Z1905,Z1905⟩,⟨(R u113 Z2940 113),Z6672,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3769,(R (R Z7167 u10 10) u116 116),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4600 u38 38),Z7365,(R u65 Z126 65)⟩,⟨Z1273,(R (R Z5547 u36 36) u48 48),Z1273,Z1273⟩,⟨Z2237,Z6199,Z2237,Z2237⟩,⟨Z3196,(R (R Z6867 u104 104) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R Z7605 u104 104),(R u1 Z420 1)⟩,⟨Z1421,(R Z5749 u48 48),Z1421,Z1421⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6412,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3378,(R (R Z6999 u70 70) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z691,Z5135,(R Z7707 u94 94),Z691⟩,⟨(R Z1737 u38 38),Z5854,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R (R Z2672 u20 20) u36 36) u60 60),Z6572,(R (R (R Z2672 u20 20) u36 36) u60 60),(R (R (R Z2672 u20 20) u36 36) u60 60)⟩,⟨Z3644,(R Z7109 u10 10),Z3644,Z3644⟩⟩,⟨⟨(R Z914 u84 84),(R (R (R Z5264 u20 20) u48 48) u84 84),(R (R Z7831 u104 104) u116 116),(R Z914 u84 84)⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R Z6076 u70 70) u104 104),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R Z2988 u60 60),Z6699,(R Z2988 u60 60),(R Z2988 u60 60)⟩,⟨Z3826,(R Z7220 u104 104),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R Z7254 u116 116),(R u1 Z7 1)⟩,⟨(R Z1048 u22 22),(R (R (R Z5293 u20 20) u84 84) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R Z6108 u10 10),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z3057 127),(R Z6735 u10 10),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4747 u48 48) u76 76),(R Z7432 u118 118),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1311 u10 10),Z5587,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2327,(R Z6227 u118 118),Z2327,Z2327⟩,⟨(R u127 Z3252 127),(R (R Z6914 u70 70) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5013 u36 36) u76 76),(R Z7645 u104 104),(R Z510 u106 106)⟩,⟨Z1504,(R Z5780 u36 36),Z1504,Z1504⟩,⟨(R u113 Z2526 113),Z6474,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3491,(R (R Z7035 u70 70) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z742 79),Z5169,(R Z7738 u116 116),(R u79 Z742 79)⟩,⟨Z1800,Z5970,Z1800,Z1800⟩,⟨Z2806,(R Z6624 u118 118),Z2806,Z2806⟩,⟨Z3696,(R Z7131 u10 10),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4215 u20 20) u36 36) u84 84),Z7283,(R u65 Z28 65)⟩,⟨(R u88 Z1158 88),(R Z5460 u48 48),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2134 u106 106),(R Z6148 u10 10),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 (R Z3123 u116 116) 124),Z6781,(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4815,(R Z7466 u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨Z1341,(R (R Z5676 u38 38) u48 48),Z1341,Z1341⟩,⟨Z2355,Z6280,Z2355,Z2355⟩,⟨(R u127 Z3293 127),(R (R Z6960 u70 70) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z585,(R (R (R Z5064 u20 20) u38 38) u84 84),(R Z7668 u104 104),Z585⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5804 u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6514 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3559,(R Z7056 u10 10),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5225 u20 20) u36 36) u84 84),(R Z7767 u116 116),(R u15 Z760 15)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6024 u118 118),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2860,(R Z6650 u104 104),Z2860,Z2860⟩,⟨Z3738,(R (R Z7154 u10 10) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4419,Z7338,(R u65 Z70 65)⟩,⟨Z1241,Z5534,Z1241,Z1241⟩,⟨Z2203,Z6170,Z2203,Z2203⟩,⟨Z3177,(R Z6829 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z353,(R Z4907 u76 76),(R Z7583 u94 94),Z353⟩,⟨Z1390,(R (R Z5721 u38 38) u48 48),Z1390,Z1390⟩,⟨(R Z2395 u106 106),Z6330,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3326,(R (R Z6982 u70 70) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z646 79),(R Z5108 u106 106),(R Z7687 u118 118),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5829,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2609 49),Z6546,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3616,(R Z7097 u10 10),Z3616,Z3616⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5247 u20 20) u84 84),Z7811,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1912,(R Z6052 u70 70),Z1912,Z1912⟩,⟨(R u113 Z2952 113),(R Z6679 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3794,(R (R Z7171 u10 10) u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4617 u38 38),(R (R Z7381 u104 104) u118 118),(R u65 Z130 65)⟩,⟨Z1282,(R Z5553 u38 38),Z1282,Z1282⟩,⟨Z2242,Z6204,Z2242,Z2242⟩,⟨Z3209,(R (R Z6888 u10 10) u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4934 u20 20) u76 76) u84 84),(R (R Z7615 u104 104) u116 116),(R u65 Z434 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5755 u36 36) u38 38),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2501 u104 104),Z6428,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3432,(R (R Z7007 u70 70) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R Z696 u10 10),(R Z5141 u106 106),(R (R Z7714 u94 94) u104 104),(R Z696 u10 10)⟩,⟨Z1757,(R Z5863 u48 48),Z1757,Z1757⟩,⟨(R u49 Z2707 49),Z6588,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3651,(R Z7114 u10 10),Z3651,Z3651⟩⟩,⟨⟨Z936,(R (R (R Z5269 u20 20) u36 36) u84 84),(R (R Z7846 u116 116) u118 118),Z936⟩,⟨Z1989,(R Z6082 u70 70),Z1989,Z1989⟩,⟨(R u124 Z2992 124),(R (R Z6704 u116 116) u118 118),(R u124 Z2992 124),(R u124 Z2992 124)⟩,⟨Z3843,Z7229,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4084 u36 36) u76 76),(R Z7258 u104 104),(R u1 Z14 1)⟩,⟨(R u86 Z1057 86),(R (R Z5298 u20 20) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2096,(R Z6120 u10 10),Z2096,Z2096⟩,⟨(R u124 Z3100 124),(R (R Z6741 u10 10) u104 104),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u1 Z201 1),Z4762,(R Z7439 u94 94),(R u1 Z201 1)⟩,⟨Z1322,(R Z5611 u36 36),Z1322,Z1322⟩,⟨Z2331,Z6232,Z2331,Z2331⟩,⟨(R u127 Z3256 127),(R Z6924 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5020 u36 36) u76 76),Z7652,(R u15 Z518 15)⟩,⟨Z1512,(R (R Z5789 u38 38) u106 106),Z1512,Z1512⟩,⟨(R u113 Z2530 113),(R Z6488 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3498,(R Z7041 u10 10),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z746 79),(R Z5179 u48 48),(R Z7748 u104 104),(R u79 Z746 79)⟩,⟨Z1811,Z5996,Z1811,Z1811⟩,⟨(R u63 Z2826 63),(R Z6631 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3703,(R (R Z7135 u10 10) u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4225 u20 20) u84 84) u106 106),(R Z7292 u118 118),(R u65 Z34 65)⟩,⟨Z1168,Z5510,Z1168,Z1168⟩,⟨Z2139,(R Z6152 u10 10),Z2139,Z2139⟩,⟨(R u63 Z3128 63),Z6806,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4869 u38 38) u106 106),(R (R Z7472 u104 104) u118 118),(R u15 Z308 15)⟩,⟨Z1356,(R Z5694 u48 48),Z1356,Z1356⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6286 u118 118),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z6968 u70 70) u116 116),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R Z589 u10 10),(R (R Z5068 u20 20) u84 84),(R Z7672 u104 104),(R Z589 u10 10)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5811 u38 38) u48 48),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z6524 u94 94) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3575,(R Z7063 u10 10),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5230 u20 20) u84 84),(R Z7778 u104 104),(R u15 Z766 15)⟩,⟨Z1885,(R (R Z6030 u10 10) u70 70),Z1885,Z1885⟩,⟨(R Z2884 u24 24),Z6654,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3745,(R Z7158 u10 10),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4532,(R (R Z7346 u94 94) u104 104),(R u1 Z90 1)⟩,⟨Z1257,(R Z5538 u48 48),Z1257,Z1257⟩,⟨Z2217,Z6184,Z2217,Z2217⟩,⟨Z3185,(R (R Z6836 u94 94) u116 116),Z3185,Z3185⟩⟩,⟨⟨Z364,(R (R Z4917 u48 48) u76 76),(R Z7590 u104 104),Z364⟩,⟨Z1395,(R Z5728 u48 48),Z1395,Z1395⟩,⟨(R Z2399 u106 106),(R Z6342 u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3352,(R (R Z6986 u70 70) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z657 79),Z5114,(R Z7693 u94 94),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5838 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6559 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3620,(R Z7101 u10 10),Z3620,Z3620⟩⟩,⟨⟨Z864,(R (R Z5255 u20 20) u84 84),(R Z7822 u104 104),Z864⟩,⟨Z1920,(R Z6062 u70 70),Z1920,Z1920⟩,⟨(R u113 Z2958 113),(R Z6684 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3800,Z7179,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z152,(R Z4636 u48 48),Z7413,Z152⟩,⟨Z1287,(R Z5559 u106 106),Z1287,Z1287⟩,⟨Z2273,(R Z6208 u104 104),Z2273,Z2273⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z6893 u10 10) u70 70),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4971 u76 76),(R Z7631 u116 116),(R u65 Z446 65)⟩,⟨Z1471,(R (R Z5760 u36 36) u38 38),Z1471,Z1471⟩,⟨(R Z2505 u104 104),(R Z6440 u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3439,(R (R Z7017 u70 70) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5148 u36 36) u38 38),(R (R Z7720 u94 94) u116 116),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1762 u106 106),Z5914,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2739 113),(R Z6596 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3666,(R (R Z7118 u10 10) u94 94),Z3666,Z3666⟩⟩,⟨⟨Z961,(R (R (R Z5274 u20 20) u36 36) u84 84),Z961,Z961⟩,⟨Z2015,(R (R Z6090 u70 70) u116 116),Z2015,Z2015⟩,⟨(R u124 Z3006 124),(R Z6710 u118 118),(R u124 Z3006 124),(R u124 Z3006 124)⟩,⟨Z3849,(R Z7235 u116 116),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4133,(R Z7265 u104 104),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z5306 u20 20) u84 84),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2107,(R Z6130 u10 10),Z2107,Z2107⟩,⟨(R u124 Z3110 124),(R Z6747 u10 10),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4772 u20 20) u84 84),Z7445,(R u65 Z238 65)⟩,⟨Z1329,(R Z5656 u106 106),Z1329,Z1329⟩,⟨Z2341,(R Z6250 u94 94),Z2341,Z2341⟩,⟨(R u127 Z3260 127),(R Z6933 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5047 u48 48) u76 76),(R Z7658 u118 118),(R u79 Z550 79)⟩,⟨(R Z1521 u22 22),(R Z5795 u38 38),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2534 113),(R Z6496 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3522,(R (R Z7046 u10 10) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z750 79),Z5191,(R (R Z7752 u104 104) u118 118),(R u79 Z750 79)⟩,⟨Z1815,(R Z6003 u104 104),Z1815,Z1815⟩,⟨(R u127 Z2841 127),(R Z6639 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3718,(R Z7140 u10 10),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4238 u20 20) u48 48) u84 84),Z7320,(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5516,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2147,(R (R Z6159 u10 10) u116 116),Z2147,Z2147⟩,⟨(R u127 Z3153 127),Z6819,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4877,Z7568,(R u79 Z331 79)⟩,⟨Z1369,(R (R Z5710 u36 36) u106 106),Z1369,Z1369⟩,⟨Z2378,Z6302,Z2378,Z2378⟩,⟨Z3318,(R Z6972 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z619 15),Z5088,(R Z7679 u116 116),(R u15 Z619 15)⟩,⟨(R Z1627 u24 24),(R Z5818 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2576 113),(R Z6531 u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3587,(R (R Z7071 u10 10) u94 94),Z3587,Z3587⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5235 u20 20) u84 84),(R Z7788 u116 116),(R u79 Z792 79)⟩,⟨(R Z1896 u38 38),(R Z6035 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2921 49),(R Z6664 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3756,(R Z7162 u10 10),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4570 u36 36),(R Z7355 u104 104),(R u65 Z115 65)⟩,⟨Z1264,(R Z5543 u36 36),Z1264,Z1264⟩,⟨Z2229,(R Z6192 u94 94),Z2229,Z2229⟩,⟨Z3191,(R Z6856 u104 104),Z3191,Z3191⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4926 u20 20) u76 76) u84 84),(R Z7595 u118 118),(R u88 Z385 88)⟩,⟨(R (R Z1416 u20 20) u60 60),Z5738,(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6404,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3372,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3372,Z3372⟩⟩,⟨⟨Z669,(R Z5128 u36 36),(R (R Z7698 u94 94) u104 104),Z669⟩,⟨Z1712,(R (R Z5847 u48 48) u106 106),Z1712,Z1712⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z6564 u118 118),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3637,(R (R Z7105 u10 10) u118 118),Z3637,Z3637⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5260 u20 20) u84 84),(R (R Z7827 u104 104) u116 116),(R Z888 u20 20)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6070 u70 70),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2982,(R Z6691 u116 116),Z2982,Z2982⟩,⟨Z3814,Z7190,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4678 u48 48),(R Z7423 u94 94),(R (R Z167 u20 20) u36 36)⟩,⟨Z1292,(R (R Z5568 u48 48) u106 106),Z1292,Z1292⟩,⟨(R (R Z2290 u76 76) u106 106),Z6215,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3237 63),(R (R (R Z6898 u10 10) u70 70) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4975 u48 48) u76 76),(R (R Z7636 u94 94) u104 104),(R u65 Z452 65)⟩,⟨Z1493,(R (R Z5768 u36 36) u106 106),Z1493,Z1493⟩,⟨(R u49 Z2514 49),Z6446,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,(R (R Z7021 u70 70) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5153 u36 36) u48 48),(R Z7726 u94 94),(R u15 Z726 15)⟩,⟨(R Z1786 u36 36),Z5951,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2750 u118 118),(R Z6604 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3684,(R (R Z7123 u10 10) u94 94),Z3684,Z3684⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5280 u20 20) u38 38) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2025 u104 104),(R (R Z6095 u70 70) u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3030 63),(R Z6714 u70 70),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3868,(R Z7239 u94 94),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R (R Z7246 u94 94) u118 118),(R u1 Z4 1)⟩,⟨(R Z1044 u22 22),(R (R Z5287 u20 20) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R Z6103 u10 10),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6729 u70 70) u118 118),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4733 u76 76),Z7429,(R Z190 u84 84)⟩,⟨Z1301,Z5580,Z1301,Z1301⟩,⟨Z2318,(R Z6223 u116 116),Z2318,Z2318⟩,⟨(R u127 Z3249 127),(R Z6907 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4998 u48 48) u76 76),(R (R Z7641 u94 94) u118 118),(R (R Z507 u76 76) u106 106)⟩,⟨Z1499,(R (R Z5775 u36 36) u48 48),Z1499,Z1499⟩,⟨(R u49 Z2522 49),Z6462,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3467,(R (R Z7028 u70 70) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z734 15),(R Z5164 u38 38),(R (R Z7732 u94 94) u118 118),(R u15 Z734 15)⟩,⟨Z1797,(R Z5960 u10 10),Z1797,Z1797⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6619 u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3691,(R Z7128 u10 10),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4212 u20 20) u84 84),(R (R Z7275 u104 104) u116 116),(R u65 Z25 65)⟩,⟨(R Z1153 u24 24),Z5430,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2130 u106 106),(R (R Z6144 u10 10) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 Z3120 124),(R Z6757 u104 104),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4779 u20 20) u84 84),(R Z7454 u104 104),(R Z268 u22 22)⟩,⟨(R Z1337 u94 94),(R (R Z5668 u36 36) u48 48),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2347,(R Z6266 u104 104),Z2347,Z2347⟩,⟨(R u63 Z3273 63),(R Z6940 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5061 u20 20) u84 84),(R Z7664 u116 116),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5801 u38 38) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z6508 u94 94) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3542,(R (R Z7051 u10 10) u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5222 u20 20) u84 84),(R Z7761 u118 118),(R u79 Z755 79)⟩,⟨Z1859,(R Z6020 u116 116),Z1859,Z1859⟩,⟨(R u127 Z2852 127),(R (R Z6645 u104 104) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3730,(R (R Z7149 u10 10) u116 116),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4396 u106 106),Z7334,(R u65 Z64 65)⟩,⟨Z1235,Z5531,Z1235,Z1235⟩,⟨(R Z2162 u10 10),(R Z6166 u10 10),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u127 Z3165 127),(R Z6826 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4891,Z7577,(R u79 Z344 79)⟩,⟨Z1381,(R Z5717 u38 38),Z1381,Z1381⟩,⟨Z2389,(R Z6323 u104 104),Z2389,Z2389⟩,⟨Z3323,(R (R Z6979 u70 70) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z633 15),(R Z5105 u36 36),Z7684,(R u15 Z633 15)⟩,⟨(R u88 Z1650 88),(R Z5824 u48 48),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2596 49),Z6540,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3613,(R (R Z7080 u10 10) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5241 u20 20) u84 84),(R Z7802 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1906,(R Z6044 u70 70),Z1906,Z1906⟩,⟨(R u113 Z2943 113),Z6674,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3773,(R (R Z7168 u10 10) u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4604 u38 38),(R Z7370 u104 104),(R u65 Z127 65)⟩,⟨Z1274,(R Z5550 u36 36),Z1274,Z1274⟩,⟨Z2238,Z6200,Z2238,Z2238⟩,⟨Z3197,(R Z6868 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4931 u20 20) u76 76) u84 84),(R Z7612 u104 104),(R u1 Z423 1)⟩,⟨(R u124 Z1424 124),Z5751,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6421 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3380,(R Z7000 u70 70),Z3380,Z3380⟩⟩,⟨⟨(R Z693 u10 10),Z5137,(R (R Z7709 u94 94) u116 116),(R Z693 u10 10)⟩,⟨Z1750,Z5856,Z1750,Z1750⟩,⟨(R (R (R Z2673 u20 20) u36 36) u60 60),(R Z6575 u104 104),(R (R (R Z2673 u20 20) u36 36) u60 60),(R (R (R Z2673 u20 20) u36 36) u60 60)⟩,⟨Z3645,(R (R Z7111 u10 10) u104 104),Z3645,Z3645⟩⟩,⟨⟨Z917,(R (R Z5265 u20 20) u84 84),(R (R Z7832 u104 104) u118 118),Z917⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z6078 u70 70),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R Z2989 u60 60),Z6700,(R Z2989 u60 60),(R Z2989 u60 60)⟩,⟨Z3829,Z7226,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3884,(R Z7255 u118 118),(R u1 Z8 1)⟩,⟨(R u86 Z1051 86),(R (R (R (R Z5294 u20 20) u48 48) u84 84) u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2083,(R Z6110 u10 10),Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z6736 u10 10),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z194,(R (R Z4751 u20 20) u84 84),(R Z7434 u94 94),Z194⟩,⟨Z1316,(R Z5594 u48 48),Z1316,Z1316⟩,⟨Z2328,(R Z6228 u118 118),Z2328,Z2328⟩,⟨(R u127 Z3253 127),(R (R Z6915 u70 70) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z5014 u36 36) u76 76) u106 106),Z7647,(R (R Z511 u76 76) u106 106)⟩,⟨Z1506,(R Z5782 u36 36),Z1506,Z1506⟩,⟨(R u113 Z2527 113),(R Z6482 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3493,(R (R Z7036 u70 70) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5174 u48 48) u106 106),(R Z7739 u118 118),(R u79 Z743 79)⟩,⟨Z1801,Z5978,Z1801,Z1801⟩,⟨(R u63 Z2811 63),Z6627,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3697,(R Z7132 u10 10),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4216 u20 20) u36 36) u84 84),(R Z7284 u116 116),(R u65 Z30 65)⟩,⟨(R u88 Z1159 88),(R Z5465 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2135,(R Z6149 u10 10),Z2135,Z2135⟩,⟨Z3124,(R Z6782 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4859 u36 36) u38 38),Z7467,(R (R Z272 u22 22) u38 38)⟩,⟨Z1343,(R Z5677 u38 38),Z1343,Z1343⟩,⟨Z2358,(R Z6282 u116 116),Z2358,Z2358⟩,⟨(R u127 Z3294 127),(R (R Z6964 u70 70) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z586 u10 10),(R (R Z5065 u20 20) u84 84),(R Z7669 u104 104),(R Z586 u10 10)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5806 u38 38),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6520 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3561,(R (R Z7057 u10 10) u94 94),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5226 u20 20) u38 38) u84 84),(R Z7768 u118 118),(R u15 Z761 15)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6026,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2870,(R Z6651 u104 104),Z2870,Z2870⟩,⟨Z3739,(R (R (R Z7155 u10 10) u104 104) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4420,(R Z7340 u116 116),(R u65 Z71 65)⟩,⟨Z1242,(R Z5535 u106 106),Z1242,Z1242⟩,⟨Z2211,Z6174,Z2211,Z2211⟩,⟨Z3182,(R (R Z6832 u94 94) u104 104),Z3182,Z3182⟩⟩,⟨⟨Z354,(R Z4908 u76 76),(R (R Z7585 u94 94) u116 116),Z354⟩,⟨Z1392,(R Z5722 u38 38),Z1392,Z1392⟩,⟨(R Z2396 u106 106),Z6336,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3327,(R (R Z6983 u70 70) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z647 79),Z5110,(R (R Z7690 u94 94) u104 104),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5831,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6548,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3617,(R Z7098 u10 10),Z3617,Z3617⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5248 u20 20) u36 36) u84 84),(R Z7819 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1917,(R Z6054 u70 70),Z1917,Z1917⟩,⟨(R u113 Z2953 113),(R Z6680 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3795,(R (R Z7172 u10 10) u118 118),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z139,(R Z4619 u38 38),(R Z7382 u104 104),Z139⟩,⟨Z1283,(R (R Z5555 u38 38) u48 48),Z1283,Z1283⟩,⟨Z2246,(R Z6205 u104 104),Z2246,Z2246⟩,⟨Z3215,(R (R Z6889 u10 10) u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4936 u20 20) u76 76) u84 84),(R (R Z7616 u104 104) u118 118),(R u65 Z437 65)⟩,⟨Z1447,(R (R Z5756 u36 36) u38 38),Z1447,Z1447⟩,⟨(R Z2502 u104 104),Z6430,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3434,(R (R Z7009 u70 70) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z697 u10 10),(R Z5144 u48 48),(R (R (R Z7715 u94 94) u104 104) u116 116),(R Z697 u10 10)⟩,⟨(R Z1759 u106 106),(R Z5865 u48 48),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2718 49),(R Z6591 u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3661,(R (R Z7115 u10 10) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R (R Z5270 u20 20) u36 36) u84 84) u106 106),(R Z7847 u116 116),(R Z940 u20 20)⟩,⟨Z1990,(R Z6083 u70 70),Z1990,Z1990⟩,⟨(R u124 Z2995 124),(R Z6706 u116 116),(R u124 Z2995 124),(R u124 Z2995 124)⟩,⟨Z3845,Z7230,Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4108 u48 48) u76 76),Z7260,(R u1 Z15 1)⟩,⟨(R u86 Z1058 86),(R (R (R Z5299 u20 20) u48 48) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2099,(R Z6122 u10 10),Z2099,Z2099⟩,⟨(R u124 Z3101 124),(R Z6742 u10 10),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u1 Z213 1),Z4763,(R Z7440 u94 94),(R u1 Z213 1)⟩,⟨Z1323,(R Z5639 u48 48),Z1323,Z1323⟩,⟨Z2338,Z6234,Z2338,Z2338⟩,⟨(R u127 Z3257 127),(R (R Z6925 u70 70) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5022 u38 38) u76 76) u106 106),(R Z7653 u104 104),(R u15 Z519 15)⟩,⟨Z1513,(R Z5790 u38 38),Z1513,Z1513⟩,⟨(R u113 Z2531 113),Z6492,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3506,(R (R Z7042 u10 10) u94 94),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z747 79),(R Z5183 u48 48),(R Z7749 u104 104),(R u79 Z747 79)⟩,⟨Z1812,Z5998,Z1812,Z1812⟩,⟨(R u127 Z2834 127),(R Z6632 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3706,(R Z7136 u10 10),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4233 u20 20) u84 84),Z7295,Z35⟩,⟨Z1181,(R Z5512 u38 38),Z1181,Z1181⟩,⟨Z2141,(R Z6155 u10 10),Z2141,Z2141⟩,⟨(R u63 Z3140 63),(R Z6811 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4872 u38 38) u48 48),(R Z7473 u104 104),(R u15 Z309 15)⟩,⟨Z1362,(R Z5704 u48 48),Z1362,Z1362⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z6288 u118 118),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3298 127),(R (R Z6969 u70 70) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z590,(R (R (R Z5069 u20 20) u48 48) u84 84),Z7673,Z590⟩,⟨Z1606,(R (R Z5813 u38 38) u48 48),Z1606,Z1606⟩,⟨(R u49 Z2550 49),(R (R Z6526 u94 94) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3579,(R (R Z7066 u10 10) u118 118),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5231 u20 20) u48 48) u84 84),(R (R Z7779 u104 104) u116 116),(R u79 Z786 79)⟩,⟨(R Z1892 u38 38),(R (R Z6031 u10 10) u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z6659,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,⟨Z3746,(R Z7159 u10 10),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4554 u36 36) u38 38),(R Z7348 u94 94),(R u1 Z91 1)⟩,⟨Z1259,Z5539,Z1259,Z1259⟩,⟨Z2219,Z6186,Z2219,Z2219⟩,⟨Z3186,(R (R Z6837 u94 94) u118 118),Z3186,Z3186⟩⟩,⟨⟨Z366,(R (R (R Z4923 u20 20) u76 76) u84 84),Z7591,Z366⟩,⟨Z1397,(R (R Z5734 u48 48) u106 106),Z1397,Z1397⟩,⟨(R Z2400 u106 106),(R Z6344 u118 118),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3353,(R (R Z6987 u70 70) u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z658 79),Z5115,(R (R Z7694 u94 94) u116 116),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5839 u48 48) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6560 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3632,(R Z7102 u10 10),Z3632,Z3632⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R Z5257 u20 20) u84 84),(R Z7823 u104 104),(R (R Z885 u20 20) u22 22)⟩,⟨Z1922,(R Z6064 u70 70),Z1922,Z1922⟩,⟨Z2961,Z6686,Z2961,Z2961⟩,⟨Z3810,(R Z7181 u104 104),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4658 u48 48) u106 106),Z7415,(R (R Z164 u20 20) u36 36)⟩,⟨Z1288,Z5561,Z1288,Z1288⟩,⟨(R u124 Z2274 124),Z6211,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R (R Z6894 u10 10) u70 70) u104 104),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4972 u76 76) u106 106),(R Z7632 u118 118),(R u65 Z447 65)⟩,⟨Z1490,(R Z5762 u36 36),Z1490,Z1490⟩,⟨(R u49 Z2509 49),(R Z6442 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3451,(R (R Z7018 u70 70) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z5150 u36 36) u106 106),(R Z7723 u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1763 u106 106),Z5915,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2743 113),Z6599,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3668,(R (R Z7119 u10 10) u94 94),Z3668,Z3668⟩⟩,⟨⟨Z963,(R (R (R Z5276 u20 20) u36 36) u84 84),Z963,Z963⟩,⟨Z2016,(R (R Z6091 u70 70) u116 116),Z2016,Z2016⟩,⟨Z3009,(R Z6711 u118 118),Z3009,Z3009⟩,⟨Z3854,(R Z7236 u118 118),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4135,Z7267,(R u65 Z21 65)⟩,⟨(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118),(R (R (R Z5307 u20 20) u48 48) u84 84),(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118)⟩,⟨Z2108,(R Z6132 u10 10),Z2108,Z2108⟩,⟨(R u124 Z3113 124),Z6751,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4773 u20 20) u84 84),(R Z7446 u104 104),(R u65 Z239 65)⟩,⟨Z1330,Z5657,Z1330,Z1330⟩,⟨Z2342,Z6254,Z2342,Z2342⟩,⟨(R u127 Z3261 127),(R Z6934 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5051 u48 48) u76 76),(R Z7660 u104 104),(R u79 Z551 79)⟩,⟨(R Z1522 u22 22),(R (R Z5796 u38 38) u106 106),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2537 113),(R Z6504 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3524,(R Z7047 u10 10),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5210 u20 20) u84 84),(R Z7753 u104 104),(R u79 Z751 79)⟩,⟨Z1817,(R Z6004 u104 104),Z1817,Z1817⟩,⟨(R u127 Z2846 127),(R Z6640 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3719,(R (R Z7143 u10 10) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4239 u20 20) u48 48) u84 84),(R Z7321 u94 94),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5520,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2148,(R (R Z6160 u10 10) u116 116),Z2148,Z2148⟩,⟨(R u127 Z3154 127),Z6821,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4878,Z7569,(R u79 Z335 79)⟩,⟨Z1370,(R Z5711 u36 36),Z1370,Z1370⟩,⟨Z2382,(R Z6308 u94 94),Z2382,Z2382⟩,⟨Z3319,(R Z6973 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z620 15),(R Z5092 u36 36),(R Z7680 u118 118),(R u15 Z620 15)⟩,⟨Z1629,(R (R Z5819 u48 48) u106 106),Z1629,Z1629⟩,⟨(R u113 Z2577 113),(R Z6532 u94 94),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3591,(R Z7073 u10 10),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5236 u20 20) u84 84),(R Z7797 u104 104),(R u79 Z793 79)⟩,⟨Z1899,(R Z6036 u70 70),Z1899,Z1899⟩,⟨(R u49 Z2927 49),(R Z6667 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3763,(R Z7163 u10 10),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4574 u36 36) u48 48),(R Z7359 u116 116),(R u65 Z116 65)⟩,⟨Z1265,(R (R Z5544 u36 36) u106 106),Z1265,Z1265⟩,⟨Z2230,Z6194,Z2230,Z2230⟩,⟨Z3192,(R Z6863 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u88 Z396 88),(R (R (R (R Z4927 u20 20) u36 36) u76 76) u84 84),Z7596,(R u88 Z396 88)⟩,⟨(R (R Z1418 u20 20) u60 60),(R Z5739 u48 48),(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6406 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3373,(R (R Z6991 u70 70) u94 94),Z3373,Z3373⟩⟩,⟨⟨Z671,(R Z5129 u38 38),(R Z7700 u94 94),Z671⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5849 u48 48) u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2669 u20 20) u60 60),Z6566,(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3639,(R Z7106 u10 10),Z3639,Z3639⟩⟩,⟨⟨(R Z889 u22 22),(R (R (R Z5261 u20 20) u84 84) u106 106),(R (R Z7828 u104 104) u118 118),(R Z889 u22 22)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6071 u70 70),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2984,(R Z6692 u116 116),Z2984,Z2984⟩,⟨Z3816,Z7194,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z174,(R Z4680 u48 48),Z7424,Z174⟩,⟨Z1293,(R Z5571 u106 106),Z1293,Z1293⟩,⟨Z2295,Z6216,Z2295,Z2295⟩,⟨(R u63 Z3239 63),(R (R (R Z6899 u10 10) u70 70) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z455,(R Z4978 u76 76),(R Z7637 u94 94),Z455⟩,⟨(R Z1494 u94 94),(R (R Z5769 u36 36) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2515 49),Z6448,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3458,(R Z7022 u70 70),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z727 15),(R Z5156 u36 36),(R (R Z7727 u94 94) u116 116),(R u15 Z727 15)⟩,⟨(R Z1787 u36 36),(R Z5954 u70 70),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2755,Z6608,Z2755,Z2755⟩,⟨Z3686,(R (R Z7124 u10 10) u94 94),Z3686,Z3686⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R (R Z5281 u20 20) u38 38) u48 48) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2027 u104 104),(R (R Z6096 u70 70) u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3031 63),(R Z6719 u70 70),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3874,(R (R Z7241 u94 94) u104 104),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R Z7247 u94 94),(R u1 Z5 1)⟩,⟨(R Z1045 u22 22),(R (R (R Z5288 u20 20) u48 48) u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R Z6104 u10 10),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6731 u10 10),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4734 u20 20) u76 76) u84 84),Z7430,(R (R Z191 u76 76) u84 84)⟩,⟨Z1303,(R Z5583 u48 48),Z1303,Z1303⟩,⟨Z2319,(R Z6224 u116 116),Z2319,Z2319⟩,⟨(R u127 Z3250 127),(R (R Z6910 u70 70) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5002 u36 36) u76 76),(R Z7642 u94 94),(R (R Z508 u76 76) u106 106)⟩,⟨Z1501,(R Z5778 u36 36),Z1501,Z1501⟩,⟨(R u49 Z2524 49),(R Z6466 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,(R Z7030 u70 70),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z735 15),Z5167,(R Z7734 u104 104),(R u15 Z735 15)⟩,⟨Z1798,Z5962,Z1798,Z1798⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6620 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3692,(R Z7129 u10 10),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4213 u20 20) u36 36) u84 84),(R (R Z7276 u104 104) u118 118),(R u65 Z26 65)⟩,⟨(R Z1154 u24 24),(R Z5454 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2131 u106 106),(R Z6146 u10 10),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R Z3121 u116 116) 124),Z6763,(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4780 u20 20) u48 48) u84 84),(R Z7461 u104 104),(R Z269 u38 38)⟩,⟨(R Z1339 u94 94),(R Z5671 u36 36),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2348,Z6272,Z2348,Z2348⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z6945 u70 70),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z573,(R (R Z5062 u20 20) u84 84),(R Z7665 u118 118),Z573⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5802 u38 38),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6511 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3553,(R Z7052 u10 10),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5223 u20 20) u84 84),Z7762,(R u79 Z757 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6022 u118 118),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2855,(R (R Z6647 u104 104) u118 118),Z2855,Z2855⟩,⟨Z3733,(R (R Z7150 u10 10) u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4400,Z7335,(R u65 Z65 65)⟩,⟨Z1236,(R Z5532 u36 36),Z1236,Z1236⟩,⟨Z2189,(R Z6167 u10 10),Z2189,Z2189⟩,⟨(R u127 Z3166 127),(R Z6827 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4895,(R Z7578 u94 94),(R u79 Z346 79)⟩,⟨Z1388,(R (R Z5718 u38 38) u106 106),Z1388,Z1388⟩,⟨Z2390,(R Z6324 u104 104),Z2390,Z2390⟩,⟨Z3324,(R (R Z6980 u70 70) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z634 15),(R Z5106 u38 38),(R (R Z7685 u116 116) u118 118),(R u15 Z634 15)⟩,⟨(R Z1655 u94 94),Z5825,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2597 49),(R Z6543 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3614,(R Z7081 u10 10),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5243 u20 20) u48 48) u84 84),Z7803,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1907,(R Z6050 u70 70),Z1907,Z1907⟩,⟨(R u113 Z2946 113),Z6675,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3774,(R Z7169 u10 10),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4606 u38 38) u48 48),(R Z7378 u104 104),(R u65 Z128 65)⟩,⟨Z1277,(R Z5551 u38 38),Z1277,Z1277⟩,⟨Z2240,Z6202,Z2240,Z2240⟩,⟨Z3200,(R (R Z6884 u10 10) u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4932 u20 20) u76 76) u84 84),(R Z7613 u104 104),(R u1 Z424 1)⟩,⟨(R u124 Z1427 124),(R (R Z5753 u36 36) u38 38),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2492,(R Z6423 u104 104),Z2492,Z2492⟩,⟨Z3395,(R (R Z7002 u70 70) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R Z694 u10 10),(R Z5138 u36 36),(R (R Z7712 u94 94) u104 104),(R Z694 u10 10)⟩,⟨Z1751,(R Z5857 u48 48),Z1751,Z1751⟩,⟨Z2700,Z6580,Z2700,Z2700⟩,⟨Z3647,(R Z7112 u10 10),Z3647,Z3647⟩⟩,⟨⟨Z934,(R (R Z5267 u20 20) u84 84),(R Z7843 u116 116),Z934⟩,⟨Z1977,(R Z6079 u70 70),Z1977,Z1977⟩,⟨Z2990,(R (R Z6702 u116 116) u118 118),Z2990,Z2990⟩,⟨Z3830,(R Z7227 u94 94),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3885,Z7256,(R u1 Z9 1)⟩,⟨(R u86 Z1052 86),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2084,(R Z6112 u10 10),Z2084,Z2084⟩,⟨(R u127 Z3062 127),(R (R Z6737 u10 10) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z199 1),Z4757,(R Z7436 u94 94),(R u1 Z199 1)⟩,⟨Z1317,Z5597,Z1317,Z1317⟩,⟨Z2329,Z6230,Z2329,Z2329⟩,⟨(R u127 Z3254 127),(R Z6920 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,(R (R Z5015 u36 36) u76 76),(R Z7649 u116 116),Z512⟩,⟨Z1507,(R (R Z5783 u36 36) u48 48),Z1507,Z1507⟩,⟨(R u113 Z2528 113),(R Z6484 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3495,(R Z7038 u10 10),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z744 79),(R Z5177 u106 106),(R Z7741 u104 104),(R u79 Z744 79)⟩,⟨Z1808,Z5982,Z1808,Z1808⟩,⟨(R u63 Z2814 63),Z6628,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3699,(R Z7133 u10 10),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4218 u20 20) u38 38) u84 84),(R Z7285 u118 118),(R u65 Z31 65)⟩,⟨(R u88 Z1161 88),(R (R Z5469 u36 36) u48 48),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2137,(R Z6150 u10 10),Z2137,Z2137⟩,⟨(R u63 Z3125 63),Z6785,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4863 u36 36),(R Z7470 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨Z1349,(R (R Z5689 u48 48) u106 106),Z1349,Z1349⟩,⟨Z2367,(R Z6283 u116 116),Z2367,Z2367⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6965 u70 70),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R Z587 u10 10),(R (R (R Z5066 u20 20) u84 84) u106 106),(R (R Z7670 u104 104) u116 116),(R Z587 u10 10)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5807 u38 38) u48 48),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R (R Z6522 u94 94) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3563,(R Z7058 u10 10),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5228 u20 20) u84 84) u106 106),(R Z7769 u104 104),(R u15 Z763 15)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6027,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2871,(R Z6652 u104 104),Z2871,Z2871⟩,⟨Z3741,(R (R (R Z7156 u10 10) u104 104) u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4480 u38 38),(R Z7341 u118 118),(R Z87 u70 70)⟩,⟨Z1247,Z5536,Z1247,Z1247⟩,⟨Z2212,Z6176,Z2212,Z2212⟩,⟨Z3183,(R Z6833 u94 94),Z3183,Z3183⟩⟩,⟨⟨Z357,(R Z4910 u76 76),(R (R Z7586 u94 94) u118 118),Z357⟩,⟨Z1393,(R Z5724 u38 38),Z1393,Z1393⟩,⟨(R Z2397 u106 106),(R Z6338 u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3328,(R (R Z6984 u70 70) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z648 79),(R Z5111 u48 48),(R Z7691 u94 94),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5834 u48 48),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6556,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3618,(R Z7099 u10 10),Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5249 u20 20) u38 38) u84 84),(R (R Z7820 u104 104) u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1918,(R (R Z6058 u70 70) u94 94),Z1918,Z1918⟩,⟨(R u113 Z2955 113),(R Z6682 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3797,Z7176,Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z141,(R Z4620 u38 38),(R Z7389 u116 116),Z141⟩,⟨Z1285,(R Z5556 u38 38),Z1285,Z1285⟩,⟨(R (R (R Z2263 u36 36) u48 48) u60 60),(R Z6206 u104 104),(R (R (R Z2263 u36 36) u48 48) u60 60),(R (R (R Z2263 u36 36) u48 48) u60 60)⟩,⟨(R Z3224 u118 118),(R (R (R Z6890 u10 10) u70 70) u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4968 u76 76),(R Z7617 u104 104),(R u65 Z440 65)⟩,⟨Z1452,(R (R (R Z5757 u36 36) u38 38) u48 48),Z1452,Z1452⟩,⟨Z2503,(R Z6438 u116 116),Z2503,Z2503⟩,⟨Z3436,(R (R Z7013 u70 70) u116 116),Z3436,Z3436⟩⟩,⟨⟨Z704,Z5145,(R (R (R Z7716 u94 94) u104 104) u118 118),Z704⟩,⟨(R Z1760 u106 106),(R Z5870 u48 48),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2719 49),(R Z6592 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3663,(R (R Z7116 u10 10) u118 118),Z3663,Z3663⟩⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5272 u20 20) u36 36) u84 84),(R (R Z7852 u116 116) u118 118),(R Z941 u20 20)⟩,⟨Z2001,(R Z6084 u70 70),Z2001,Z2001⟩,⟨(R u124 Z3002 124),(R Z6707 u116 116),(R u124 Z3002 124),(R u124 Z3002 124)⟩,⟨Z3847,(R Z7231 u104 104),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4121 u20 20) u84 84),(R Z7262 u116 116),(R u1 Z18 1)⟩,⟨(R u86 Z1059 86),(R (R (R Z5303 u20 20) u48 48) u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2102,(R Z6124 u10 10),Z2102,Z2102⟩,⟨(R u124 Z3107 124),(R Z6744 u10 10),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4764 u48 48),(R (R Z7441 u94 94) u116 116),(R u65 Z232 65)⟩,⟨Z1324,(R Z5653 u36 36),Z1324,Z1324⟩,⟨Z2339,Z6242,Z2339,Z2339⟩,⟨(R u127 Z3258 127),(R (R Z6929 u70 70) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z5025 u38 38) u48 48) u76 76),Z7655,(R u15 Z525 15)⟩,⟨Z1516,(R Z5791 u38 38),Z1516,Z1516⟩,⟨(R u113 Z2532 113),(R Z6494 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3517,(R Z7043 u10 10),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z748 79),(R Z5187 u48 48),(R Z7750 u104 104),(R u79 Z748 79)⟩,⟨Z1813,Z6000,Z1813,Z1813⟩,⟨(R u127 Z2837 127),(R Z6634 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3707,(R Z7137 u10 10),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4235 u20 20) u84 84),Z7299,(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5514 u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2142,(R Z6156 u10 10),Z2142,Z2142⟩,⟨(R u127 Z3151 127),Z6817,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4873 u38 38),(R Z7488 u118 118),(R u15 Z320 15)⟩,⟨Z1364,Z5706,Z1364,Z1364⟩,⟨Z2376,Z6290,Z2376,Z2376⟩,⟨(R u127 Z3300 127),(R Z6970 u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z591 u10 10),(R (R Z5070 u20 20) u84 84),(R Z7675 u116 116),(R Z591 u10 10)⟩,⟨Z1618,(R Z5815 u38 38),Z1618,Z1618⟩,⟨(R u49 Z2551 49),(R (R Z6527 u94 94) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3582,(R Z7069 u10 10),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5232 u20 20) u84 84),(R (R Z7780 u104 104) u118 118),(R u79 Z787 79)⟩,⟨(R Z1893 u38 38),(R (R Z6032 u10 10) u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2912,Z6660,Z2912,Z2912⟩,⟨Z3747,(R (R Z7160 u10 10) u116 116),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4564 u36 36) u106 106),(R (R Z7350 u94 94) u116 116),(R u1 Z92 1)⟩,⟨Z1260,Z5541,Z1260,Z1260⟩,⟨Z2223,Z6188,Z2223,Z2223⟩,⟨Z3189,(R Z6841 u104 104),Z3189,Z3189⟩⟩,⟨⟨(R Z377 u24 24),(R (R (R Z4924 u20 20) u76 76) u84 84),Z7592,(R Z377 u24 24)⟩,⟨Z1400,(R Z5735 u106 106),Z1400,Z1400⟩,⟨Z2401,Z6348,Z2401,Z2401⟩,⟨Z3357,(R (R Z6988 u70 70) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z659 79),Z5116,(R (R Z7695 u94 94) u118 118),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5843 u48 48) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6562 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3633,(R Z7103 u10 10),Z3633,Z3633⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R (R (R Z5258 u20 20) u36 36) u84 84),(R (R Z7825 u104 104) u118 118),(R (R Z886 u20 20) u22 22)⟩,⟨Z1923,(R Z6067 u70 70),Z1923,Z1923⟩,⟨Z2965,Z6687,Z2965,Z2965⟩,⟨Z3811,(R Z7185 u116 116),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4660 u48 48) u106 106),(R Z7416 u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨Z1289,(R Z5566 u106 106),Z1289,Z1289⟩,⟨(R u124 Z2276 124),Z6212,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z6895 u10 10) u70 70),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4973 u76 76),(R Z7633 u94 94),(R u65 Z449 65)⟩,⟨Z1491,(R Z5763 u36 36),Z1491,Z1491⟩,⟨(R u49 Z2510 49),(R Z6443 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3452,(R (R (R Z7019 u70 70) u104 104) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z5151 u36 36),(R (R Z7724 u94 94) u116 116),(R (R Z722 u70 70) u94 94)⟩,⟨Z1765,Z5931,Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6600,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3670,(R (R (R Z7121 u10 10) u94 94) u104 104),Z3670,Z3670⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5277 u20 20) u38 38) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2022,(R (R Z6092 u70 70) u116 116),Z2022,Z2022⟩,⟨(R Z3016 u106 106),(R Z6712 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3861,Z7237,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4136,(R Z7272 u104 104),(R u65 Z22 65)⟩,⟨Z1129,(R (R (R Z5309 u20 20) u48 48) u84 84),Z1129,Z1129⟩,⟨Z2109,(R Z6136 u10 10),Z2109,Z2109⟩,⟨(R u124 Z3116 124),Z6752,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R Z244 u70 70),(R (R (R Z4774 u20 20) u36 36) u84 84),Z7447,(R Z244 u70 70)⟩,⟨Z1334,(R Z5659 u48 48),Z1334,Z1334⟩,⟨Z2343,Z6256,Z2343,Z2343⟩,⟨(R u127 Z3263 127),(R Z6936 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5053 u48 48) u76 76),Z7661,(R u79 Z555 79)⟩,⟨(R Z1524 u22 22),(R (R Z5797 u38 38) u106 106),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2538 113),(R (R Z6505 u94 94) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3525,(R Z7048 u10 10),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5211 u20 20) u84 84),Z7754,(R u79 Z752 79)⟩,⟨Z1846,Z6008,Z1846,Z1846⟩,⟨(R u127 Z2847 127),(R (R Z6642 u104 104) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3725,(R Z7144 u10 10),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4240 u20 20) u48 48) u84 84),Z7331,(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5522 u36 36),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2150,(R (R Z6162 u10 10) u118 118),Z2150,Z2150⟩,⟨(R u127 Z3162 127),(R Z6822 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4879 u48 48),(R Z7571 u104 104),(R u79 Z340 79)⟩,⟨Z1371,(R Z5712 u36 36),Z1371,Z1371⟩,⟨Z2383,Z6310,Z2383,Z2383⟩,⟨Z3320,(R Z6974 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z621 15),Z5102,Z7681,(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),(R Z5820 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2593 u116 116) u118 118),Z6536,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3595,(R Z7074 u10 10),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5237 u20 20) u36 36) u84 84),(R Z7798 u104 104),(R u79 Z794 79)⟩,⟨Z1900,(R Z6038 u70 70),Z1900,Z1900⟩,⟨(R u49 Z2930 49),(R Z6668 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3765,(R (R Z7165 u10 10) u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4593 u38 38) u106 106),(R Z7360 u118 118),(R u65 Z117 65)⟩,⟨Z1267,(R Z5545 u36 36),Z1267,Z1267⟩,⟨Z2231,Z6196,Z2231,Z2231⟩,⟨Z3194,(R Z6865 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84),(R Z7598 u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R (R Z1419 u20 20) u60 60),Z5740,(R (R Z1419 u20 20) u60 60),(R (R Z1419 u20 20) u60 60)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6408 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3375,(R (R Z6994 u70 70) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z679,(R Z5131 u106 106),(R (R Z7702 u94 94) u116 116),Z679⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5851 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6567,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3641,(R (R Z7107 u10 10) u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u86 Z907 86),(R (R Z5262 u20 20) u84 84),(R Z7829 u104 104),(R u86 Z907 86)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6072 u70 70),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R Z2986 u60 60),(R Z6695 u118 118),(R Z2986 u60 60),(R Z2986 u60 60)⟩,⟨Z3817,Z7215,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z180,Z4689,Z7425,Z180⟩,⟨Z1295,Z5572,Z1295,Z1295⟩,⟨Z2300,Z6219,Z2300,Z2300⟩,⟨(R u63 Z3241 63),(R (R Z6900 u10 10) u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z491,(R (R Z4981 u36 36) u76 76),(R Z7638 u94 94),Z491⟩,⟨(R Z1495 u94 94),(R (R (R Z5770 u36 36) u48 48) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2518 49),(R Z6450 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3460,(R (R Z7024 u70 70) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z730 15),(R Z5157 u38 38),(R (R Z7728 u94 94) u118 118),(R u15 Z730 15)⟩,⟨(R Z1788 u36 36),(R Z5955 u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2764,Z6610,Z2764,Z2764⟩,⟨Z3688,(R (R (R Z7125 u10 10) u94 94) u116 116),Z3688,Z3688⟩⟩,⟨⟨Z969,(R (R (R Z5282 u20 20) u38 38) u84 84),Z969,Z969⟩,⟨(R Z2028 u104 104),(R Z6098 u70 70),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3037 63),(R (R Z6720 u70 70) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3875,(R Z7243 u94 94),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R Z7250 u104 104),(R u1 Z6 1)⟩,⟨(R Z1046 u22 22),(R (R Z5291 u20 20) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6106 u10 10),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3056 127),(R Z6733 u10 10),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4740 u76 76),(R Z7431 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1306,Z5585,Z1306,Z1306⟩,⟨Z2326,(R Z6226 u118 118),Z2326,Z2326⟩,⟨(R u127 Z3251 127),(R Z6912 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5008 u48 48) u76 76),Z7644,(R (R Z509 u76 76) u106 106)⟩,⟨Z1503,(R (R Z5779 u36 36) u48 48),Z1503,Z1503⟩,⟨(R u113 Z2525 113),(R Z6467 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3489,(R (R (R Z7034 u70 70) u116 116) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z741 15),(R Z5168 u48 48),Z7736,(R u15 Z741 15)⟩,⟨Z1799,Z5964,Z1799,Z1799⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6623 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3694,(R (R Z7130 u10 10) u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4214 u20 20) u36 36) u84 84),(R Z7277 u104 104),(R u65 Z27 65)⟩,⟨(R u88 Z1156 88),(R Z5455 u38 38),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2133 u106 106),(R Z6147 u10 10),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 (R Z3122 u116 116) 124),Z6767,(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4783 u20 20) u84 84),(R Z7465 u116 116),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1340 u94 94),(R Z5674 u38 38),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2354,Z6278,Z2354,Z2354⟩,⟨(R u127 Z3292 127),(R Z6959 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z574,(R (R (R Z5063 u20 20) u36 36) u84 84),(R Z7667 u104 104),Z574⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5803 u38 38) u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6512 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3557,(R Z7055 u10 10),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5224 u20 20) u84 84),(R (R Z7766 u116 116) u118 118),(R u15 Z759 15)⟩,⟨(R Z1866 u104 104),(R Z6023 u118 118),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2859,(R (R Z6648 u104 104) u118 118),Z2859,Z2859⟩,⟨Z3735,(R (R Z7153 u10 10) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4404,(R Z7336 u104 104),(R u65 Z69 65)⟩,⟨Z1239,(R Z5533 u38 38),Z1239,Z1239⟩,⟨Z2191,(R Z6168 u10 10),Z2191,Z2191⟩,⟨Z3175,Z6828,Z3175,Z3175⟩⟩,⟨⟨Z349,(R (R (R Z4904 u20 20) u76 76) u84 84),(R (R Z7581 u94 94) u104 104),Z349⟩,⟨Z1389,(R Z5719 u38 38),Z1389,Z1389⟩,⟨Z2394,Z6328,Z2394,Z2394⟩,⟨Z3325,(R Z6981 u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z645 79),Z5107,(R Z7686 u116 116),(R u79 Z645 79)⟩,⟨Z1659,(R Z5828 u48 48),Z1659,Z1659⟩,⟨(R u49 Z2598 49),(R Z6544 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3615,(R (R Z7096 u10 10) u94 94),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5246 u20 20) u84 84),(R Z7809 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,(R Z6051 u70 70),Z1911,Z1911⟩,⟨(R u113 Z2947 113),(R Z6678 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3793,(R (R (R Z7170 u10 10) u116 116) u118 118),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4611 u38 38),(R Z7379 u104 104),(R u65 Z129 65)⟩,⟨Z1280,(R (R Z5552 u38 38) u106 106),Z1280,Z1280⟩,⟨Z2241,Z6203,Z2241,Z2241⟩,⟨Z3201,(R (R Z6886 u10 10) u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z4933 u20 20) u48 48) u76 76) u84 84),(R Z7614 u104 104),(R u1 Z426 1)⟩,⟨(R u124 Z1433 124),(R (R (R Z5754 u36 36) u38 38) u106 106),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2493,(R Z6424 u104 104),Z2493,Z2493⟩,⟨Z3397,(R (R Z7006 u70 70) u116 116),Z3397,Z3397⟩⟩,⟨⟨Z695,(R Z5139 u38 38),(R (R Z7713 u94 94) u104 104),Z695⟩,⟨Z1754,(R Z5859 u48 48),Z1754,Z1754⟩,⟨(R u49 Z2706 49),Z6587,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3649,(R Z7113 u10 10),Z3649,Z3649⟩⟩,⟨⟨Z935,(R (R (R (R Z5268 u20 20) u36 36) u38 38) u84 84),(R Z7844 u118 118),Z935⟩,⟨Z1978,(R Z6080 u70 70),Z1978,Z1978⟩,⟨(R Z2991 u60 60),(R (R Z6703 u116 116) u118 118),(R Z2991 u60 60),(R Z2991 u60 60)⟩,⟨Z3842,Z7228,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3886,Z7257,(R u1 Z12 1)⟩,⟨(R u86 Z1053 86),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2095,(R Z6118 u10 10),Z2095,Z2095⟩,⟨(R u127 Z3063 127),(R Z6738 u10 10),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4761 u106 106),(R (R Z7437 u94 94) u104 104),(R u1 Z200 1)⟩,⟨Z1318,(R (R Z5608 u36 36) u38 38),Z1318,Z1318⟩,⟨Z2330,Z6231,Z2330,Z2330⟩,⟨(R u127 Z3255 127),(R (R Z6921 u70 70) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z5016 u36 36) u76 76),(R Z7650 u118 118),(R u15 Z513 15)⟩,⟨Z1510,(R (R Z5785 u36 36) u48 48),Z1510,Z1510⟩,⟨(R u113 Z2529 113),(R Z6486 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3496,(R Z7040 u10 10),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z745 79),Z5178,Z7743,(R u79 Z745 79)⟩,⟨Z1809,(R Z5986 u94 94),Z1809,Z1809⟩,⟨(R u63 Z2815 63),(R Z6629 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3701,(R (R Z7134 u10 10) u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4224 u20 20) u84 84),(R (R Z7290 u116 116) u118 118),(R u65 Z32 65)⟩,⟨(R u88 Z1162 88),Z5509,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2138,(R Z6151 u10 10),Z2138,Z2138⟩,⟨(R u63 Z3127 63),(R Z6786 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z300,(R (R Z4864 u36 36) u48 48),(R (R Z7471 u104 104) u116 116),Z300⟩,⟨Z1350,(R Z5692 u106 106),Z1350,Z1350⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6284 u116 116),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z6966 u70 70),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R Z588 u10 10),(R (R Z5067 u20 20) u84 84),(R (R Z7671 u104 104) u118 118),(R Z588 u10 10)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5808 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6523 u94 94) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3566,(R (R Z7061 u10 10) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5229 u20 20) u84 84),(R Z7776 u104 104),(R u15 Z764 15)⟩,⟨Z1871,Z6028,Z1871,Z1871⟩,⟨(R Z2883 u24 24),Z6653,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3742,(R (R Z7157 u10 10) u104 104),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z88,Z4530,(R Z7344 u94 94),Z88⟩,⟨Z1256,Z5537,Z1256,Z1256⟩,⟨Z2214,Z6182,Z2214,Z2214⟩,⟨Z3184,(R Z6834 u94 94),Z3184,Z3184⟩⟩,⟨⟨Z360,(R (R Z4911 u36 36) u76 76),(R Z7587 u94 94),Z360⟩,⟨Z1394,Z5727,Z1394,Z1394⟩,⟨Z2398,(R Z6340 u116 116),Z2398,Z2398⟩,⟨Z3351,(R (R (R Z6985 u70 70) u94 94) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z656 79),Z5112,(R Z7692 u94 94),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5836,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6558 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3619,(R (R Z7100 u10 10) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5254 u20 20) u48 48) u84 84),(R (R Z7821 u104 104) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1919,(R (R Z6060 u70 70) u94 94),Z1919,Z1919⟩,⟨(R u113 Z2956 113),(R Z6683 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3799,(R Z7177 u94 94),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z146,(R Z4634 u48 48),Z7411,Z146⟩,⟨Z1286,(R Z5558 u38 38),Z1286,Z1286⟩,⟨(R (R (R Z2267 u36 36) u48 48) u60 60),(R Z6207 u104 104),(R (R (R Z2267 u36 36) u48 48) u60 60),(R (R (R Z2267 u36 36) u48 48) u60 60)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z6891 u10 10) u70 70),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4969 u36 36) u76 76),Z7623,(R u65 Z441 65)⟩,⟨Z1470,(R (R Z5758 u36 36) u38 38),Z1470,Z1470⟩,⟨(R Z2504 u104 104),(R Z6439 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3437,(R (R Z7016 u70 70) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z710,Z5147,(R (R Z7717 u94 94) u104 104),Z710⟩,⟨Z1761,Z5875,Z1761,Z1761⟩,⟨(R u113 Z2738 113),(R Z6595 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3665,(R Z7117 u10 10),Z3665,Z3665⟩⟩,⟨⟨Z960,(R (R (R (R Z5273 u20 20) u36 36) u48 48) u84 84),Z960,Z960⟩,⟨Z2002,(R Z6088 u70 70),Z2002,Z2002⟩,⟨(R u124 Z3004 124),(R Z6708 u116 116),(R u124 Z3004 124),(R u124 Z3004 124)⟩,⟨Z3848,Z7233,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4123 u20 20) u84 84),(R Z7263 u118 118),(R u65 Z19 65)⟩,⟨Z1075,(R (R Z5304 u20 20) u84 84),Z1075,Z1075⟩,⟨Z2104,(R (R Z6128 u10 10) u94 94),Z2104,Z2104⟩,⟨(R u124 Z3109 124),(R (R Z6746 u10 10) u118 118),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4770 u20 20) u84 84),(R Z7443 u94 94),(R u65 Z237 65)⟩,⟨Z1328,(R Z5654 u38 38),Z1328,Z1328⟩,⟨Z2340,Z6246,Z2340,Z2340⟩,⟨(R u127 Z3259 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5038 u48 48) u76 76) u106 106),(R Z7657 u116 116),(R u15 Z531 15)⟩,⟨Z1519,(R (R Z5792 u38 38) u48 48),Z1519,Z1519⟩,⟨(R u113 Z2533 113),(R Z6495 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3521,(R Z7044 u10 10),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z749 79),(R Z5189 u48 48),(R (R Z7751 u104 104) u116 116),(R u79 Z749 79)⟩,⟨Z1814,(R Z6002 u104 104),Z1814,Z1814⟩,⟨(R u127 Z2840 127),(R Z6635 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3708,(R (R Z7138 u10 10) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4237 u20 20) u48 48) u84 84),(R Z7300 u104 104),(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5515,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2144,(R (R Z6158 u10 10) u116 116),Z2144,Z2144⟩,⟨(R u127 Z3152 127),(R Z6818 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4876 u106 106),(R Z7567 u94 94),(R u79 Z328 79)⟩,⟨Z1367,(R (R Z5708 u36 36) u38 38),Z1367,Z1367⟩,⟨Z2377,Z6292,Z2377,Z2377⟩,⟨Z3317,(R (R Z6971 u70 70) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z618,(R (R Z5072 u20 20) u84 84),Z7678,Z618⟩,⟨Z1619,(R Z5817 u106 106),Z1619,Z1619⟩,⟨(R u113 Z2575 113),(R (R Z6528 u94 94) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3585,(R Z7070 u10 10),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5234 u20 20) u84 84),(R Z7781 u104 104),(R u79 Z788 79)⟩,⟨(R Z1894 u38 38),(R Z6034 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6663 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3749,(R (R Z7161 u10 10) u118 118),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4568 u36 36),(R (R Z7351 u94 94) u118 118),(R u1 Z104 1)⟩,⟨Z1262,(R (R Z5542 u36 36) u38 38),Z1262,Z1262⟩,⟨Z2224,(R Z6190 u94 94),Z2224,Z2224⟩,⟨Z3190,(R Z6849 u104 104),Z3190,Z3190⟩⟩,⟨⟨(R Z378 u24 24),(R (R (R Z4925 u20 20) u76 76) u84 84),(R Z7594 u116 116),(R Z378 u24 24)⟩,⟨Z1406,(R Z5737 u106 106),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6402,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3359,(R (R (R Z6989 u70 70) u94 94) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z660 79),Z5127,(R Z7696 u94 94),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5846 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2645 u116 116),(R Z6563 u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3635,(R (R Z7104 u10 10) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R (R Z5259 u20 20) u38 38) u84 84),(R Z7826 u104 104),(R (R Z887 u20 20) u22 22)⟩,⟨Z1955,(R Z6068 u70 70),Z1955,Z1955⟩,⟨Z2971,(R Z6690 u116 116),Z2971,Z2971⟩,⟨Z3813,(R Z7186 u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4669 u106 106),Z7422,(R (R Z166 u20 20) u36 36)⟩,⟨Z1290,(R Z5567 u106 106),Z1290,Z1290⟩,⟨(R u124 Z2285 124),Z6214,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u63 Z3235 63),(R (R Z6896 u10 10) u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4974 u76 76),(R Z7634 u94 94),(R u65 Z450 65)⟩,⟨Z1492,(R (R Z5764 u36 36) u48 48),Z1492,Z1492⟩,⟨(R u49 Z2511 49),(R Z6444 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3455,(R (R (R Z7020 u70 70) u104 104) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5152 u36 36),(R (R Z7725 u94 94) u118 118),(R (R Z723 u70 70) u94 94)⟩,⟨Z1783,(R Z5943 u116 116),Z1783,Z1783⟩,⟨(R u113 Z2745 113),(R Z6603 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3682,(R (R Z7122 u10 10) u94 94),Z3682,Z3682⟩⟩,⟨⟨(R Z965 u84 84),(R (R (R (R Z5278 u20 20) u38 38) u84 84) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2024 u104 104),(R (R Z6094 u70 70) u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3018,(R (R Z6713 u10 10) u70 70),Z3018,Z3018⟩,⟨Z3866,(R Z7238 u94 94),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4156 u38 38),(R Z7273 u104 104),(R u65 Z23 65)⟩,⟨Z1141,(R (R Z5311 u20 20) u84 84),Z1141,Z1141⟩,⟨Z2121,(R Z6140 u10 10),Z2121,Z2121⟩,⟨(R u124 (R Z3118 u116 116) 124),(R Z6753 u94 94),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨Z249,(R (R (R Z4775 u20 20) u38 38) u84 84),Z7448,Z249⟩,⟨(R Z1335 u94 94),Z5660,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2344,Z6262,Z2344,Z2344⟩,⟨(R u63 Z3266 63),(R Z6938 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5059 u20 20) u84 84),Z7662,(R u79 Z556 79)⟩,⟨(R Z1525 u22 22),(R (R (R Z5798 u38 38) u48 48) u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2540 113),(R (R Z6506 u94 94) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,(R Z7049 u10 10),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5218 u20 20) u48 48) u84 84),Z7758,(R u79 Z753 79)⟩,⟨Z1848,(R Z6018 u116 116),Z1848,Z1848⟩,⟨(R u127 Z2849 127),(R (R Z6643 u104 104) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3727,(R (R Z7145 u10 10) u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4376,(R Z7332 u94 94),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5523 u38 38),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2153,(R (R Z6163 u10 10) u118 118),Z2153,Z2153⟩,⟨(R u127 Z3163 127),Z6824,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4885 u48 48) u106 106),Z7573,(R u79 Z341 79)⟩,⟨Z1375,(R (R Z5713 u36 36) u48 48),Z1375,Z1375⟩,⟨Z2384,Z6312,Z2384,Z2384⟩,⟨Z3321,(R (R Z6975 u70 70) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z622 15),Z5103,(R Z7682 u116 116),(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),(R Z5822 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,Z6538,Z2594,Z2594⟩,⟨Z3602,(R (R Z7075 u10 10) u104 104),Z3602,Z3602⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5238 u20 20) u38 38) u84 84),(R (R Z7800 u104 104) u116 116),(R Z810 u76 76)⟩,⟨Z1901,(R Z6040 u70 70),Z1901,Z1901⟩,⟨(R u49 Z2932 49),Z6671,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3767,(R Z7166 u10 10),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4598 u38 38),(R Z7363 u104 104),(R u65 Z118 65)⟩,⟨Z1268,(R Z5546 u36 36),Z1268,Z1268⟩,⟨Z2236,Z6198,Z2236,Z2236⟩,⟨Z3195,(R (R Z6866 u104 104) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z406,(R (R (R Z4929 u20 20) u76 76) u84 84),Z7604,Z406⟩,⟨(R (R Z1420 u20 20) u60 60),Z5744,(R (R Z1420 u20 20) u60 60),(R (R Z1420 u20 20) u60 60)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6410,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3376,(R Z6996 u70 70),Z3376,Z3376⟩⟩,⟨⟨Z685,(R Z5134 u48 48),(R (R Z7705 u94 94) u104 104),Z685⟩,⟨(R Z1736 u36 36),(R Z5853 u48 48),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2671 u20 20) u36 36) u60 60),Z6568,(R (R (R Z2671 u20 20) u36 36) u60 60),(R (R (R Z2671 u20 20) u36 36) u60 60)⟩,⟨Z3642,(R Z7108 u10 10),Z3642,Z3642⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z5263 u20 20) u84 84),(R (R (R Z7830 u104 104) u116 116) u118 118),(R u86 Z908 86)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R Z6075 u70 70) u104 104),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R Z2987 u60 60),(R Z6696 u118 118),(R Z2987 u60 60),(R Z2987 u60 60)⟩,⟨Z3823,(R Z7216 u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4705,Z7426,(R (R Z188 u76 76) u84 84)⟩,⟨Z1297,(R Z5573 u48 48),Z1297,Z1297⟩,⟨Z2313,Z6220,Z2313,Z2313⟩,⟨(R u63 Z3247 63),(R Z6905 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z502,(R (R Z4984 u76 76) u106 106),(R Z7639 u94 94),Z502⟩,⟨(R Z1496 u94 94),(R (R Z5773 u36 36) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2519 49),(R Z6452 u94 94),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3464,(R (R Z7025 u70 70) u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z731 15),(R Z5159 u38 38),(R (R (R Z7730 u94 94) u116 116) u118 118),(R u15 Z731 15)⟩,⟨(R Z1789 u36 36),(R Z5956 u70 70),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2775 u22 22),Z6616,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3689,(R (R (R Z7126 u10 10) u94 94) u118 118),Z3689,Z3689⟩⟩,⟨⟨Z1023,(R (R (R Z5284 u20 20) u38 38) u84 84),Z1023,Z1023⟩,⟨Z2029,(R Z6099 u70 70),Z2029,Z2029⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6721 u70 70),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,⟨Z3878,(R Z7244 u94 94),Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31818 ok31818)
