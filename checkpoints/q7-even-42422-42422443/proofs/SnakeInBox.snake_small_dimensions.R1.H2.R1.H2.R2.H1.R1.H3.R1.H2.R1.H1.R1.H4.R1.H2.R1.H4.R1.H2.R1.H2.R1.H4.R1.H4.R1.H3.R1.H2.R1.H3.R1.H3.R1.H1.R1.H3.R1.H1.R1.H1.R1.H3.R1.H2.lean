import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s26662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 1053937981793255562) (lf 1116998268757737516) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5302231057) (lf 108864469794886) (lf 5302231057) (lf 5302231057)) (node (lf 16846315731) (lf 7305676355290286866468) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476787339) (lf 1116971880478507024) (lf 11476787339) (lf 11476787339)) (node (lf 66524816023607) (lf 113263120072776) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164807) (lf 909824986230177800) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 8117414162626811232298) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 136347495268376) (lf 5838675991) (lf 5838675991)) (node (lf 17248559293) (lf 1135012667535818816) (lf 17248559293) (lf 17248559293)) (node (lf 6241820701) (lf 972867685371379724) (lf 6241820701) (lf 6241820701)) (node (lf 3227907) (lf 9002956971651933814852) (lf 3227907) (lf 3227907))) (node (node (lf 1826977) (lf 1116978477548273692) (lf 1826977) (lf 1826977)) (node (lf 119310502125765) (lf 105013292728332) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 7231862348601457147924) (lf 16040911015) (lf 16040911015)) (lf 3506497))) (node (node (node (lf 1597579) (lf 1080953530431176720) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594819598) (lf 1117005965339246636) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618231379) (lf 97859890413576) (lf 50033618231379) (lf 50033618231379)) (node (lf 138554908754148) (lf 7748479277853414228004) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3154239495) (lf 136349106503696) (lf 3154239495) (lf 3154239495)) (node (lf 138001394393267) (lf 138552290541646) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385289) (lf 1098981670956531720) (lf 5973385289) (lf 5973385289)) (node (lf 141304224719037) (lf 9002893911361545863218) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3959660571) (lf 16107044888) (lf 3959660571) (lf 3959660571)) (node (lf 125907571875973) (lf 1117002666804412488) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827035) (lf 972870983906312204) (lf 1827035) (lf 1827035)) (node (lf 3326221) (lf 1098989367538286666) (lf 3326221) (lf 3326221))) (node (node (lf 4362346521) (lf 7379562406379015110684) (lf 4362346521) (lf 4362346521)) (node (lf 120410416439435) (lf 122605479460884) (lf 120410416439435) (lf 120410416439435)) (node (lf 876587) (lf 7231889370199221420052) (lf 876587) (lf 876587)) (lf 3244363))) (node (node (node (lf 13221666949) (lf 112155823800355) (lf 13221666949) (lf 13221666949)) (node (lf 1974465) (lf 864786791604420654) (lf 1974465) (lf 1974465)) (node (lf 48933972369477) (lf 882786895388639240) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577650871) (lf 945846088681275428) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 7896125277042280857616) (lf 1543675923) (lf 1543675923)) (node (lf 68723570860061) (lf 7527136373262611120182) (lf 68723570860061) (lf 68723570860061)) (node (lf 16644776136) (lf 972892974139195400) (lf 16644776136) (lf 16644776136)) (node (lf 2105567) (lf 7969885253729721565240) (lf 2105567) (lf 2105567))) (node (node (lf 15944730714125) (lf 1080973869248479256) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821732469624815622) (lf 963883575726997582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 891816085010481164) (lf 1990885) (lf 1990885)) (lf 3490079)) (node (node (lf 1466531) (lf 981870486714220572) (lf 1466531) (lf 1466531)) (node (lf 5167996941) (lf 105014501376038) (lf 5167996941) (lf 5167996941)) (node (lf 13429788190295175299116) (lf 9002857866071852417044) (lf 13429788190295175299116) (lf 13429788190295175299116)) (lf 3424599))) (node (node (node (lf 891803995751956615) (lf 1116971880478343184) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1089973376418857106) (lf 136351656640566) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995510293) (lf 945846087204503560) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641107641) (lf 846767996390572070) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 46730922074131) (lf 900805692213133336) (lf 46730922074131) (lf 46730922074131)) (node (lf 516155) (lf 9298077849736501100602) (lf 516155) (lf 516155)) (node (lf 9224371956933029675210) (lf 891794094777597964) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056889) (lf 882808888037507132) (lf 1056889) (lf 1056889))) (node (node (lf 121506840682645) (lf 138546787287064) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259987013) (lf 12817891336) (lf 57729259987013) (lf 57729259987013)) (node (lf 827461) (lf 111057654333452) (lf 827461) (lf 827461)) (lf 3457327)) (node (node (lf 12282290311) (lf 14630469676) (lf 12282290311) (lf 12282290311)) (node (lf 120960038027460) (lf 1098983324385181746) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584211049) (lf 8117540251321749930004) (lf 7584211049) (lf 7584211049)) (lf 3178857)))) (node (node (node (node (lf 155655) (lf 3539321) (lf 155655) (lf 155655)) (node (lf 24741897609229) (lf 109956800512044) (lf 24741897609229) (lf 24741897609229)) (node (lf 647185) (lf 122609103339594) (lf 647185) (lf 647185)) (node (lf 2007157) (lf 9002776810074652622884) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 783705505637187600) (lf 13624500363) (lf 13624500363)) (node (lf 1405189058262908952) (lf 136352864600136) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 9076798002144061571222) (lf 882806686598234120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846119099) (lf 9002893906963499352106) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 837765192095219736) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 918844280784126024) (lf 614467) (lf 614467)) (node (lf 51132995575837) (lf 765703198936973324) (lf 51132995575837) (lf 51132995575837)) (node (lf 3318163) (lf 990899677141106756) (lf 3318163) (lf 3318163))) (node (node (lf 1826971) (lf 105563585773596) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 105015708942348) (lf 1663051) (lf 1663051)) (node (lf 1108016365720617126) (lf 7969732111551181389844) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3195205))) (node (node (node (lf 1089541) (lf 548908) (lf 1089541) (lf 1089541)) (node (lf 11745419407) (lf 131948912214060) (lf 11745419407) (lf 11745419407)) (node (lf 102157552558725185994768402) (lf 108856348868616) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147495) (lf 9002857874867945439268) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731956871) (lf 7379562399781945344016) (lf 9731956871) (lf 9731956871)) (node (lf 138001260109995) (lf 16643981396) (lf 138001260109995) (lf 138001260109995)) (node (lf 48933972287513) (lf 972885277557686280) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153060609606975676) (lf 9002983983354093436978) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6107389979) (lf 918834384642424856) (lf 6107389979) (lf 6107389979)) (node (lf 8412634141899923931268) (lf 9298239987019668127816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1056861) (lf 97863514603532) (lf 1056861) (lf 1056861)) (node (lf 3326229) (lf 9003002015344788996178) (lf 3326229) (lf 3326229))) (node (node (lf 532513) (lf 7527172387765978988572) (lf 532513) (lf 532513)) (node (lf 8043708269824413548682) (lf 860285396368900132) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943787) (lf 7231952420594004721684) (lf 16040943787) (lf 16040943787)) (lf 3211601))) (node (node (node (lf 1006706695) (lf 1080977171206242382) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 8855355985369596788782) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 972858889278226440) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306077785) (lf 9002983975657512042532) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570453523) (lf 9298077826646756917264) (lf 5570453523) (lf 5570453523)) (node (lf 68723570745373) (lf 7600959378354602573878) (lf 68723570745373) (lf 68723570745373)) (node (lf 67626072694859) (lf 990910671452045320) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056383) (lf 9002920936257845018680) (lf 2056383) (lf 2056383))) (node (node (lf 51129237020685) (lf 963882476215304216) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023060679) (lf 9150666037728258162766) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 909834881834975244) (lf 1990887) (lf 1990887)) (lf 3227941)) (node (node (lf 10773348923200854310916) (lf 9298140883638609985564) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 761933) (lf 882810541734133802) (lf 761933) (lf 761933)) (node (lf 7449731119) (lf 882786897804951572) (lf 7449731119) (lf 7449731119)) (lf 3490139))) (node (node (node (lf 9740205138888510980100) (lf 7895909104260166680592) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93696104730989123407855638) (lf 136351925076026) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400518164) (lf 1098968476816801800) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445854497302812229816) (lf 9002893904764476096550) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10182728842672787832836) (lf 1080949679992307736) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564859) (lf 9150485886046581620800) (lf 1564859) (lf 1564859)) (node (lf 9224371956382669815962) (lf 990873288056143884) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056833) (lf 8117540273311982485564) (lf 1056833) (lf 1056833))) (node (node (lf 990879889489084564) (lf 1117024657037197336) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 48933166964745) (lf 105014500835336) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778560549) (lf 1098993765584617484) (lf 6778560549) (lf 6778560549)) (lf 3326259)) (node (node (lf 1515687) (lf 864791188308672556) (lf 1515687) (lf 1515687)) (node (lf 7449731147) (lf 122607895380024) (lf 7449731147) (lf 7449731147)) (node (lf 1990771) (lf 1098959680724336660) (lf 1990771) (lf 1990771)) (lf 3342697)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 4094009381) (lf 1117002666804314156) (lf 4094009381) (lf 4094009381)) (node (lf 925773) (lf 122610042863704) (lf 925773) (lf 925773)) (node (lf 13724918087124272316500) (lf 7231952429390097743908) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 81000833945388945089052676) (lf 105562780467216) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16711622839) (lf 117661435084876) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 101162049536008) (lf 5973401685) (lf 5973401685)) (node (lf 8389566557) (lf 9002983978956046925866) (lf 8389566557) (lf 8389566557))) (node (node (lf 963870385950048390) (lf 12482723864) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1663171) (lf 9298077857433082495048) (lf 1663171) (lf 1663171)) (node (lf 139103053766813) (lf 945847186716147724) (lf 139103053766813) (lf 139103053766813)) (node (lf 3227913) (lf 945864780378947654) (lf 3227913) (lf 3227913))) (node (node (lf 1564815) (lf 10469670940) (lf 1564815) (lf 1564815)) (node (lf 99740291179273090748661770) (lf 111063492804620) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282160193960349040712) (lf 6789149498030877360148) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342661))) (node (node (node (lf 4630585349) (lf 13423370312) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971431) (lf 1135026961187029036) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 120952453169160) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 882795693897973796) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706439) (lf 9150449830861283524624) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150619963546) (lf 131956025983066) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901657) (lf 945864778902454280) (lf 8120901657) (lf 8120901657)) (node (lf 1056891) (lf 846777891995222072) (lf 1056891) (lf 1056891))) (node (node (lf 14698127515) (lf 918839882200645656) (lf 14698127515) (lf 14698127515)) (node (lf 47833655336967) (lf 9150512914241415659596) (lf 47833655336967) (lf 47833655336967)) (node (lf 876647) (lf 891813885987192844) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 1098997064119681112) (lf 3375389) (lf 3375389))) (node (node (lf 105563922071696) (lf 8855337961075482624028) (lf 105563922071696) (lf 105563922071696)) (node (lf 1679437) (lf 909832139095752740) (lf 1679437) (lf 1679437)) (node (lf 1126030764498567338) (lf 8117396136133673811988) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3227987))) (node (node (node (lf 2617368583) (lf 9663873040) (lf 2617368583) (lf 2617368583)) (node (lf 11289920815357025861650) (lf 1080959575597416494) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135158293) (lf 747687700647411720) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943320) (lf 6789167522324991524902) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161191059) (lf 8855364976076177129488) (lf 14161191059) (lf 14161191059)) (node (lf 139101174472861) (lf 9150503894947532996662) (lf 139101174472861) (lf 139101174472861)) (node (lf 12765696388745191374874) (lf 1098999263142838280) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1958111) (lf 972878681561825336) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280084) (lf 113255335444504) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489772093634) (lf 1117010363385823316) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990819) (lf 107759119400972) (lf 1990819) (lf 1990819)) (lf 3162407)) (node (node (lf 125355399856260) (lf 12214255660) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132458639373) (lf 122606955855914) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194287) (lf 891794097059708948) (lf 16175194287) (lf 16175194287)) (lf 3408225))) (node (node (node (lf 1138699) (lf 819734300642869264) (lf 1138699) (lf 1138699)) (node (lf 135801968418983) (lf 113262583201856) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003847) (lf 828755793682972680) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 1098969576328986662) (lf 8389615707) (lf 8389615707))) (node (node (lf 85771907383428) (lf 100059182366744) (lf 85771907383428) (lf 85771907383428)) (node (lf 11806208975238779568160) (lf 9150503900445091135552) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8389369947) (lf 765702099425329164) (lf 8389369947) (lf 8389369947)) (node (lf 17249018097) (lf 1098981670956892220) (lf 17249018097) (lf 17249018097))) (node (node (lf 270363) (lf 864776894657429532) (lf 270363) (lf 270363)) (node (lf 4899512329) (lf 107764957872136) (lf 4899512329) (lf 4899512329)) (node (lf 134155788124324) (lf 120953259130892) (lf 134155788124324) (lf 134155788124324)) (lf 3359035)) (node (node (lf 32438747504683) (lf 1135007169977434156) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717255) (lf 891820491177246788) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332403) (lf 7453232293481722200100) (lf 8255332403) (lf 8255332403)) (lf 3260781)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 1117004865827602476) (lf 1433647) (lf 1433647)) (node (lf 7583899665) (lf 81365202731016) (lf 7583899665) (lf 7583899665)) (node (lf 1135043461982863588) (lf 828752498369429540) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 81000834017453136398098436) (lf 9664364560) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33539064487979) (lf 138552156323916) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901719) (lf 945859281344233480) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245789) (lf 9002839868166017318962) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 84628054252200188107210772) (lf 13825064984) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 97926681115941660810297348) (lf 9298086864632337252424) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 138553297944732) (lf 828755793682972684) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195149) (lf 8117540281008563880010) (lf 3195149) (lf 3195149))) (node (node (lf 2214830097) (lf 138548935098396) (lf 2214830097) (lf 2214830097)) (node (lf 113813212455051) (lf 882810540257738772) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925227) (lf 8117315071340380995604) (lf 1925227) (lf 1925227)) (lf 3293511))) (node (node (node (lf 2483200005) (lf 927847087293972544) (lf 2483200005) (lf 2483200005)) (node (lf 1433745) (lf 136351119769646) (lf 1433745) (lf 1433745)) (node (lf 1089988771729391762) (lf 765693303332175880) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 9002902910864219226148) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140957193) (lf 8855337954478412857360) (lf 1140957193) (lf 1140957193)) (node (lf 35738222026781) (lf 138554572243056) (lf 35738222026781) (lf 35738222026781)) (node (lf 14564376776) (lf 945866977925742600) (lf 14564376776) (lf 14564376776)) (node (lf 14093889000144529899582) (lf 7969876246530466807864) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 14698111115) (lf 918844280247222296) (lf 14698111115) (lf 14698111115)) (node (lf 56630687883271) (lf 1117004865827668044) (lf 56630687883271) (lf 56630687883271)) (node (lf 876579) (lf 990893079265738764) (lf 876579) (lf 876579)) (lf 3359007)) (node (node (lf 417827) (lf 8855355975473992138780) (lf 417827) (lf 417827)) (node (lf 5167996997) (lf 860280998456541222) (lf 5167996997) (lf 5167996997)) (node (lf 8389238829) (lf 7305757411287486660628) (lf 8389238829) (lf 8389238829)) (lf 3391829))) (node (node (node (lf 13355835527) (lf 918813493921251344) (lf 13355835527) (lf 13355835527)) (node (lf 133603213598867) (lf 109963377180726) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327403610181) (lf 846766893925957640) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775554745) (lf 7231952430489609371686) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161240211) (lf 85764859985944) (lf 14161240211) (lf 14161240211)) (node (lf 138551150198940) (lf 9298086854736732602422) (lf 138551150198940) (lf 138551150198940)) (node (lf 138003542139083) (lf 765693303332175884) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067577) (lf 7453367414664683094076) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186389) (lf 1135020364117164056) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486466157489704943750) (lf 1117024657037197396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852597349) (lf 108858631045132) (lf 7852597349) (lf 7852597349)) (lf 3244331)) (node (node (lf 10847144907794593103878) (lf 13690830892) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120960038027460) (lf 909832140035276850) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040911023) (lf 7969939277134040809492) (lf 16040911023) (lf 16040911023)) (lf 3539297))) (node (node (node (lf 5033271307) (lf 927820693310373904) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651826838) (lf 131954281152576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419557713690646) (lf 990885382684229640) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980599027) (lf 7969822195638356869162) (lf 16980599027) (lf 16980599027))) (node (node (lf 10470203524) (lf 113254932512792) (lf 10470203524) (lf 10470203524)) (node (lf 11806492703664705568800) (lf 9150512907644345892928) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 51133398229021) (lf 882795691481792524) (lf 51133398229021) (lf 51133398229021)) (node (lf 3162371) (lf 8117477227315245695044) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 85767544471580) (lf 1319067) (lf 1319067)) (node (lf 7047159881) (lf 120952453586952) (lf 7047159881) (lf 7047159881)) (node (lf 7047274535) (lf 6272631656766815633428) (lf 7047274535) (lf 7047274535)) (lf 3350935)) (node (node (lf 129205167055019) (lf 918839882200645676) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998050958) (lf 122608700686404) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662547) (lf 9002758795676143108132) (lf 16443662547) (lf 16443662547)) (lf 3482023))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 1053944578863022218) (lf 1135012667535654956) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 647241) (lf 122608834904134) (lf 647241) (lf 647241)) (node (lf 16846315699) (lf 7969759141945038684196) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624270987) (lf 1134986279256424464) (lf 13624270987) (lf 13624270987)) (node (lf 66524279136281) (lf 13422461000) (lf 66524279136281) (lf 66524279136281)) (node (lf 118211661586583) (lf 97863514603528) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 846770195413827626) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691175955) (lf 138546786959384) (lf 3691175955) (lf 3691175955)) (node (lf 9445602264933595545760) (lf 9150666030031676768320) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8389369933) (lf 990882084149297164) (lf 8389369933) (lf 8389369933)) (node (lf 3252619) (lf 8117540277710028996676) (lf 3252619) (lf 3252619))) (node (node (lf 1269911) (lf 1134992876326191132) (lf 1269911) (lf 1269911)) (node (lf 13490503876) (lf 105014366601228) (lf 13490503876) (lf 13490503876)) (node (lf 16577781959) (lf 7305649324896429572116) (lf 16577781959) (lf 16577781959)) (lf 3522881))) (node (node (node (lf 1335443) (lf 89620667007004) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 1135020364117164076) (lf 11745452199) (lf 11745452199)) (node (lf 50033483997203) (lf 101158827950088) (lf 50033483997203) (lf 50033483997203)) (node (lf 138555110105316) (lf 7969840206738331500580) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5301723143) (lf 138548129792016) (lf 5301723143) (lf 5301723143)) (node (lf 103916399583387) (lf 14362001492) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901717) (lf 891820483057057800) (lf 8120901717) (lf 8120901717)) (node (lf 141304224522429) (lf 9002902918560800620594) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6107144219) (lf 16643981336) (lf 6107144219) (lf 6107144219)) (node (lf 125907840311429) (lf 1135017065582329928) (lf 125907840311429) (lf 125907840311429)) (node (lf 1827031) (lf 990885382684229644) (lf 1827031) (lf 1827031)) (node (lf 3178773) (lf 8117540285406610391122) (lf 3178773) (lf 3178773))) (node (node (lf 270361) (lf 7600923335263932383260) (lf 270361) (lf 270361)) (node (lf 129206509461643) (lf 1098983322371915796) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449960491) (lf 765693307493105684) (lf 7449960491) (lf 7449960491)) (lf 3260747))) (node (node (node (lf 13221798021) (lf 1080976068271767619) (lf 13221798021) (lf 13221798021)) (node (lf 1974417) (lf 900815588623450158) (lf 1974417) (lf 1974417)) (node (lf 64327403610195) (lf 891794094777597960) (lf 64327403610195) (lf 64327403610195)) (node (lf 9150697582724241866934) (lf 9002956954059747770404) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 8043699229632225706000) (lf 3422724115) (lf 3422724115)) (node (lf 35738221912093) (lf 7600923349557583544374) (lf 35738221912093) (lf 35738221912093)) (node (lf 1794139) (lf 990907372917112840) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 8117459206319666413624) (lf 2105535) (lf 2105535))) (node (node (lf 18143888187405) (lf 1117002666804314136) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393167559) (lf 981897974504915022) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876163) (lf 972880879511109644) (lf 1876163) (lf 1876163)) (lf 3522847)) (node (node (lf 1351717) (lf 1134992876326518812) (lf 1351717) (lf 1351717)) (node (lf 6241755205) (lf 122606687420454) (lf 6241755205) (lf 6241755205)) (node (lf 13429788193593710182444) (lf 7748515297854340235284) (lf 13429788193593710182444) (lf 13429788193593710182444)) (lf 3359067))) (node (node (node (lf 13745036271623) (lf 702640709660016656) (lf 13745036271623) (lf 13745036271623)) (node (lf 8929061901273685835922) (lf 105565599039546) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 972867685371379720) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956054201) (lf 9002857875967457067046) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 46731190509587) (lf 927827290380009496) (lf 46731190509587) (lf 46731190509587)) (node (lf 516151) (lf 7527172407557188288576) (lf 516151) (lf 516151)) (node (lf 8191345281055680184474) (lf 909808493555515404) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034753) (lf 9002893916859104002108) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719763613) (lf 1080981565829988376) (lf 121508719763613) (lf 121508719763613)) (node (lf 40136939708425) (lf 105013292728328) (lf 40136939708425) (lf 40136939708425)) (node (lf 827429) (lf 1098989367538040844) (lf 827429) (lf 827429)) (lf 3162419)) (node (node (lf 15503646887) (lf 16107044908) (lf 15503646887) (lf 15503646887)) (node (lf 14765629636) (lf 882810542673657912) (lf 14765629636) (lf 14765629636)) (node (lf 8657969257) (lf 972858890352525332) (lf 8657969257) (lf 8657969257)) (lf 3211625)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 3020251173) (lf 963880277192015916) (lf 3020251173) (lf 3020251173)) (node (lf 7583948817) (lf 115461539561554) (lf 7583948817) (lf 7583948817)) (node (lf 68727597867123) (lf 801730900605157412) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 909820593553129611) (lf 8043564121643404345360) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1405189058732695576) (lf 138551887888456) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 9076798002144061472918) (lf 909828284765110280) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 909820590197129258) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 95663149137944) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 8043699260418551283784) (lf 680003) (lf 680003)) (node (lf 68725718556701) (lf 828753594659684364) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326211) (lf 9003002007648207601732) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 109961632350236) (lf 1237135) (lf 1237135)) (node (lf 50032947060747) (lf 107764957872140) (lf 50032947060747) (lf 50032947060747)) (node (lf 66528037642343) (lf 8117306064141126238228) (lf 66528037642343) (lf 66528037642343)) (lf 3227973))) (node (node (node (lf 872488965) (lf 100060054863916) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 136347495596076) (lf 16040452263) (lf 16040452263)) (node (lf 102158438002440724053245970) (lf 111055640559624) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 7748515306650433257508) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745239183) (lf 7527136352371890192400) (lf 11745239183) (lf 11745239183)) (node (lf 7010609527555859234970) (lf 16912449620) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 66526426865689) (lf 990899676335603720) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153060609606779068) (lf 1098976173398753330) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10537361555) (lf 927841584031383576) (lf 10537361555) (lf 10537361555)) (node (lf 1026930679425286276) (lf 927853679062138956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1585337443753328672) (lf 1098976173398310924) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3375385) (lf 1098993765584797778) (lf 3375385) (lf 3375385))) (node (node (lf 10805813393) (lf 7600959364060951412764) (lf 10805813393) (lf 10805813393)) (node (lf 8634004080183119200394) (lf 882810541331480612) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 7453313349478921994260) (lf 16846250187) (lf 16846250187)) (lf 3244369))) (node (node (node (lf 1543577607) (lf 119852807913507) (lf 1543577607) (lf 1543577607)) (node (lf 32439284424723) (lf 927837186387722286) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132995624981) (lf 990873288056143880) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306077753) (lf 990882084955062308) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 927820693713305616) (lf 10134659219) (lf 10134659219)) (node (lf 106115557187741) (lf 8855337975369133785142) (lf 106115557187741) (lf 106115557187741)) (node (lf 50033349713947) (lf 118754235842568) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023663) (lf 7969939296925250109496) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569877) (lf 1080976068271767576) (lf 51131384569877) (lf 51131384569877)) (node (lf 118210990497927) (lf 9298239990318203011150) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 945863679390810124) (lf 1990891) (lf 1990891)) (lf 3260709)) (node (node (lf 1315106069256880132) (lf 9298275991627431346204) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6241755149) (lf 891817740988891178) (lf 6241755149) (lf 6241755149)) (node (lf 16175194347) (lf 9002893894868871446548) (lf 16175194347) (lf 16175194347)) (lf 3539291))) (node (node (node (lf 9740205143286557491204) (lf 8043483056850111528976) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93696104730989123407757334) (lf 138550948364346) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 828753594659684360) (lf 1761367) (lf 1761367)) (node (lf 1121531563521802424) (lf 7453376409769309945894) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10182981044251920580612) (lf 1116978477548142616) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564855) (lf 7600977398250670227520) (lf 1564855) (lf 1564855)) (node (lf 1810525) (lf 81370839941132) (lf 1810525) (lf 1810525)) (node (lf 17249050873) (lf 972880880585080892) (lf 17249050873) (lf 17249050873))) (node (node (lf 990895282853224602) (lf 1135039055815114776) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 57729259986953) (lf 105014769303560) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 990910671452045324) (lf 16443547845) (lf 16443547845)) (lf 3424567)) (node (node (lf 1515685) (lf 900819985864507436) (lf 1515685) (lf 1515685)) (node (lf 5302214671) (lf 882810542942093372) (lf 5302214671) (lf 5302214671)) (node (lf 7852679251) (lf 6272640672762163413028) (lf 7852679251) (lf 7852679251)) (lf 3178861)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 3020201997) (lf 927853678659469356) (lf 3020201997) (lf 3020201997)) (node (lf 630801) (lf 122610311299164) (lf 630801) (lf 630801)) (node (lf 13724936101522781798484) (lf 7305739405685070168100) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 81000834017446539126980612) (lf 109960827043856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711688377) (lf 119860458373196) (lf 16711688377) (lf 16711688377)) (node (lf 48934106603593) (lf 1098979471933243400) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389566525) (lf 990885383489945642) (lf 8389566525) (lf 8389566525))) (node (node (lf 31337759285257) (lf 12885426200) (lf 31337759285257) (lf 31337759285257)) (node (lf 1728707) (lf 927851480038883400) (lf 1728707) (lf 1728707)) (node (lf 139103053652125) (lf 972868784883023884) (lf 139103053652125) (lf 139103053652125)) (node (lf 3293449) (lf 972886378143219782) (lf 3293449) (lf 3293449))) (node (node (lf 1826959) (lf 119857237147676) (lf 1826959) (lf 1826959)) (node (lf 99740291233316286277107722) (lf 12818645004) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282196222757368004680) (lf 6936723450620822208532) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 16107462768) (lf 1409392645) (lf 1409392645)) (node (lf 131403384971407) (lf 105564793733166) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605092909203) (lf 6979420168) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 9002893903664964468772) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892968591) (lf 7527172381168909221904) (lf 13892968591) (lf 13892968591)) (node (lf 9224227823600260169882) (lf 136354072559706) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526426767385) (lf 972886377069330440) (lf 66526426767385) (lf 66526426767385)) (node (lf 1056887) (lf 9002857885863061717048) (lf 1056887) (lf 1056887))) (node (node (lf 12550627475) (lf 927847081589604376) (lf 12550627475) (lf 12550627475)) (node (lf 56629748359175) (lf 963882476215369804) (lf 56629748359175) (lf 56629748359175)) (node (lf 942183) (lf 909828284765110284) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 1098999263142936668) (lf 3391773) (lf 3391773))) (node (node (lf 303139) (lf 9298059818845317169180) (lf 303139) (lf 303139)) (node (lf 5167996997) (lf 105014367158308) (lf 5167996997) (lf 5167996997)) (node (lf 8389533773) (lf 828743702276407316) (lf 8389533773) (lf 8389533773)) (lf 3277139))) (node (node (node (lf 4764852231) (lf 819734300642705424) (lf 4764852231) (lf 4764852231)) (node (lf 102816619585683) (lf 1116988373153251374) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076869) (lf 765702099425329160) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445950812216) (lf 765703203097755686) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013723795) (lf 9150512881256066826256) (lf 12013723795) (lf 12013723795)) (node (lf 105565801365660) (lf 927841584434233398) (lf 105565801365660) (lf 105565801365660)) (node (lf 12765696388745191309338) (lf 134148204068872) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1958079) (lf 9002983986652628320312) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280076) (lf 963883575726948376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7896134315035445444742) (lf 1080983764853276756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8929278100447367282850) (lf 1098986069003108364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260711)) (node (node (lf 1368103) (lf 12482723884) (lf 1368103) (lf 1368103)) (node (lf 5167947789) (lf 1098983323848310826) (lf 5167947789) (lf 5167947789)) (node (lf 16040943823) (lf 9002902902068126203924) (lf 16040943823) (lf 16040943823)) (lf 3440993))) (node (node (node (lf 1006739467) (lf 864770297587662864) (lf 1006739467) (lf 1006739467)) (node (lf 7010591510958326464662) (lf 12885590080) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419557713788998) (lf 846770192460890120) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389615675) (lf 9002812842170206535722) (lf 8389615675) (lf 8389615675))) (node (node (lf 10470203538) (lf 105557411594264) (lf 10470203538) (lf 10470203538)) (node (lf 11806492703664705601592) (lf 9298077853035035983936) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6241869853) (lf 801730896981164044) (lf 6241869853) (lf 6241869853)) (node (lf 17249018049) (lf 7969885260326791331908) (lf 17249018049) (lf 17249018049))) (node (node (lf 270359) (lf 900805692213264412) (lf 270359) (lf 270359)) (node (lf 57730333745221) (lf 108864469516296) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 1098999263142838284) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 90068884478223274941366282) (lf 900822184887795756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813078204559) (lf 909834889686761540) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 7748380198661611896868) (lf 7718199347) (lf 7718199347)) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 10939924496) (lf 1335431) (lf 1335431)) (node (lf 11142112669538808283150) (lf 1135019264605519916) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 925713) (lf 90162369495048) (lf 925713) (lf 925713)) (node (lf 1135043461982863588) (lf 9002839860469435924516) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154255887) (lf 117657408552976) (lf 3154255887) (lf 3154255887)) (node (lf 94905178124558541550600218) (lf 13825114190) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401625) (lf 972880879511109640) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245757) (lf 846774593460338738) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84628054252200188107210760) (lf 688152) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 97926681115943859833552900) (lf 963880277192114248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1135028616763637916) (lf 846770192460890124) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3244301) (lf 972888577166475338) (lf 3244301) (lf 3244301))) (node (node (lf 4362346525) (lf 8855256896282189807644) (lf 4362346525) (lf 4362346525)) (node (lf 129207314784459) (lf 909832138022010900) (lf 129207314784459) (lf 129207314784459)) (node (lf 909419) (lf 9002758786880050085908) (lf 909419) (lf 909419)) (lf 3342663))) (node (node (node (lf 4630683653) (lf 918844280247222307) (lf 4630683653) (lf 4630683653)) (node (lf 1974447) (lf 6863008546213539004462) (lf 1974447) (lf 1974447)) (node (lf 1089990970752647314) (lf 801722100888010760) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 909817291662245924) (lf 16577880247) (lf 16577880247))) (node (node (lf 2214731785) (lf 9298059812248247402512) (lf 2214731785) (lf 2214731785)) (node (lf 68723839311931) (lf 138555109113976) (lf 68723839311931) (lf 68723839311931)) (node (lf 16644776150) (lf 972888576092618760) (lf 16644776150) (lf 16644776150)) (node (lf 2105595) (lf 8117450199120411656248) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 927851479636181016) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768226848834) (lf 1135019264605585484) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 106994141370981130044981282) (lf 101162049536012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159)) (node (node (lf 1351843) (lf 9298077833243826683932) (lf 1351843) (lf 1351843)) (node (lf 42336231399437) (lf 860285396503117862) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594113032268) (lf 7453331363877431509012) (lf 13429788193594113032268) (lf 13429788193594113032268)) (lf 3424597))) (node (node (node (lf 11208417415) (lf 79170474541072) (lf 11208417415) (lf 11208417415)) (node (lf 837769598262853778) (lf 112162400469046) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972254741) (lf 882795691481792520) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775325369) (lf 7969822193439333613606) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161436819) (lf 10469212184) (lf 14161436819) (lf 14161436819)) (node (lf 138551351550108) (lf 9150666024534118629430) (lf 138551351550108) (lf 138551351550108)) (node (lf 121510733373595) (lf 828743699054886924) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056893) (lf 7748515319844572790844) (lf 1056893) (lf 1056893))) (node (node (lf 121506572230805) (lf 117653516222488) (lf 121506572230805) (lf 121506572230805)) (node (lf 1646665) (lf 1135039055815114836) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1098987168514752524) (lf 7047258181) (lf 7047258181)) (lf 3309867)) (node (node (lf 10847144912192639614982) (lf 13825065004) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120960038027460) (lf 945860937054306354) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040714415) (lf 8117513229723985657876) (lf 16040714415) (lf 16040714415)) (lf 3162467))) (node (node (node (lf 2885804043) (lf 79170474704912) (lf 2885804043) (lf 2885804043)) (node (lf 9076653868811560468630) (lf 136352327729216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 93465468026888) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599019) (lf 828755796904312874) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 5637505048) (lf 1237015) (lf 1237015)) (node (lf 12953559225) (lf 9298086860234290741312) (lf 12953559225) (lf 12953559225)) (node (lf 68725718605853) (lf 891802890870751244) (lf 68725718605853) (lf 68725718605853)) (node (lf 3187075) (lf 7969939303522319876164) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 963856087935975452) (lf 1319063) (lf 1319063)) (node (lf 5973286921) (lf 12818645000) (lf 5973286921) (lf 5973286921)) (node (lf 7449927751) (lf 6567779561946705330196) (lf 7449927751) (lf 7449927751)) (lf 3375425)) (node (node (lf 129205167022219) (lf 927847081589604396) (lf 129205167022219) (lf 129205167022219)) (node (lf 1071978770998018190) (lf 1098986074036666436) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662515) (lf 6789167521225479897124) (lf 16443662515) (lf 16443662515)) (lf 3178869))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 8633913991695749628042) (lf 918844280247222316) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583948873) (lf 1098987173548294214) (lf 7583948873) (lf 7583948873)) (node (lf 16309182643) (lf 8117333094534983532580) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476885643) (lf 7527055287578597376016) (lf 11476885643) (lf 11476885643)) (node (lf 66524816023577) (lf 119860189937736) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798002144061571270) (lf 1098976173398310920) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250203) (lf 7748515309948968140842) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 11677319192) (lf 5838921751) (lf 5838921751)) (node (lf 565315) (lf 9298239982621621616704) (lf 565315) (lf 565315)) (node (lf 6241755165) (lf 90166933094412) (lf 6241755165) (lf 6241755165)) (node (lf 3285391) (lf 972885278631592004) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 100066027552796) (lf 1269903) (lf 1269903)) (node (lf 14497161414) (lf 105014769303564) (lf 14497161414) (lf 14497161414)) (node (lf 16577781927) (lf 7453223277486374420500) (lf 16577781927) (lf 16577781927)) (lf 3547567))) (node (node (node (lf 1597587) (lf 927831143905607708) (lf 1597587) (lf 1597587)) (node (lf 11745452175) (lf 117653516222508) (lf 11745452175) (lf 11745452175)) (node (lf 63228026216531) (lf 103358119641096) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 8117414159328276348964) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 7084369458605781860368) (lf 5301985295) (lf 5301985295)) (node (lf 138001394393259) (lf 14630469716) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973385241) (lf 909834881834975240) (lf 5973385241) (lf 5973385241)) (node (lf 139104664395965) (lf 909824988243640370) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6107127827) (lf 16912449560) (lf 6107127827) (lf 6107127827)) (node (lf 1026932878649893058) (lf 8855401035659521736776) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1827023) (lf 93465468026892) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 9002984000946279481426) (lf 3277077) (lf 3277077))) (node (node (lf 4362346513) (lf 864776895999770652) (lf 4362346513) (lf 4362346513)) (node (lf 129207314768011) (lf 860278799299035172) (lf 129207314768011) (lf 129207314768011)) (node (lf 7181262891) (lf 9002776801278559600660) (lf 7181262891) (lf 7181262891)) (lf 3293515))) (node (node (node (lf 107763146588293) (lf 1135019264605519939) (lf 107763146588293) (lf 107763146588293)) (node (lf 16174817425) (lf 7600977388355065577518) (lf 16174817425) (lf 16174817425)) (node (lf 48933972369429) (lf 909808493555515400) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 8117540260117842952228) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 8855355968876922372112) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311917) (lf 8855301946572114755638) (lf 68723839311917) (lf 68723839311917)) (node (lf 51133398278219) (lf 115455700910088) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 7969903268128231079992) (lf 2056439) (lf 2056439))) (node (node (lf 51129505521677) (lf 927853678659469336) (lf 51129505521677) (lf 51129505521677)) (node (lf 127007486189767) (lf 1080977167783460942) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876131) (lf 103361072824332) (lf 1876131) (lf 1876131)) (lf 3178789)) (node (node (lf 1315075282931302404) (lf 8855419025868775440412) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 630853) (lf 1098983323579875366) (lf 630853) (lf 630853)) (node (lf 1957999) (lf 7969876226739257507860) (lf 1957999) (lf 1957999)) (lf 3391835))) (node (node (node (lf 40133852274697) (lf 85771570872336) (lf 40133852274697) (lf 40133852274697)) (node (lf 1499191) (lf 12482936890) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 990882084149297160) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284696) (lf 7748515307749944885286) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46731190542357) (lf 85767544340504) (lf 46731190542357) (lf 46731190542357)) (node (lf 516143) (lf 7600959383852160712768) (lf 516143) (lf 516143)) (node (lf 9224371956933029675162) (lf 945837291111350284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 909830485801779260) (lf 1056881) (lf 1056881))) (node (node (lf 121508719730837) (lf 1117010363385823256) (lf 121508719730837) (lf 121508719730837)) (node (lf 7047028807) (lf 105014366601224) (lf 7047028807) (lf 7047028807)) (node (lf 7852564549) (lf 990907372917112844) (lf 7852564549) (lf 7852564549)) (lf 3227955)) (node (node (lf 8486322024707295297670) (lf 16643981356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 891817741928415288) (lf 1695823) (lf 1695823)) (node (lf 925801) (lf 9002983966861419020308) (lf 925801) (lf 925801)) (lf 3228009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094009387) (lf 981894675969933356) (lf 4094009387) (lf 4094009387)) (node (lf 630857) (lf 122609640210514) (lf 630857) (lf 630857)) (node (lf 68727597867093) (lf 9002812838871671652388) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 24740957921293) (lf 100065222246416) (lf 24740957921293) (lf 24740957921293)) (node (lf 12953526455) (lf 113263388508236) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 972878680487821320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615733) (lf 945849387216158762) (lf 8389615733) (lf 8389615733))) (node (node (lf 14429642887) (lf 1116988373152940056) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 8855355999663247949896) (lf 1614019) (lf 1614019)) (node (lf 139103053766861) (lf 846767993437601804) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178761) (lf 1098986069003403332) (lf 3178761) (lf 3178761))) (node (node (lf 1564823) (lf 112160655638556) (lf 1564823) (lf 1564823)) (node (lf 50033081278475) (lf 108856349286412) (lf 50033081278475) (lf 50033081278475)) (node (lf 66528037642313) (lf 738671709728833556) (lf 66528037642313) (lf 66528037642313)) (lf 3260741))) (node (node (node (lf 1409359877) (lf 113260637044780) (lf 1409359877) (lf 1409359877)) (node (lf 16040452239) (lf 138546787287084) (lf 16040452239) (lf 16040452239)) (node (lf 102158438020455122562727954) (lf 115454223941640) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 7969876235535350530084) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892722831) (lf 7600923328666862616592) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150620029098) (lf 131955757547606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901705) (lf 107759119400968) (lf 8120901705) (lf 8120901705)) (node (lf 1139548161054572732) (lf 7231970454783723536440) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10537361547) (lf 1080963973643681816) (lf 10537361547) (lf 10537361547)) (node (lf 1026932878448541828) (lf 8043708269816829296716) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843877) (lf 846777889042399244) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 990910672257384536) (lf 3424537) (lf 3424537))) (node (node (lf 12953329821) (lf 900805693018800156) (lf 12953329821) (lf 12953329821)) (node (lf 8634058123378647646346) (lf 891802890870972452) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250155) (lf 7748461254658811691028) (lf 16846250155) (lf 16846250155)) (lf 3293521))) (node (node (node (lf 2617319431) (lf 702640708586242064) (lf 2617319431) (lf 2617319431)) (node (lf 63225878437907) (lf 963865983540953134) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327135158341) (lf 81370839941128) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305946681) (lf 9003001990056021557284) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10403094675) (lf 7896134284241535614992) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472891) (lf 9150485880549023481910) (lf 139101174472891) (lf 139101174472891)) (node (lf 12765696388745191374922) (lf 1098997064119549960) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2023647) (lf 9002956965054864048184) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569869) (lf 1117004865827602456) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023109831) (lf 981902372551442516) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925283) (lf 972885277557686284) (lf 1925283) (lf 1925283)) (lf 3309861)) (node (node (lf 10773348923200854310916) (lf 11677319212) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 630797) (lf 909832139498405930) (lf 630797) (lf 630797)) (node (lf 16175194343) (lf 7969885233938512265236) (lf 16175194343) (lf 16175194343)) (lf 3318163))) (node (node (node (lf 9740205143287027277830) (lf 783705503087034384) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101717107957911) (lf 109964048269376) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106587207) (lf 846767993437601800) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315055288) (lf 9002956955159259398182) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10182981046450943836164) (lf 1134992876326060056) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564847) (lf 918839882737614912) (lf 1564847) (lf 1564847)) (node (lf 6241869909) (lf 1098959680723648524) (lf 6241869909) (lf 6241869909)) (node (lf 17249050865) (lf 9002983988851651575868) (lf 17249050865) (lf 17249050865))) (node (node (lf 990895282651873428) (lf 10469343260) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5973286981) (lf 105015306240008) (lf 5973286981) (lf 5973286981)) (node (lf 16443547813) (lf 118754235842572) (lf 16443547813) (lf 16443547813)) (lf 3211577)) (node (node (lf 12349391012) (lf 1080963973643681836) (lf 12349391012) (lf 12349391012)) (node (lf 7449731143) (lf 103361072848956) (lf 7449731143) (lf 7449731143)) (node (lf 7852679219) (lf 6936723459416915230756) (lf 7852679219) (lf 7852679219)) (lf 3195245)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 4094009357) (lf 112155823800364) (lf 4094009357) (lf 4094009357)) (node (lf 925769) (lf 134153237332072) (lf 925769) (lf 925769)) (node (lf 139104933028083) (lf 7748461263454904713252) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 81000834017453136398098442) (lf 112159850332176) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 136352328261814) (lf 131955086458956) (lf 136352328261814) (lf 136352328261814)) (node (lf 48934106603545) (lf 882808885621522440) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389369917) (lf 1098971775352242218) (lf 8389369917) (lf 8389369917))) (node (node (lf 48929945329673) (lf 13422362648) (lf 48929945329673) (lf 48929945329673)) (node (lf 1613893) (lf 8043708267617806041160) (lf 1613893) (lf 1613893)) (node (lf 138553297944780) (lf 91266444738572) (lf 138553297944780) (lf 138553297944780)) (node (lf 3326217) (lf 1098987168515031110) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627507527822) (lf 131951865233436) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416455883) (lf 14966128652) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196226605860044872) (lf 7231871355800711905300) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3211591))) (node (node (node (lf 2483134469) (lf 837769590745808950) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 11677630510) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970954113218) (lf 134148203315208) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 7453376408669798318116) (lf 16712130775) (lf 16712130775))) (node (node (lf 7600842263877932630150) (lf 7600959357463881646096) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1548349) (lf 138553095848026) (lf 1548349) (lf 1548349)) (node (lf 136903762043081) (lf 108858631045128) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007735) (lf 7453367412465659838520) (lf 1007735) (lf 1007735))) (node (node (lf 14698111123) (lf 1080969471201902616) (lf 14698111123) (lf 14698111123)) (node (lf 56630687948871) (lf 981896874993287244) (lf 56630687948871) (lf 56630687948871)) (node (lf 843811) (lf 945857082320945164) (lf 843811) (lf 843811)) (lf 3490077)) (node (node (lf 319523) (lf 918820091528314908) (lf 319523) (lf 319523)) (node (lf 630859) (lf 122606553202724) (lf 630859) (lf 630859)) (node (lf 8389533741) (lf 9002839851673342902292) (lf 8389533741) (lf 8389533741)) (lf 3293523))) (node (node (node (lf 4765048839) (lf 864770297587499024) (lf 4765048839) (lf 4765048839)) (node (lf 133603213631667) (lf 1135002771931168814) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672078421) (lf 801730896981164040) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955258445145505848) (lf 9002812839971183280166) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161207443) (lf 981863889644453904) (lf 14161207443) (lf 14161207443)) (node (lf 138551351550138) (lf 8855364996966898057270) (lf 138551351550138) (lf 138551351550138)) (node (lf 121510733439179) (lf 738671705165299724) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445859000902036996286) (lf 9003002001051137835064) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663780156267462668) (lf 1080977167783411736) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486430125394151096454) (lf 1117012562409111636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 909835981346619404) (lf 1876069) (lf 1876069)) (lf 3309863)) (node (node (lf 30239724199943) (lf 12885426220) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241755149) (lf 882810542271004722) (lf 6241755149) (lf 6241755149)) (node (lf 16040943791) (lf 909808495569223700) (lf 16040943791) (lf 16040943791)) (lf 3490145))) (node (node (node (lf 1812045835) (lf 900799095143497744) (lf 1812045835) (lf 1812045835)) (node (lf 9076653869361651925158) (lf 117660629778496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12617969311018801217558) (lf 882798990016725000) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8255266907) (lf 6936804527508742930474) (lf 8255266907) (lf 8255266907))) (node (node (lf 10000416900) (lf 109955994976280) (lf 10000416900) (lf 10000416900)) (node (lf 96718788228421268288241696) (lf 927847081992372288) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 51133398294605) (lf 828752495148040204) (lf 51133398294605) (lf 51133398294605)) (node (lf 17248952513) (lf 891820485338775620) (lf 17248952513) (lf 17248952513))) (node (node (lf 221207) (lf 918820090991181852) (lf 221207) (lf 221207)) (node (lf 48933166948361) (lf 111063492804616) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 134148204068876) (lf 7449944167) (lf 7449944167)) (lf 3506491)) (node (node (lf 90068884532266470469812234) (lf 918836583665713196) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071978770998051014) (lf 945863686705791044) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577896691) (lf 7969741127546529169444) (lf 16577896691) (lf 16577896691)) (lf 3342701)))) (node (node (node (node (lf 1204363) (lf 864780748316999696) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852390) (lf 113255335444524) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12396716463577138528272) (lf 91262015340552) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 138555110105330) (lf 7305757420083579682852) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5301739535) (lf 119856431841296) (lf 5301739535) (lf 5301739535)) (node (lf 103916399648939) (lf 131955220676686) (lf 103916399648939) (lf 103916399648939)) (node (lf 48934106505241) (lf 990895278289027080) (lf 48934106505241) (lf 48934106505241)) (node (lf 139105067049149) (lf 7969876243231931924530) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269787) (lf 14362001432) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 981894675970031688) (lf 125907840344261) (lf 125907840344261)) (node (lf 1135028616763637916) (lf 882798990016725004) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3260685) (lf 9002983996548232970314) (lf 3260685) (lf 3260685))) (node (node (lf 270365) (lf 9150404801462079504412) (lf 270365) (lf 270365)) (node (lf 120410282221707) (lf 945860935041040404) (lf 120410282221707) (lf 120410282221707)) (node (lf 1007723) (lf 6789167512429386874900) (lf 1007723) (lf 1007723)) (lf 3162443))) (node (node (node (lf 4630814725) (lf 109956800512035) (lf 4630814725) (lf 4630814725)) (node (lf 12953444497) (lf 7084369475098456277038) (lf 12953444497) (lf 12953444497)) (node (lf 8929206034056095482002) (lf 828743699054886920) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 7969939285930133831716) (lf 16577781975) (lf 16577781975))) (node (node (lf 10738606222) (lf 7600977371862391160848) (lf 10738606222) (lf 10738606222)) (node (lf 33539064438813) (lf 9150422830154240180278) (lf 33539064438813) (lf 33539064438813)) (node (lf 136354006221000) (lf 111057654333448) (lf 136354006221000) (lf 136354006221000)) (node (lf 2105591) (lf 882806689014251576) (lf 2105591) (lf 2105591))) (node (node (lf 8043618171440365453450) (lf 109956800512024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98530627489893313900199942) (lf 9298140910026889052236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892581) (lf 1098979471933243404) (lf 1892581) (lf 1892581)) (lf 3440927)) (node (node (lf 1368227) (lf 927827290783072284) (lf 1368227) (lf 1368227)) (node (lf 6241755211) (lf 860288695038050342) (lf 6241755211) (lf 6241755211)) (node (lf 13429734147099646853164) (lf 7969840197942238478356) (lf 13429734147099646853164) (lf 13429734147099646853164)) (lf 3490133))) (node (node (node (lf 13355901063) (lf 963849490866044944) (lf 13355901063) (lf 13355901063)) (node (lf 1089973376620322978) (lf 12214501430) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327403610133) (lf 891802890870751240) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303956283609) (lf 828753597881057318) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 7748434236364146507923) (lf 819740897712504856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 7379562422871689527354) (lf 1564735) (lf 1564735)) (node (lf 138003407855819) (lf 846758097832804364) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067521) (lf 7969876248729490063420) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719730843) (lf 131948912214040) (lf 121508719730843) (lf 121508719730843)) (node (lf 4899528773) (lf 9298276025712291807322) (lf 4899528773) (lf 4899528773)) (node (lf 7047258149) (lf 972888576092618764) (lf 7047258149) (lf 7047258149)) (lf 3391789)) (node (node (lf 12282355879) (lf 688172) (lf 12282355879) (lf 12282355879)) (node (lf 13758972100) (lf 105015306682418) (lf 13758972100) (lf 13758972100)) (node (lf 8855513644349823500462) (lf 945837292588253204) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260771))) (node (node (node (lf 5033287691) (lf 981863889644126224) (lf 5033287691) (lf 5033287691)) (node (lf 1515577) (lf 138551351017536) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 846774590507466760) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599003) (lf 9002839863767970807850) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910035) (lf 117653515894808) (lf 1677910035) (lf 1677910035)) (node (lf 141300197728441) (lf 981890277923520576) (lf 141300197728441) (lf 141300197728441)) (node (lf 6241820749) (lf 909817289648668684) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 8117513256112264724548) (lf 3195139) (lf 3195139))) (node (node (lf 1319055) (lf 981870486713892892) (lf 1319055) (lf 1319055)) (node (lf 7047028745) (lf 14966128648) (lf 7047028745) (lf 7047028745)) (node (lf 6912794663) (lf 6789140490831622602772) (lf 6912794663) (lf 6912794663)) (lf 3408193)) (node (node (lf 837765199679471754) (lf 105558753935404) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092016033906830) (lf 909835989198389318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 6936741473815424745508) (lf 16577880275) (lf 16577880275)) (lf 3277173))))) (node (node (node (node (node (lf 90119) (lf 3506553) (lf 90119) (lf 90119)) (node (lf 33538124898341) (lf 927851479636181036) (lf 33538124898341) (lf 33538124898341)) (node (lf 925775) (lf 111063493050442) (lf 925775) (lf 925775)) (node (lf 9224480056519836713138) (lf 765702103586127908) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624369291) (lf 7600842263873569800208) (lf 13624369291) (lf 13624369291)) (node (lf 1405158271937331224) (lf 131954818023496) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 8191327264458147414166) (lf 846777889042399240) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250171) (lf 882798992432857130) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 819750793317302296) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 7600977402648716738632) (lf 581699) (lf 581699)) (node (lf 8389369885) (lf 1098968476816801804) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 9002983993249698086980) (lf 3293443) (lf 3293443))) (node (node (lf 1564827) (lf 102265050841116) (lf 1564827) (lf 1564827)) (node (lf 14497161412) (lf 105015306240012) (lf 14497161412) (lf 14497161412)) (node (lf 15503777959) (lf 7748371182666264117268) (lf 15503777959) (lf 15503777959)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 1335340) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 119852807913516) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020456222141603906) (lf 107756703023112) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147507) (lf 846766896878944292) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956875) (lf 9150404794865009737744) (lf 9731956875) (lf 9731956875)) (node (lf 102816351084699) (lf 16107044948) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426865737) (lf 945863679390810120) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153060609606975708) (lf 9002920932959310135346) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107127819) (lf 900819985864507416) (lf 6107127819) (lf 6107127819)) (node (lf 918844288368394372) (lf 9150548940839411433544) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 761945) (lf 1098971775351734284) (lf 761945) (lf 761945)) (node (lf 3293461) (lf 990907373722501202) (lf 3293461) (lf 3293461))) (node (node (lf 270353) (lf 8855301932278463594524) (lf 270353) (lf 270353)) (node (lf 8634058124478226456770) (lf 860280998322323492) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 6936804515414115024916) (lf 16040943819) (lf 16040943819)) (lf 3342667))) (node (node (node (lf 1105927) (lf 113255335444515) (lf 1105927) (lf 1105927)) (node (lf 131954281660560) (lf 918829987132964910) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995625029) (lf 945837291111350280) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393833) (lf 972867686445547556) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570256915) (lf 9150503874056812068880) (lf 5570256915) (lf 5570256915)) (node (lf 68723839311901) (lf 7527172402059630149686) (lf 68723839311901) (lf 68723839311901)) (node (lf 67626206978131) (lf 1098993765584617480) (lf 67626206978131) (lf 67626206978131)) (node (lf 2056431) (lf 8117477220718175928376) (lf 2056431) (lf 2056431))) (node (node (lf 33537050976269) (lf 112155823800344) (lf 33537050976269) (lf 33537050976269)) (node (lf 113812943986823) (lf 1117005965339295822) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925351) (lf 1098981670956531724) (lf 1925351) (lf 1925351)) (lf 3195173)) (node (node (lf 1315106069726666786) (lf 9150566931048665137180) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 5167947789) (lf 860285396771553322) (lf 5167947789) (lf 5167947789)) (node (lf 7584210991) (lf 8117450179329202356244) (lf 7584210991) (lf 7584210991)) (lf 3440987))) (node (node (node (lf 9739988966106397196292) (lf 702640712344371216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31339772796967) (lf 131953878499386) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 90166933094408) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153058410315284664) (lf 7969876236634862157862) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46730922074117) (lf 981870486713761816) (lf 46730922074117) (lf 46730922074117)) (node (lf 1581247) (lf 8855337980866691924032) (lf 1581247) (lf 1581247)) (node (lf 9224371956933029609626) (lf 972858889278226444) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969217) (lf 945859282820808764) (lf 8657969217) (lf 8657969217))) (node (node (lf 846764701413228692) (lf 1135026961187029016) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4899528713) (lf 122606552645640) (lf 4899528713) (lf 4899528713)) (node (lf 7852564517) (lf 115455700910092) (lf 7852564517) (lf 7852564517)) (lf 3277107)) (node (node (lf 1368229) (lf 16912449580) (lf 1368229) (lf 1368229)) (node (lf 5302214727) (lf 105015709335608) (lf 5302214727) (lf 5302214727)) (node (lf 17181843694) (lf 990873288862040084) (lf 17181843694) (lf 17181843694)) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 3020251149) (lf 1080973869248479276) (lf 3020251149) (lf 3020251149)) (node (lf 7583932489) (lf 1098993770618060882) (lf 7583932489) (lf 7583932489)) (node (lf 112434676557187077582389332) (lf 6936804524210208047140) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 42334217805837) (lf 102264245534736) (lf 42334217805837) (lf 42334217805837)) (node (lf 136902151184567) (lf 13690896460) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 990893079265738760) (lf 1777753) (lf 1777753)) (node (lf 8658067573) (lf 8117540263416377835562) (lf 8658067573) (lf 8658067573))) (node (node (lf 14429905047) (lf 12214255640) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 9150503904843137646664) (lf 1630403) (lf 1630403)) (node (lf 121510733389981) (lf 891803990382395404) (lf 121510733389981) (lf 121510733389981)) (node (lf 3211529) (lf 9002920943954426413126) (lf 3211529) (lf 3211529))) (node (node (lf 1826967) (lf 113260167282716) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385855918146) (lf 108864469516300) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13282196226605860044900) (lf 9002749779680795328532) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293509))) (node (node (node (lf 2483101701) (lf 11678277678) (lf 2483101701) (lf 2483101701)) (node (lf 96218744414351) (lf 1117010363385823276) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222074355730) (lf 118753161478152) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 8117450188125295378468) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 8855301925681393827856) (lf 13892706443) (lf 13892706443)) (node (lf 9224227824150620029082) (lf 136353804124246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973286937) (lf 1098986069003108360) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609204125884) (lf 7969840217733447778360) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12550643867) (lf 900825483422728216) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 8855365009061525962828) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 882806686598234124) (lf 876645) (lf 876645)) (node (lf 3490073) (lf 9003002018643323879512) (lf 3490073) (lf 3490073))) (node (node (lf 12953329809) (lf 8043681221830785957916) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 891817740586237988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 7969822183543728963604) (lf 15772246187) (lf 15772246187)) (lf 3162451))) (node (node (node (lf 4764803079) (lf 79167790186512) (lf 4764803079) (lf 4764803079)) (node (lf 11289920813158002606098) (lf 981880382318870574) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 46734814781461) (lf 1098959680723648520) (lf 46734814781461) (lf 46734814781461)) (node (lf 66527500640313) (lf 1098968476817358884) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013707411) (lf 8043708236831480463376) (lf 12013707411) (lf 12013707411)) (node (lf 139100906021021) (lf 7600977392753112088630) (lf 139100906021021) (lf 139100906021021)) (node (lf 12765561280206010400794) (lf 120953259130888) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2023615) (lf 8117540271112959230008) (lf 2023615) (lf 2023615))) (node (node (lf 85837127537679366701088780) (lf 1135019264605519896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393151111) (lf 1080981565829988436) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990851) (lf 990899676335603724) (lf 1990851) (lf 1990851)) (lf 3326245)) (node (node (lf 15369281669) (lf 819750793317302316) (lf 15369281669) (lf 15369281669)) (node (lf 6241755205) (lf 105014769811498) (lf 6241755205) (lf 6241755205)) (node (lf 16175194319) (lf 8117459186528457113620) (lf 16175194319) (lf 16175194319)) (lf 3375457))) (node (node (node (lf 9740205143287027277828) (lf 9664036880) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 135802102669491) (lf 112163071557696) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587159) (lf 91266444738568) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410180837560) (lf 9002983976757023670310) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 85771907383428) (lf 360472) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 8855355995265201438784) (lf 1581121) (lf 1581121)) (node (lf 6241869901) (lf 747687700647411724) (lf 6241869901) (lf 6241869901)) (node (lf 17249050817) (lf 990895279094595644) (lf 17249050817) (lf 17249050817))) (node (node (lf 990895282853224596) (lf 819740897712635932) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 7047028805) (lf 105015708942344) (lf 7047028805) (lf 7047028805)) (node (lf 15369543845) (lf 1098997064119549964) (lf 15369543845) (lf 15369543845)) (lf 3277113)) (node (node (lf 1400875) (lf 1116992771199516716) (lf 1400875) (lf 1400875)) (node (lf 61028197556239) (lf 122608163815484) (lf 61028197556239) (lf 61028197556239)) (node (lf 8255332435) (lf 7305658340891777351716) (lf 8255332435) (lf 8255332435)) (lf 3244397)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 11068316684945203691532) (lf 1080976068271767596) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 598033) (lf 134155384815720) (lf 598033) (lf 598033)) (node (lf 139104933028069) (lf 7969822192339821985828) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 81000834017453136196747268) (lf 113259361976336) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1531963) (lf 136353133035596) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 909830483788398600) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658288700) (lf 7969822200036403380274) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48932092846089) (lf 13690830872) (lf 48932092846089) (lf 48932092846089)) (node (lf 97926681079912863791333380) (lf 8855365006862502707272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 121510666272924) (lf 1098969576328445964) (lf 121510666272924) (lf 121510666272924)) (node (lf 3178765) (lf 945866979402203210) (lf 3178765) (lf 3178765))) (node (node (lf 2214830105) (lf 136349911810076) (lf 2214830105) (lf 2214830105)) (node (lf 129206509478091) (lf 860278798225293332) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282196226605860028488) (lf 7748380189865518874644) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3260743))) (node (node (node (lf 4630618117) (lf 927843788759089210) (lf 4630618117) (lf 4630618117)) (node (lf 1581231) (lf 131953073193006) (lf 1581231) (lf 1581231)) (node (lf 981902380672499858) (lf 738671705165299720) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 891802893152731172) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 7896107262643771342864) (lf 1187857) (lf 1187857)) (node (lf 35738222026797) (lf 136355548954736) (lf 35738222026797) (lf 35738222026797)) (node (lf 136354006221000) (lf 1098987168514752520) (lf 136354006221000) (lf 136354006221000)) (node (lf 1007727) (lf 7748515317645549535288) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 1135012667535654936) (lf 12550627467) (lf 12550627467)) (node (lf 47834057990151) (lf 1080976068271833164) (lf 47834057990151) (lf 47834057990151)) (node (lf 942187) (lf 972878680487821324) (lf 942187) (lf 942187)) (lf 3522845)) (node (node (lf 352291) (lf 8043699236229295472668) (lf 352291) (lf 352291)) (node (lf 5167996941) (lf 1098983323445657636) (lf 5167996941) (lf 5167996941)) (node (lf 7583932461) (lf 7231970434992514236436) (lf 7583932461) (lf 7583932461)) (lf 3342675))) (node (node (node (lf 11208351879) (lf 900799095143333904) (lf 11208351879) (lf 11208351879)) (node (lf 133602945163411) (lf 105565330604086) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133264076821) (lf 828752495148040200) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905775554777) (lf 6936804525309719674918) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12013756563) (lf 1080943082922999824) (lf 12013756563) (lf 12013756563)) (node (lf 1135012671898730652) (lf 9150512902146787754038) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 138003542139091) (lf 747678904554258444) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105473) (lf 1098979471933636664) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736230924) (lf 1117005965339246616) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466154191170060422) (lf 1135026961187029076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 860261) (lf 990900775847247884) (lf 860261) (lf 860261)) (lf 3162411)) (node (node (lf 56628540137479) (lf 13422362668) (lf 56628540137479) (lf 56628540137479)) (node (lf 121509793849541) (lf 891817741525762098) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911055) (lf 9002920916466635718676) (lf 16040911055) (lf 16040911055)) (lf 3514795))) (node (node (node (lf 2885787659) (lf 918813493921415184) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651925142) (lf 119859653066816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419557713788950) (lf 972870983906312200) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8255135803) (lf 7231952432688632627242) (lf 8255135803) (lf 8255135803))) (node (node (lf 85771907383428) (lf 112155286667288) (lf 85771907383428) (lf 85771907383428)) (node (lf 11806492703664705601568) (lf 8855365002464456196160) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 51133398294557) (lf 846766893925957644) (lf 51133398294557) (lf 51133398294557)) (node (lf 1157563659344281792) (lf 7969903274725300846660) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10551816850932691550222) (lf 927827290380140572) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 57729259970569) (lf 118753161895944) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 6125057704176870785044) (lf 7047274567) (lf 7047274567)) (lf 3522875)) (node (node (lf 102816082649227) (lf 900825483422728236) (lf 102816082649227) (lf 102816082649227)) (node (lf 999912930287337614) (lf 107764958167108) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846332147) (lf 747687705076613156) (lf 16846332147) (lf 16846332147)) (lf 3285391)))) (node (node (node (node (lf 1335435) (lf 927831143100301328) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852366) (lf 1080977167783411756) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 93461307031560) (lf 1728595) (lf 1728595)) (node (lf 136355885498596) (lf 7453331372673524531236) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5301723147) (lf 131951059927056) (lf 5301723147) (lf 5301723147)) (node (lf 103916399648923) (lf 136353267253326) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426882073) (lf 103361072824328) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224719069) (lf 882803390479368242) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946378251) (lf 14630469656) (lf 1946378251) (lf 1946378251)) (node (lf 112713432342661) (lf 1080973869248577608) (lf 112713432342661) (lf 112713432342661)) (node (lf 138553297830044) (lf 891806189405683724) (lf 138553297830044) (lf 138553297830044)) (node (lf 3293453) (lf 990902975675990090) (lf 3293453) (lf 3293453))) (node (node (lf 2214797329) (lf 7379535384781250838556) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 105013293416468) (lf 129207314800843) (lf 129207314800843)) (node (lf 876619) (lf 6936741465019331723284) (lf 876619) (lf 876619)) (lf 3195211))) (node (node (node (lf 11074183301) (lf 927853684363739212) (lf 11074183301) (lf 11074183301)) (node (lf 1581201) (lf 7084387489496965791790) (lf 1581201) (lf 1581201)) (node (lf 51133264076883) (lf 846758097832804360) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781943) (lf 8117513238520078680100) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 918813494458548240) (lf 1204243) (lf 1204243)) (node (lf 68723570860077) (lf 7379562420672666271798) (lf 68723570860077) (lf 68723570860077)) (node (lf 136354006221000) (lf 1098989367538040840) (lf 136354006221000) (lf 136354006221000)) (node (lf 2105583) (lf 9002893914660080746552) (lf 2105583) (lf 2105583))) (node (node (lf 1286173) (lf 963880277192015896) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 9150666036628746534988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 882808885621522444) (lf 1925349) (lf 1925349)) (lf 3473695)) (node (node (lf 1400995) (lf 963856087936303132) (lf 1400995) (lf 1400995)) (node (lf 51132458688525) (lf 860290894061338662) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594112835628) (lf 846758100785922068) (lf 13429788193594112835628) (lf 13429788193594112835628)) (lf 3408215))) (node (node (node (lf 13356032135) (lf 981863889643962384) (lf 13356032135) (lf 13356032135)) (node (lf 1089971177395601554) (lf 131953610063926) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672045637) (lf 909817289648668680) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283577) (lf 7969840207837843128358) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1220629) (lf 864776894657298456) (lf 1220629) (lf 1220629)) (node (lf 532543) (lf 7527136375461634375738) (lf 532543) (lf 532543)) (node (lf 138003407790235) (lf 882786895388639244) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034801) (lf 8117450201319434911804) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914654638229) (lf 136347495596056) (lf 103914654638229) (lf 103914654638229)) (node (lf 48933166964805) (lf 14966128703) (lf 48933166964805) (lf 48933166964805)) (node (lf 958565) (lf 990902974870536204) (lf 958565) (lf 958565)) (lf 3359023)) (node (node (lf 15503581351) (lf 14362001452) (lf 15503581351) (lf 15503581351)) (node (lf 14765629642) (lf 122607492726834) (lf 14765629642) (lf 14765629642)) (node (lf 1974385) (lf 9002956945263654748180) (lf 1974385) (lf 1974385)) (lf 3309923))) (node (node (node (lf 5033517067) (lf 1080943082922672144) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558553) (lf 112163608428616) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441649815) (lf 882803388063301640) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980598971) (lf 7969840210036866383914) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 131948911886360) (lf 3691192343) (lf 3691192343)) (node (lf 12953559201) (lf 1080969471202066496) (lf 12953559201) (lf 12953559201)) (node (lf 8389369941) (lf 945846087204503564) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 945863680867319876) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 1080949679992438812) (lf 1564833) (lf 1564833)) (node (lf 57730333745161) (lf 134153237331976) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 6936714443421567451156) (lf 16040911047) (lf 16040911047)) (lf 3440961)) (node (node (lf 1053944579064422562) (lf 1080969471201902636) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 647245) (lf 945864786217418822) (lf 647245) (lf 647245)) (node (lf 16577880243) (lf 7231889378995314442276) (lf 16577880243) (lf 16577880243)) (lf 3309941))))))
set_option maxRecDepth 524288 in
private def p26662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d8e40587629d9f02b405e4ec58abe38ca21ec0db087909a617182689d830eec3c44e978922126c4a3468785be1a1a73cc031062d2116187805901660d6212bc0271e9a095c13b48438a463d3c013812b03291fbe20d840711791f8e3bd875f902a1d7a3eac17f032202f23cec7d10e67204439947518cf619e42a9470f8b4e1772384c67d0a221aaa381c12309a50fe629280b307f11bfe3c086fb8fae1f52343c1a905f119be17486870cd7172c36a45458c0a036c12f416f8bea154c319861e82db05b40bc816e81db119406180ec839715740e540558afa01541a045438392137603483d18e8e0eee406870e839b06cc10881cc80433b442a181ed191a150c70b84dd0aaa3b040e487490e061c6c1e88ec5004239e403f8d3707823ee2010cc8d0a86385c26e855507763b040e487490e061fbc38d87450df61e741e88ec50b3e0c247ae8ed30a8a14fc1118d37040201e41e08fbd0042025c1c985c11d9e0c7409f84c30c171a2c28e43bb991a150c70b81b309ba15540e58c8d1d720ddc26e83d11d8a0c242aa874d0e121e3c18b83bb1a6d150e646856f1d720ddc26e83d11d8a0c242aa83b9062e1e2c38187ef0b3e182c2a185ba8c1715547ae8ed3191a13741e88ec50ade3ae41bb830907720c5c3c386fb0fb61e2437f87e31f1e06d42bc8fb30c16164a2c5c67f0da915c633786bd0cd5150e2b88c8d0ade3ae41bb84dd07a23b14184855507720c5c3c386fb0fb61d447ae8ed30a8a15040f385431cb6162c02681db1f6609942f68fb104be3a5a2b8c1b51f1d150e2aa8c8d09ba0f4476283090ade3ae41bb83b9062e1e2437f87e31f22164a26ec031005e3e8475c43d187a23d7476985550a8614fc2b8830506163ae4765856f1c2e3e141d684d509ba3b3c34883c90bca21144218f958dda1a9a2b8c3d1191a3d7476985550a8614fc2b88eb90ade385c7c283ab1f2a34da7e2c1b303953e561f2821303923e4e3a386ff0f520df41e68f929f0b0ec41eb8ecf1a6e1a4410985e51ef3072429787579f461d222b8c3d1191a3d7476985550a8614fc1bb87570f121e2c37f87030fc61fbc2b88ecf1ef20eb41d886910bca3db42dd4f798ae23d747698f85191a0ddc18a8ecf1da61a441c385e516462c7c376867d0d4d15c67ae8ed31f0a0f4464683770eae1e2437f87a90f0e1bec3d783151f2a130c26a8f791d9636bc2f5842d017e15c41c38b091f870f1c69b45718a1e15c47dbc03f01ed3e561e88c8d0a8614fc1d683af07620f9469b8f9381723e2e2f2841c9f0b119422f844d1b5e3b3c76580d11f151d5e2aa85430a7e0c5c18c83b108be11347ca83ac87a332347ae8ed30aaa007469b802b1f863ae418283770eae3e1418c83d11f163b3a3abc7870df61f6c3ab8fc31d720c1469b80891cf2083c0db8071003a3d7476985a11f6e3e4c74b4fc3991a34dc01580891cf2083c03885550ade385c7e0c1c91f7f1d24381871b1f753ef634883d50b813eee01583cd1f7302e40494fb78a8a15040fa829704c10f461e88d369f17150c2a0844d1f153ed629d87eb10161f6a010c59f076a00827d9c3090b3e14ea7d8c5eb0bda3b2c06d8e969f5f1a4423186129f5b06cc01a821303993eae2cf85bc9f53168410785bc9f4f0a8c0ca4fa58f163e8e40087ee9f4315bc70b4f9f8d26184a7cec5e50b213d767ae8f9c9f133e243ab4f9d8ada385c2b58eb9007a06cc2aa81ca9f371fac2de4f998f1e1c247cbc74d03913d763a687090f1e15b470b856b1d7200f418285551eba0f1418b4f5d8ad63d7475c4f959d9e13547654f938372155430485ed0ae214ec7c8c5791f1f079c72d4f8d8c82043c13b4f8b9d96135421d4f8990161e1a7c3c5e50b793d761b78ed0804315bc70b8ec11da2155429e80710612179401085bd1eba0e42760c2131a6d0086010801707ca0f9c1aa8ec09f0b0c1418b80371a6d3e0e2b2803b08ca0c6a7c0c451018a03b27bfc56703993df6320810f09113dee0ce81770a561ce440a87ce9ef3130c26a8ecb061617ac062842c9eef03b47bac74b0e4b1fdc3924f738f3a202c38b4f7182920f5404c4f6f820218ac08d86550b871cbc3eb880681f319f427240f381f2004c07945bf86223dba297c5c30a5e16fa077c0cd01dd3dbe2d7808907553db62988590819b033406581949ec73d8c3a843f98bb60fe2357c20d1c090c9e18683268d5b1ab435d86ae9e8b07047a24f6b8a4a0fe23ccc7cd0f313da6405879c9ecf0c3419647938df61e4a7b2c7931ec7202c3f04f5b861a3d6a3d9c80b0ead1c1638287b29ec315dc19f4f5f8dfe1f8a3b3c7050ecd1e5637f879486570c34195475b8f4a1d6a7aec79d10161faa7adc56b06593d6606780f68f4b1c243d24f519ea234127abc80b0ea11d963b2875990021d627aac1bb03a13d4e06880f69ea315bc6a84f4f821204340134f4d8216041c0134f4b8cfa04c42724f498a420e541fc42f785be0bda311c0cf04bd187631185410c393d1e25284a3092225927a2c0cf0bf6097a7a1c17b030605aa7a0c12d02620eb275ac3c107a63ad279fc17d030a05aa0e4c1b303913cf60de854904aa079279dc6c30d7604bc1574f39883622ca45cc4131171016e02b805b03293cde22084531bb53cd679a8f37005600bc66a4f379e6a30dc01a8c189e6b00b401980391835) (q (ReplayFast.packedGroup 6 0xfea7bfc5cf0bcd3dc61a1848a9edf30dc2288c689ec3036c30282609cf3003c00c80f684af0bac12b41738c5605ca2a1c02f0a85298624f8f6e9033365c80648178dc23ee240ac0331ee1204e2af8fae9023159c7cf480f8abe3ef2406c20f14c1202e0188fde8cd719ec335432d86220cb2402c2e51fd9200616f8fb08ffb06cc7e647f9860a3f423ebc2131f1d1f361828e788f93083c7c84785860e3d821a0c0391efd072e0d981ca81db00ec07641c58366071217cc2df05f1087e172821e83eb06dc0fa41f3836e07ca19dc30706750b8e183834084d70b8c13541db836a076a0ecc1b503b10886172822084370b9410d439186120e4210ec2e50439071e0d981c684a306e412842f585be0bd2179c2df05e50bc616f82f0862f0c1418b431b860a0c6a215c30b08550cf6183833c867f0c1c19f44278616109a217c30b085d10a618584288e7b1e1439e47838f0a1e0a3bbc7850eed05de3eb81768f7b1f5c3de47358fae1cd23bcc7d70f911cbe3eb872e801b1de4006474f8ef21d3a390c7790e411c563bc87148ed31de43b447078f9a1c1a3d6c7cd0f591c7e3e6871e8f6b1f343da47618ff21d823ddc8050f751f0640287c08fef204440747c590221f123dcc8110f711dce40887728ebb20443ae47db902a1f6a385c8150e151f0e40a87c28ee320543b847df8fee1ff23b7c7f70edd1eae40087aa8f4320043d0471b90021c6a3d4c80d0f511db6406876c8e87202c3a146f990161be23d7c80b0f5d1ae640c86b88fbb205c35c47db90261ae229dc7dd0a751d0e3ed853a8e831f7c29d41778e8205da39fc73f02ed1cf63a181768e731cf40bb470b8e7205da006c70b00191c1e383800c8e031c0400646fd8dfa003237cc6f9001940ae1f183aca05301047b3429b85c20a6a1c9c30907250e3e184838e885b0c2c2164f3788b63cda810c1bf204140760d4901c81f3148407c4ff585ce3fd2801c30d200540160df90049ff70ba47fd46878dd21a1a7e9c5a51fa510f6302843c9f070c147c14fad8ac63eb202ac30700a93d2e2888f4a846b0bb411a43fd8a4a0ff20fec1bf03f908060df820083ff06fc0ff4329861a0ca2270c52109c10c961868324875f0c441d743a986220ea21d3c311074d188e0e0862287ef14941fb43f58a4a0fd21fdc52507f509d6175827484f30bac13c427b85d609ea21ac31308690ace17482b2855b0ba415642ab85d20aaa0f2c1bd03c9080e0df820284b7070412d425f8382097a21bc313086d0d5e1878356891b148c246448b8a46122a244c523091109ce175827284ef0bac13b42638382098a12ec1c104b909860e08260840b06fc1024359861e0d621aac30f06a90d46187835086a70c3c1a943ab86220eaa1d6c311075910ee189843a890b148c24244878a46121a181c2e7060513a629084e889cb148427244e38a42138a273c52109cd3d061888f40a03f0c3c80f4fff86263ffa7f2c1bf1fc93df62918f7c8a8b07042a24f8d85d63e32813c0411eb540960b280f2a04704643e9872d900a1cb239dc73b02ed39a62a4861a8ed720143b54d959b2a39a2810c2250102080280fc05f0b0e0d6218cc30506314076374852a8fdf10443f74e65a026179a6cbcd970886117422c8dc29b2f365c228844d1b89365e6ec84651df510e618984389b2b36546cb84651cc93656228844d1b29406e16190198a02402280bc46508a23bfa0b9c6e1202a10843e187c5102a20443e787bf1f7205cc23b47378dc2128c280900f033a1f640a887850e6d40260d49008a02b04a433b8ff788421342717cff71c5636042258e2ea02717342e58552a0231f4c401c8051005403e0ce85010a55327664e900f0296053460c500f9896051c6184c9d987e30940a48c9ca01b372c78384451e01402e35e86c50d4d10e630284389cdb148c31e8349091539a66cd8e6d089e39a221cc0db08714026374852b0dfe0bda803c1230842133a802c3110b5e154a157c2e9055d0cb61eb832ca007010c19650018a4612ea7ffc5210a4610d22c2c5850b021b52127c1b9049d3ff618980d108713fee33f82ae9ff33fe4661844519913fe622b844b19813fde7fb8d87088e362a7fbc461089e38fa335c6ed0cd53fd637783029fe70c4c21c4ff180d63fbe3f387138f9a1c4a7f6c09b04413fae0d582cf0a263f9a158c2e905613fa6174867f05613f9e097816a9fcb16bc044820283a306ec2b681d09fc7156c2c945d58bb217542a94fe1836e01dc0fa4ef39fc23c141b58ef29f13083c7c44fe186ee0d8c7894fdd91d6218404689009fb73f6c7ee83b91a9d3f7e1bb855b06313f761de8fdb9abe0f3c6a44ef9878e0edc77c4a618b4206dc03b8f9103ea1ecc38b490f921e3f6c52b828514c13f6e13f828314f5243e491890f0502244a7ecc6c50d7619b27ebc2e90bee17ec1594fd585d217dc2fd82ac9fa706dc03f81f49fa3158418d4f8987a615842d08305036e01dc01b81f51f120c6a3c7c7cd0f1d3f3e2b6861a9f9b031401c84511efe3f2e7ba80ea8e4f1f343934fc98d4a1872394c7790e513f1e7e384630896331a7e3ccc308a233427dcc4a30a553ece37786aa9f631b7417a4fa1860a0f142b08316839b157c01781cc9f2301dc7dd4f8f8ac616840db80771f5a07cc3d987449f0b1d4437586d49ebb0c3c292852306b1) (ReplayFast.packedGroup 6 0x2c0e17482eb158b036c30282628ecb433c04941f5800600140fa876504a127be581828315892446500827f13dd05fe5dc8b9702fe2efc5e08ba505d20b9c0f58b69177a044c4898911056e23ba0bfcbb917822e9417486c302fe061c17586cf05ce43540f58bbd05a6243c0b486a50ccd2eee2fd825c97732ee486c8bc505d21b2436182e717762efc354869314fa266415c8a6a97772ee417482e705a52ee686c82eb05d22acc5dd8bc1174a00fc36486c305da0b9c7aa853f03fe2ee486d81650d4e0b5286dcbc50d920ba43618bbf0d521a4c14c8a6aa1b32f045d290d7807e0742869c077012d433e38d8748a193198414a4bc196d2433c5e0855d21920bac173802f03961d1c7af90d306b617942cb50d585d20b9c16a50d38c8a0a52867d0cf16d1163e298858ea1a30dac2bb804f05c5433e5e086d30d86179c1be85e5150d43362f382ed05ce091a865c0d101e943260e181ec94b3296448a827f14d9431e3ef874aa167127c85950c5886612322ffc6030bfd430e01c81c4a1831be439180eaa17f020c1ee50bd80d60f447e250bb82761a2427246978db61a5a85cc0a70152009a85bc63f04f542d62838152a1670404315847691f3101c47c500d833a048c279900d0a550a6e0ce829a84d70a0c07f862d04d54286850895f0942250a593c965164d42c60a5814d19cd42be8578a3109e6260a857c4f10a0e25f24b2c4af12c942b6087848ca15713c447650a98346046a593d0a9164e12c449f50a98932126c4a14965895a125c4b250a78c56194a77ccef91fb5035606c80d503294296281850509de2722851c9030b6623fa590c4af094a2c82850c4ad094624f284fc5030a0a13f44e148d388260ffc469509d85d204bc0ca509b825e0ac284cc1ab015202f284bc1310736139a849c4ff094a4022847c1dd0469420e10085d3211d41ee2ed80b307f540e60579038953f041454f504d83e2413283cc15f0199419602080f4a0bb0b3c83d502d835240b245ac3ff0826103445a505b825e3fea81dc5fb20e927962fd861e8537048433b84f3053627940a94abb957604d412d4fbd809a076a55dc545157609727c8c5ad04052aee30184e4956f041c1394aa989fe068c5544ab3819e096a557c10f09152aa625286978a563ef434b4a9f8c5e09a2544c13909cd29ee1ca86bb0d7e29a627381851ed5279639a87748e731cb439c499782461342491c18509cd228639087908fef3d7c3c444cd8fee265c2668a8912462a7c45081ab048a29ec4f282b71fce29a254fca9f15522aea54fca9f15112aa6544905b1247248c4cb81ab099a1fdc79f80bc92472a24450892315762a7e3769064924722840d3905d14f640b43c086fb12462aa427f8a97894a4072544cab70836424c45044cd932e13ac81d8a9720f2228484b824514f63e448418abb0a222acc554840d07fe06a43748a89153e02b42e78f6b07f60e241978343155e1084248852b0fa61f3c3e087c308e61ad42664f91a12e41e4450824514f640ec54b84eb07fe2a7c05685cf07f610348048f911511425e81d8a9708222ada83cd03b08262a5a82dc9e5058a41e281dc9970a262aec81d905b21262adc841c2452105424e4cb81ab080e3b3c54f505ba076265c82d85131576420e53d82c513c940ee55484eb2076265c2898abb2126420a84aceed1b7a119476e50938b6a279281dca7b20764022848c72d0efe0be24cbcaa9132e417453d903b20362792847c5af1ed540f633e903ca11b0d1c1fb508b8e66054a844c53f0a96187a827c20103fa16bc82750878d8e179a842c0e5029d420e1208ab6a1030bdc0a987350f0141fe2b6861e825704ac0968026a0fb17e47fe507b825e3fa283cc24114f541de1f090758ad6187a839c6bd0d8a1aaa838c7210fe941ae31c86d48bff17fc36a45c98b92087a833c03f1ea941267af8746a08b16b41024fb1824219cc14d4a398ad60caa3fbd067048622848338fb1056a069c20b840908262a2454f8a97048229ec81687810ef61df43bc87710fee411455d85131471411683382411f621a2c16a812f20d6411483385cf048229ec37482b509e24122835d0670b9e090453d86e9056a13ac824d0091552412424883f506862aba51ccfb113ca0b3c5349067056a41ac559823b0cee04a451c906f83e20a6a836c03f03d9419e8338ab6a0d719f4834c1312079419e7d8841b080e228454f905f83563b3a3f6cf5f0fd93ec682f8fb1156e090c37688a120cb10247bf8a9e9f63106c450823f1f61418e3a78790a0c33d3413c505f85b6417611f905b8482228420d8ab6a0b31a2427450578c5e041423c505587120f7a829c54104bd0966341813304b20aca828c7c30e61413e09d84e6a09b04a433b829aa097084c690504987120e545598671099a1a5c2218aa8a08f094c1394f9186863e42822cab30d1240f2821c5d10bcd410609884e6a07f161c1ab4fed830a02f27d8c9971fda29ec15a8fb1201140f61ca84e6a077129449150398732022a81bc39507f140d61ca903382761a24273503186860fec365848a9f633ec4491502f8b8a087a816c6e905ed40363ce81529fdb14045544fdf8cfa139a397c72f0f013f462e482209f9b19c42684fbd8fee1f427dcc3e307ba0e5428c4f919f222aba7d8c4a515513ebe38387409f2312445544f8f8b9e))) (q (q (ReplayFast.packedGroup 6 0x3d52102c1c317e22984405820516062e7c6058c07089e031401e8fc516f60b72603cba318292dee3a6872701d6044c5bd4bcf8b4216f25d1c2e905d62eea530c20517ed0b767e285eb08a20314185807f036a0b743a2874d0e961ebc39387df085610b47c080eb0c22184c24f862b020219c427d8123032e1b6432a8a61100e01343bc81770df201f42694b9d809a044c0334b6388a217ac7cf480b85d60ba4559420585d20bac559820516060ba41758bcf173a202c2268bbb1745202e01e830516c62ea44054bcf840a00f40e5874d0f1e301c2328bce980f00f40e58b0305d20bac6038bbb181d301e3a6878f089e2f3e1b78318840b2c0c5fa830b00fe15e40da82e905d60bb412d8ab304ba00745cc85e90a9600e410281cb17922bc43a24bcd898a0e4a205c37d08152f2e3ab85bc9727013c5e74b8f83921d1c7af8b7296c316f40bfcbcd0fe901fe5b08c0700fe2e4c2ae81c90e8e3d7c0bf8b738aee17945e5417f96c201fc6038b930aba05fc0e4874d0e3e1c4c86e8b73171e0df47dd80b9000e01a25e5c3650b212d865c9807f16c205fc5fe8c070aba437436986c305da0b9c2f38247016e082c5e590c38aee0dac02785e51f7f01a45b5cfef0b212d865b0817f17fa01fc1048b6a980f01fc017803516c12f3e1f3833e97272e4c03f8b7b04262f3c60380791f7e01fc1098563005e07225e7c07f1726084c2b18b7b005e2db45e781c900ee3efa85ec71f1f7507d614c81f497672ecc018802b17152ece5b8803716c12ebe36986c3219901fe0bf81e700fd2e9e2bb859080ff2e0c03f83b1176605fc86e8baf21862e9c10785a12179430e5fe817ea17b155c2bb83650bca16443f685bc8817013c2bb840aa0c717e47f94ae99f8a418c18b4abf957e0a0c5744c0580ee01e45e48b6d17e5300601883191d8201a203fc17f03ce01fa5ffc0310f221e2438a8f5f00d60a0c7f149e985060a144f44bfd85d20bac176836383fe43640fe407f80fe0d8c5f8cbf10aba156c5d54bf197ee15a45d9436380fe0d8c0bf4be181921be22e1c5c302312f7626a843497af013c0354bd38072044c85e4bc78a96186a5dbc00f003203d25c3c04f022601aa5bac01903c90d8e86e8b7517ee30045d9803d16f60d8c5c983d304263e643e64b7f80ee024a5bacb7f170e2dc45db8b7516da00f486e8b7316d60d8410581c90e9a1e3c18b83d316c12ede1c48bb7178d2f363a781c8976f1b2417486d305d60bb45db85470b62079400b81fc978f0ee401e90dd03921d343c7831706c22dca5dbc2e905da082c0ff8b6a970f2d945bfd0dd16fe2fc45d7803d06ee2e1c5fe83b9062e2ea63c88b918e9e072a5c3c377007a43745b68bcb04162e1c0e44b7fa1ba1b4c361836b16fe2eac2f383830bca0f145864b878e9a1e3c7d04b7f8aee0dac027802f03961d143a687470f261c4c7af840b8f0a01a4205859096db0ba4176818d8b5e0224102407f82fe437417482eb05da063429e85550a7e15042b7856b03ca011c00b8019040a098c5b68b7f06b601fc6028c1517c22edc5e983070aee06e401785a1041607243a287930e860b8c2f9846b1fe6303a03fc35b05d20bac13182ed040a01fc5eb8ba917ba2f1c1838577036600bc2d0820b03921d143c9874305c617ac5c841919f8a2e6c215407f85d20bb410286d303222e1c5e68bb3179e00bc2d083fb1f8a0eac3a28c071ed20f9c03f8bdb876a0e425e6c3070bda06e41ad82e905da08142bb8bff0f261d0c5ed878507ca167c1d58bcc97ff0d6c3f08f9c97cb00bc0e54bdb8aee0c1c5784b8785d20bb410286d3032230045d78bcb0bca00bc2d0820b07f6072c1d5874917fa3e8c5c2c3b50b792dfe0bf818d05da0bac29e81e5001e0c9a5b6cb7f16e62dec5b28b6b16da168418385770366082c2f687430e8a071a5c0d0490b212bc62d08742831b06340bf8b8716f643745b981910da60fec17482eb05da400c7b38b65001e004401481e503962d842a38745075608147b48b7516d60f9c03c85a50721230e4a688c195e22b420c6c17f21ba1b4c0c882eb05da0fec0c68f67001e00440f28547075506360bf90dd03221b4c1fd818d08d62e1c36482e9030e0bac17690031ece003c0088013005201040f287d50a8e152410282631fe62e042748b8517b62ffc05c88bf0842230a0c6c18d170e05fc86e82e90da6064417582ed05ce400c7b38325001e00440098029008207941fd87d50a8e15241d5820504c62e045c288c1096a07a44878be495e309fc1418af097cb064436983fb17ca2f6e05c83e71179230605c88c0831b2e1c367817f21ba06342458a90970f2e1c0bf47978e0a1e5a5ecc5671f892ec61e881c88f2b1e5437e485390a60a0442a4b9b8f6a1d325c8c46b1fe62f6a5c3d0dd05d21b4c0c882eb05da0fec8018f67001e00440098029008207942a38549040a0eac1318b81076e2e165cd8bfd179a2dd45d88bd9060e06dc1048077009e030c86f90c297032e4c5c08b8f170e2e445b08b83170a0c1c0dc80c3009e01fc0e590df8e0e1d3286ec2eb05da436e2c3805f03c943662a3801703c943563a78fc4978b16f43fa874f038d2f063a2874d0e923da438f8fa30722024c20585bc977f19142604bbd80f21d3438f8096977302e40344ba580f23eea5cbc64908ba18425b4c5f90c31) (ReplayFast.packedGroup 6 0xe2e605825083b3003c0088029067a112c2228451050e031429f838b0afa083c10a8e091c52080c1008297053a08641118e0d1bf217cc2bc804d0ea607622bec3cd06fa2812299c5f3182a09421c5c00f002200a419e844b088a114414381b3018a155429e830b042607243a287470f263d7c1c585330aee0dac0278b9b05c61be4322846b00f212f478e45338052084c0e487491f461d343d6800f06623c3c1aa83cd06fa02e42f283e5083910a61e680b901310e2e0148555042607243a687ad017214fc00883ab07ca0f341be8f8a850f14fc2aa853d1c9e35d41438cd2851301e41e08092850f003c7d687450f5e3d5c0d980c50052004418582871ce2013437c807700f23a5479083ad09860a2410c81d90a6615f42178f1508d60d5a144c01104010a1e0078fad0e961dbc3a687270e8a1ebc0d980c500520c2c1c581e504ca07a476b8113050e03a4144819b0dc6051c0a082f70efe1e0440187790ca21ad431586270c5210bc3a1859f09a50e2e10c82230fae3a5219ec53f067a37a46c68c4d19d6084c7d687450e9a1c4c38f8ba51baa0eb42618ceb0f5e17ac29e838a8847130421486f10da90e2e05c8fbb000e002c034842f06ce11ac1ab8dd0867b0cf461b8c4f1832084c7d687490e8e3e8c7af85e50aaa0f3429785bd0c1a163a19ec53f0aaa14f41c58423067a363c6eb8213075607241f28f92867b14fc2aa85eb0f2a36141d683ab09860cf41078215102235e46bf8d77040608042bc804d052e0a7410c8d7b03b203243a9c7530ece094219ec3e50bd614f45df8bb90fd60cf43f94bbf87ca1f843f3833d8f261ebc38f8f9d1b060d5c235833d085d2ee62aa83cd06fa1794297860d0b2d2e1628a81310a3d210628a851f107704c42744795842607243a6871f0f2a001c7dd4795842607243a6871306fa2ee2214c4c10c6a12e2211c4291b1e17ac2118f690f4a1fac1e0859f06161e543a085791aee0cc4408c20f1af2088c100479586fa20ea211c3c10b3e01e4185833b07260f94210842306aa360c2bb836b009e0b8c41d8794885301e41098fc08717155466a8ced08862f9467387471ebe0df42f28bbf0b2d0cc62cf85e51709064629f85550a7a00a40098011001e0c2c0c8833108520e2c66a8ced036617ac5f287450f263da43d7881119c6167c3a1857719c20d541ab83e508d610ac0058bda90230eb41d584c307ca109c7ce846b06ae33823ccc579009a0762392c29d04c10cee03c859f067510a62a0853f0aaa30dc6278c19042617ac7d687450e9a1d2c3d987af0e3e1f7c30988110d161a4461f8c4b085230ec5c184c3075a1474622813f00f20f0404b442984c20a5c14e8f5118710cc629f85550a7a00a4008800f018a10a42f587990e4a306c19887b70f5e1ca43fd85eb1f02184c409813f0d16147c6324331861610ac216846b09860d5c1d68c5d18be15dc03c859f07822c2442083311f5d1c962f580c5061606cc7f08b91085610b423584c306ae0eb46148c2b0aee167c262853b18621f7c39286131f024356345813f0a392e465c887b69fc317ac06290dd1f5a1d143a6874b0f5e1c9c3ef842d1f02184c5cb8813098604fc345851d19913e762bb836b009e0cfa5c9c57706d62e4a5b1cb63028e1ffc3938f808f2f10b43cb87849ea316841078fe09c9715e47de442988521e6461a4b9b8aee0dac2c9483d8a661ff61be8f9c8f330df45414429871631a410983cd14290e2e1e6837d16110cee1e08390832314fc29e80290022003c3cc833b0322393c6ba8cd31f5a2e6c0628011001e0e2c235842909860eb479083c1151d0e2e1ab883d1e2906460628555005217ac0c88e471ada06cc10990d5068210b43a6874b09861c9c3ef8f810c26204c09f868b0a3a3cb20c8c0290022003c2f580c50a7e155429e8e4b1ea230cc0c890e121aa10ac216846b09860d5c1d68d591ac20e2c3fe4191818a013c6ac835708d6064286ad0d50f6d43860d985eb018a0c2c37c800d0ff61edc86c4e4ba1ba319c2f580c521c210ac3db87af0e521fec7c08613102604fc345851f1c95438686e846b06ae20f471b50dd8bd603140d9821306821d143a587af0fbe436621586111f9711ac32284bc8f3337a46c68c4d19d61e6423583571ba220f61e687fd86ce2c223ccc2130bd63eb43a2874d0f5e1c7c215833d80163eea19dc33b06ae11ac19e8d75186604543cc433d818a1ff408a8cd3067a319a3fec0c50f32393c3dacfcb1f591e6606285eb08561edc39480ea86770cec6ac8e371e2a32d410981150ff90cee062846d06760da46698c6718660cf62f581b3042610ac5cd8340867711b4247841f107a2c2458d893d022a334c6338c330782084c19d874d06810cee2368485090e1b2c0c5833b075624f46ea811519790cee3da879907ca0ff419e833b075a002429984c3085d43361e98316a15b19048565081806a00bc6134f9f8192094460581c8982b302c7e247838ad200f47e242f58dc60bd43c18652981f159c2f68fc5049e302e3b18744980f1c2c3bd4bf18cc23f225e3c19b21012e0e0648b82973f15a401e81c8970717cc2164b7b822a01aa532ca6514e60adc4ee4b0385762752404c6610c391e0e3c1880880f71b8c17c4051836a01ec028800c94c314fc5e34205840a2e0c17482eb04b6097400982dd8a82)) (q (ReplayFast.packedGroup 6 0x1e343ef87870f5e028c2f58427085a0314063885f0e56183c3b7c645093e1dba42fc0a30d821b3413e866709361dba395c0a30202068c24d86db204614aa063cc170aca0c6c3c387af0bd610b406280c70016028c21381010f1a1f7c3c8872116be1b0436685210a4a2d0c40b81a30936400432286670c1e09f428381190e561c2c5ca809d01211ffe232844d0ffe2e8242ed0d71769216e4c684f3152520f61338bde902f148436086cd1822199424c8b549027189c5d048118a4214943f9c0890b5e0eba3b3c5fb04c11d4e1eb87f28e471a2c28c40a38ea6064c0c08521014630345ca80bd16fa02e442f842110b5028e5ca85211ffe152c2928523086e00741d78c090612152400c8f5d1806189c5d0843917be06e405f876701461a2c28c813f006601e407487230df2013c5be47ff8c4e30323a0c37516f9028e05189170e822fe43f98c0907822e523f9c5210a4a0ea41d380110a7e3d9a3f8c3ff080e252a3ebc94508222552051c7670da21b0429287d71742179c051870517f20f5c604891907ce300c3a98491080e100c60883811281028e2928951080e257204fc09f01461be23ebc7530a42189c60687d712ce10844b047d78ece144c07947b5853a0b523d8c017075d1eb614e82d28f4b09ec14a47a3819e03d23cac011075d1dbe8008c108a7714ec279850712cd1d9e6098521123e13b448d45c9814a17223a9c5230a4a254c3a98409048621723a9c5230a4a254c20389628d1f00f4347474187a62e52382c465089e305c3148c0c8e071c6c388468f83d62ed2313c5230a42189a346c0cf1f6d191e33390008c5317e47ff462781a210da305c313087917c60b285188ba3270c27889c08b3b1a2409d82b08b1f17c433982508b17017c81f457d89fe183440b90110ca514ee85588e6877f1bc4336433d8dda162a199c7f70b2105e60bc8fec82ff01e41df8bcc8237010c014841f02360ec40bf833318d20cf47e383d7197e084c2b181c90a6701e42cf8bc0867b0ccc0218c6904260ccc19e811b197e01e40218c69076200a42b1859f17823eb228ec54b04050cf6021833318d205fc062811b00520f5c6688149067910be38f8f96867b3ddc7d6433382fe11442f580c50236010c18583330ae60cf42af842f08561ec438287af0f421fec4098c6507ae317c2cf833b0a760f9c0da8c5d0b0e3142217c4510bd6031418f80430052003c235842f0ff61ffc7b487271f02052463283d70a3910be235855f063e010c014800f102610bc632872307ae3da428ecc5f06760f941f3835318b910be235861101d6191424f842e867b15cc22885eb018a0c7c014830b0366159c86e8fad0f6a1d143a6874b0f5e1d0c39387df085610b42cd859f0b3a3e0440986130c221c0c347849f0c561de45bb87dc866705fc22885eb018a046c18f80290abe0ccc10990dd1f5a1ed43a2874b0e921ebc3ef8fa30856204c308849f199633241eb833119750cce0218c670052157c0bf8b6318b2046c18f83b103220044007841f0bca0ccc1eb8c650d2214743f8852f041e0cf4629451d88a217ac06287df0e0a183c21586450c9211ac217c4bd18c50cce2af8c5f0b3e10bc19d87a31ed21fac198820f0666314a217c3e507ce0d5462e433398be01e42af8b6318b211442f580c506161d9c382842b08d60d5c62e83e706761e9c3d2842f03fa0fe44238b13001a0ccc3a0442f852e0a741288c54867b0f7c2d7900504060804152829d044e181c19e863906ad05fe020817f18990cf6810820307f642ec1d7417f8082313c08d8043008230dc10985eb0ace06cc1d88029061617940bf833d0b3e31141eb8c4b050f1a447bc417f8426159c298817f085d046e0c88041064a046c6278c4d050e310c1c08c49079a1794324844316722cdc205c6f10cca0fbe36585e6850f010c0208c37005231341098286867b3ed421743238cfa13820ecc55d0391046e062804300520764228811b18ce15645b18c5906461ec47d183cd0086319c2f2804300222cdc6338559067a179c37886ed0dea2ce459d8aed0c921a44804433d8b9e17442e583ab18be0cc4107820118a50c8e0218c670bd60044007842b085a11ac26183cd0bca2cdc19183ef0bce173c19e83a918bd0fbe3518514867b173c2e6835916560f9c62e432389862d945b38c650d22131459d8c5f201619ac1d6411b88a217ac062856702363eb43a2874d0e961ebc39387df085a3e044098613098604fc3058cce828316bc1d6411b8ace11442f580c51f5a1ed45c887450e9a1d2c215842d1ed21c9c3ef810109863e045cb88130c26184409f814302821a2c347868d0c96191c08d851d0e562de43e187db0e16134c1f7833a83b3064419280430052334c6348213079a07646668381196e0a1e2ab8b8e83b3111450a4191808601040148011001e0c5429e85550a7e15ac191832103220cf4225844508a20a1c0ec8f6f186a084c7d687491f46102c29b842f879a3e1a205cfad0e8e3d7c3a48fa30e8a1ebc10980c5066232fc1d684c3085e11ac1ab8b73196d0766007801100520cf4225844508a20a1c0ec84510aaa341c29f853303921d1c7af853d107a14cc0e487450f261d3438987471ebe102c6ad835708d61d247d187af018a10bc26183ad0662358a299c0c5041608446938d4704060a5c14e85331a55) (ReplayFast.packedGroup 6 0x205c1be83651961205e7888367198920163408804902701741a9435d9de632cc1ae8ca89023060c0bd8168900b04c4218850f09c91ffe2d383ae8ffb143c21d47f78afe0d523eec05903291f662068417080622f23e5c417082a103446247c783c209e23d0c4a1095e25423cdc2f10fc620123bbc0f502d11dbe0d580a903291d4e22f84651bcd1cf639e87530e560d9465647538ea61cf61b8873c8ea71cac651474186ce38da39ec37d06ce3bd2395c36f06ba32d2394cbb100cd1c962ff82608e47149405681948e0b068408c4701837a0c3c2c387508be312642f846cd894a14046f046c1931229cc07289128d73108427b8dda8d1f16bc04485130a220eb233ac5d30aa5191e04384db075918a635f86c70d4d189e37586648c3706b4181460f8246183a308c19d02a1183e0ce81528be31b8485345a38ade400a2c7c5ed049d15ee2fd861a8a5300bc7e244d3805a2e1a264cb811f8911c601c8fc488db114430840eb807203aa21ec6d10d82179a213c78b1f4616ea212cf570e190fb638a879a836f06dc2ab8af08767033c8299066871b102451143398fee3f8a19bc24703d208d207bc01d002203da19ac5570ff90c6e1bb87cc863304fc39142dd85ba097a135c37717fd0916020818f8ade3d52093c5790b2103b60d486e905f21bfc80e40c7824e024205fc3df204d028e01a81c8813f17ec067826080a717ec3924051818e30440c780a3018e304405f8bef00a2014c5fc856b0c5230342918525172a1d4c6048215013e0104195835b01e604fc0768c03203e2f0c5be804d005602e421481278e0601a2076c46d07ce03b204fcb95018e304405f8bef00a218a460680a30a4606040c48ba102ce051c222809e81db148c29280e7894a2d02063c05100a62fe42b58629181a064c29181810a4a12e41c080e716fa300c5d0804101da304c1968b95017a302405c83e7018e232a076c4eb00a22df405f8bef0c5230340c98523030206242908b9502d602f405c814d10d221ac2108866817f01440298bf90ad618a4606830b01da2e84020832b01ea0d6c05f80cf17be2e540dc8b7d0056049c6088381180602e402780690e1a1be403c807704d5049e093818f8a4e304a076c0ed0145049e02880a30a421a9428c8165174203b60738c11022a2df2073c0510146148c25d8b7d0cc2044c5f4405380a218a4606852100a61c142238ba11826039c5f786a50be1039e0768bb50ad200f418d821103921d343c780e7062d03b602880530e0a435c5d0405380a21584029803b007a21745d0409f893626fa029c31b00a218a460683190f221d3c02980bf018a2e8407a803f1f8a2ed2029c58f06360c643c3818f18060144291848f0f5e18a4606830b0a4214940298b4310962d34216809f066e17bc37c812701da01443148c0d0a42148c5a68471014604042928b4303462d7c39e83ed0a521ae2093c0a30a42148c5a681010a4a2d0c0d18b5f01da1cf43ec901d0812101c57e88d5048a2d4a076c0751729014e2c7831b06321e1c0c78c0300a60f9c0288629181a30244088bd1036e10f418584250669014e2c7831b06321e1c0c78c0301460144291878b1f463da43c987910c52303418585251682211c080847100a61be419f85310af603b4604881117a201dc5ca40ed824e028c0d180510c5230341858b5f07661324076873d0d721b9436d85ba80a701443148c0d0a4a148c5a08471084a028c080884703460c2c5af805306721d0c213873d02ee1f2c2cf867516be302426988110a522f442d187dc84d709ac604418f80a2148c05184bb0cc22fa418d818f0d9a149480f8bc304f22df4089804d18022e842048f45107a2b4a19ac5210a4a0cdc19a86f90e8601c41c68599075e30222c7cc110146126c21ec52315450c6e291835b0e8212e4608405180a2039e1e68b9480a30c6c5be8b9500a22fe40738193030202f405c86d10d82101c2f388d686372df45ca805117f2039c0c981810a4a02f405c88ca81cf0c3460b80a30a46148418d8ba101ce114422e846301c230346088c13087a3ffc21b84b917be1504009838103720cb45ca8c0316fa3024183804f00f20f9c29cc7010f420cea18dcc170326148c0c08627181a11242218c13182212e41c08b95017a300c5be80b9018e0f9c3a98c08818f148c2908525119a10844674051982e1ffc02880c70d1e2fa2063c0c718221b04366827d0c8d031e0288c170d821b3424786650d1e2fa432684cc80a3305c2b2831b0f1a1f7c02885eb018e1842213c4cb025230244088bd11f122e52135c81117a1031e0518c1700a217ac2b2831b0f0e1ebc06380c50ede10aa076c07d00a60e4429c800c818f028c0638645200212c460840c79742305c02885eb0aca0c6c3c687df0c1e1a446098693204a2fba028c0c7182e159418d878d0fbe1e1c3b1879101462d7c2918521181a0c4c21e8bdf102617b43948565060a03b406186130c22065c091858f04a2093c27d84d1058203fc3e387cb0ed61ddc39e826b00a23ec2063cc170aca0c6c3c687df0f221ca42918521018e3034189843d17be17b42138c130c4e2e8407685070c25109e60b878d0fbe1e443948565084e1a2c2918521062610f45ef86270a322e8409f80ec884f305c2918521062610f45ef85ed0c1e19145a684bb102d031e60b85650636)))) (q (q (q (ReplayFast.packedGroup 6 0x25cc15b899e92030a0c56148f1922223c448048eb842638622e1c2830b85237646e88ea93732cdc28089b89f8317947dbcd450426389a7dac2b9058627d2368c6d30da2035421b48dd850a23727d8c1ab017927ae365857f13d6339a5afcb5f11e9184609184f30c211b9e37382f891ab15a446a4faf880e2c1a494c281050a24a2564cacb080e2b2257bc1bd037607b2573c3711d0d2b965738415080e2b92573cae708062bda7c3cfaf082a3e1a366c0e50d993ebe577840d15cd3e9e0cb908496a31f0423a495f96a2126c4af4f9f872a0fda1c5c20907153e661048e44967f05ec0c580bc933b12c449c44fb8ce2048c27d84d091d7267413f88ea926b24d459f4bd18afe2f427cbc60d094613fc34b4ef99fb60f5477c4965912e100c449435d92ca0d727c9cf61215939b673685529f170d0c24648af915e104445548b181b610ea453c4cd11220a1442848a5916a1f6445948618836104c577485390c2214c142828311492186458886104fe229a1a7c8a3058e2192030c34f00c13e261a3806091bb237c14088dc9d2b105474a4f8788222b8a7bdc4c100413de623d83829eef15fc1ac4f6f868612ea7b1c5fb04bd2b6e05683f6926b10442038b30925b24b4140893493df2b6c4f74f138ac62f4a659cf1306fa0d946594f1399960d9c7894f5d835206740d188de950b2a2c2788a849e97243c01041518dca0542673c57f06a1177629e85dc86270c4c6734f21850a24522a7c0cf0a9d2e465c8840708222baa2eec53f0bb9153e2a790b89e3b15845a9454f8a9e097a78ac5a707553c462fd8fce9e1f1b4c3688ec119623e9a77ac00f002202d2779c5a90401256e0428194893312644ad4025804a008c12c90129547043c6bd827a895719cc15f8aa282330a1425581189daf140c2788a92955313cc0918f7a8f3b141c3ce8aa89d8316a40ff4eb58b6a16dc54c4e95880e24ea134c0ff04d139c636386bf0d5137e66b181750e6f039439b4cb7894a128447a4801882e32da285c5490a96177208cc0e503420b1c28588010efe1e0439687350231170e07f862d0b85376e4ed83ff13b137464b682b913a52bc61568af1055d35de5ff897897b735dc5ed89009b9b03fc6b14a2b82ca1a9a2bec1a30af928460de81c104e905460cb852b0fa61f4439687330233054408c49f1805e13744b346758bae19d2249c8fb092623f2259c27f13e1129e2538a11120212a451544a7894e12cc2558a08894f23d425388fa9b0b3f0c75c49eb89121214086835493d327dc13f89ea86270c4c1878484922327a44884d7b83820c4c30285529aef128c5ed88fa9ac712940d180e52046403a609cc1311dd339e7a7848a99c717e430f4cbf8a1a139a65bc879080621d265ac2cf0d512fe62458bf9090932c604082008ee71dcc39d4ca393aa0a144774c49834615f430686b51545310e28986aa987704c428784e698731444820488787fe221a2e1c5c30ca530ae14e81fe948b10242098a449853007400c80b4982f043c13d4105820a11da60ac99501ca2a9a609c96d01ca2772608c41b080e21e23cec79d0a5530361f6806898170b341304c098db613fc2954c03884211da56dc28504fe2b6a600c1ab0e452ffe28382c705e52fe6084843a86c337146e683611bc51dde00e812d0eed1bf61dd86fc84d309241344b4989ce138409a8ff2967f2d241ff8b3e88f318ac23c4befa03e0e0a5a7c49b169d2fa60278b55174d2f7e066811097b712942588a2a97a30d0c2ee47398e7204625e6c27f13a12f1675a8d2f077234ca5e1c13b026610ea5e0c02f12ce0dac02784dc977f043c13c4bb9859e1aaa46ac03d11a92dfe2588a2e853f035c14f48d59f3223521c5c035085e2dfa0b8c035085e000a0abc5ed071505560aa817102ad05460ba8150976b2a74204889e976324e45718285161d2e865738acb04fe25025cbc4cd10a20a0c4464b95899a297c141892096ef14343534b5996ee25a42528b5897232bbc1ff8af6971f04ec1594b879d8201ba5c0c04d16a51e662bc879916fb3d8c2c848d191a20ffc4624b7985e629e25bbc4b1094625725b9c05d08fe0d5a14fc29f04c1288e51190a096cf1c340344b659b921d4c6f44b63893223f2517c901093628ba5afca11050a27da478c28111e11bfe15182028b67279c2d989d885e7407437f82f296ab3fbc034409983ba09e204ac6610981000e04c800301292d4e0188b52943f102450f4b5380d22d3676087cc846308c42ee4b43857627e25a0c0d304bd10962128068967306ac0b34b218186094257ec333062d2bc6042820095db08c40ff4729805e1ca2569c56317892abe2f98f9e8a670ed4299485f8b4e40aa12bc54f04ad1e6e31c885e8db306943cd457d8db215f2214c02b08512aa60ce90b495471b6c5544173893205ca395c3710e55183e279860e867b0ba419e4a978aae2dca198c5570661288e2588b20937f13dc80348d58ad223523e3c10b0f8d259e01781d892c300f4840494b8c72431248fc50f212d239e286903c91af143c834434183660d02179c6e905e514862908f4a91ab00f418b48cf838206fc466c2d510d30b6c09782b28637156c18d486789aa0eb242fc5510a9e3d3c013834b091521762768a9690970e6405783f6908f1904557457d894615f2134c62d04d120f609884e4902f) (ReplayFast.packedGroup 6 0x27440da824b03aa20a40e246c985da2732102c2eb05d22b145fa830b03b62eac03f8205006a30140628e0316e10b9e17489d3049b076c5d582131715076e03f8bf70af21b245ea81eb17c6099c5b8804d03b61d5417381b505d62e2c5d98c0510160934383830910562fcc0f88b6d1791093603f8bf70d922f540f58be316e209340618b9921ae2fec325855906fa093a405cb8b180a2ecc03f8bf70af21b245ea81eb17c6099c5b8804d03b61d540da82e90d860bac36788350e0e030c5cc90d717f6199c3258abc8d93202c0f58be285cf07ac03f86c905d21b0c17582ed05ce2f8c484880b17aa099c51e89cf056e2fac48390d705aa28ac169490796e22f8c17582ed1732044c483480b80fe0ba41758ac5040a2e8c4058bf5180a2fec5cc830b018a11440198b71036a013408990c092132f8c17482eb05da0b9c51d8a3f04fe242259dc033028e025a478c56317963eb23c2c27f11fd1cb617788f08be312c420b877f10061f04396828508361b8423c810120d217c48548559009e1e122e0c5a10b8126d64da85071675093e2bc82670b261f847ab876303b600241274997a0e2434a3e2c04320450e2e05c838a885b031422885eb08591ace2ae896720922e6a358c4f7132d11de35986b1084211dc26887bf8f8a1efa874c2ed0bb21b5209cc13921d143ee87d85e6a10f1aec84350fb8de21bb430c50f988f612ea870c4c109760d0c87050f79f1a43d64588f7ca1e70e0487550e787ea439c7b550e1a1c20fea878c343070543961a190e4a1df17dc2fc883ca1db04ec34482ae9ee318d425a8f70a1d715ac19250e38bae0d341fd4311862215ac1958325002a438a7b9c6bf0d7a3dca874c135004d439e0c283f309d14396243848503161b2c1fd50e3872e154a870c18b0919248e1fa83f70d8e248a86fc5331f59416609d90588d031a043428552a1bb173c7b550c5815a0fea3d4c041065503c600a802301e11e7e3d4879ea16b173c859c6f10bcd42ae37886350cc9428600c8ff29cdb02e445a47e5861a0c7473647ab8f561f9284bc5f3049d4216327837f0b2d2c1e2cf8392916b00ac034426b8af201343c3826b1eae3ef20c7c043031d229645288b508122c1a840cec1031a3daa7e8c6150c2e19d27c8c2eb0c6e1b520a0c08902811f6e02f87da9ecb18d4333405b80b607923edc58706a91e5e1528f908dc717fc12e46558c1a13322fec6010bfa1b52329cf65174d17be3d5878a833317dc2fa86d482a70664164808d02a517862b686208b1b19fc15942f7834a0b1417b40a5814a3f42263c6e903520be43bf88030c56195432981010dc61634142862b0dd206a416f84070bc203b417c877f0ef61cb43e087db0e0a11e485985ef098e031402787968dc70a1437147858efe1f0423c8409174e3d943c2507d8c6618c42a94ed39d963b4c2268eb8a0d318ac24f8654a0b718d47b9c3431ee2062c1fd472f85123dcc19d46e3a1521cbc3434653820218ac37182f90efe1cb43e088030e0a42cc228865288f3040424f8478a007091c05985db20052fe633e86790d8a12d4313861717f20d243a850538dd61a9a825c34320f5122e142868680df1854313406d8c6a122a000c06f000201b281fc5470a9610ec00c8354a07b160c36a50238ade0caa808c5210cfa41f43535007837a08d2801c3f91fca08d27bac0391f8a3dd40744eff9e12112c77f50018bf210d27f0cfe11e192c0e4e98b0313cd3ffe02083269e8f07a413d4e03836601340e2d0df038937fe1878dfe938b140427689c4973b00b45ce417389da05ca118c5a904612bb62d48aec987319f461c4bbf8c822efa4a5c1091295247e342891e9a670b3c82d4b7f89d603b25b1c3cd076a34ca517ca2f16fe2d8a6ffc57f0aa535261e283cd076a35226fdc3c5079a34ba4afc2131bf512667a3895f0962126247dc8fb095e2822512c8fb0936289247ec491094a23f268ecd1d0426083c6ff4d1d9a3a082c67c4d1b9c06346a7dac9f91f6a25d2701c215041a08446784d1b9c0633dc1058d1a9c07084c7014aa395463df27f6c415081a100c5974b47880e2d1c25889509fc70d0c4234ddf9032365c22d84411bbd2ba62b4803d15d1352e2288d4a9fc33cac2278de89c670e8428b4b4f969e38cc6c74b4f889a11946c345818946255a24ec49d12ba12444b1449d894a2d3a118c5810461124e249849d09522892503ca0f080e281a7edca0911f612745124e03841e08546fe4add9fb62b72561cac31c06083c6804fdb841e084c6294fcf879a0ed46ae4fc787ae3c527e1cc2306ee34ba4a0ce9512813ebe7d78b0c9e3b159c26e4e4d821e12ea212c04d084938fe71f8d8b08a23932514ca29080e287259bcb37080e2caa653c5651c9d311e6538c41188e11346274ca7994e11942278cc6994f32bc2288ca69c67113c7214c75878a3c7260fc5eb0c252c7e7158d8108a238ca58bcb1f080e2c4a394c04d0e512c3e1ff8b16933b26745874ba99b920dc46264ae795ce31d41b78c7a95cf0df45734b87970e327c1b78c94970f0df41b88ee095bb307c1058c1a92570a0449544dd809a1372561c20b2095137601784dd1f8927de1f8870e93e71f340188b869163181445849a18ac63f124cfc03117520c6a15cc2b9134227dc15e8adc9223244447942b9933e0b0c15c89f2933f)) (q (ReplayFast.packedGroup 6 0x20961ab873c8b1b20bc2c686f50d761bb4300458d9efe163240fc67d16ed19a631a8668903b2f2414a481b9bc23cdc6e3458d9036163440f8825048220722c6c81b103e1634412c409109116362c6881b1042026c41382b5104a0b3c41f882d106e40b40f8877b0ebe40bc88e483f8812206a412c2ef210e18022c6c81b0b1a1024412458d837e0704177882705b60b4c2c6811d003e153488683af107e0f7c2758827056a10243748bc7105920fe2098409107d2896287813120f923f647e8a248fbb01743ee507d835605a2830c0b1004d3e5e0d38f96a0b71214423863904bd40f633e86a8958b2b143ed8bbe9d971b2c35f86668b2f010486545958b2e14b42ca4b7b805a2dea3dfc57f207904163df8104861b0c347654681861a1a0209cc30d0271076e18681da82570c340954bf9861a2fe280ac30d20f9404e18690609fa30c347e84675861a19d27c2c30d2171175618685d49e9f0c348094f4d861a3e12421c30d108505be186816e8ea30c343a84815861a3d32407c30d1e9d009e18680268aa70c342a9471d902a1a4438e87210fbe1fd43098537101d1d063a08c669a13082c1098d089bd733bc1078dea955f2abc1ee41898c6a12d41df4187830e0622787c359175712ec1c2479d833a1e72229c45508a5229602f8baa8fb31f644524cbf896a416a467c2271e1d1806467882684af154412b44d78c02135a364c67d197d15a62b486c89f131574238406f8c6201ba1d1c5d30745237617788dc9e1f16a4787454f8382153a400c35b100137e63708df884af18ec12b4f4181623e22557c3e30a1e0eba41cc3b102da05ac7a08ef9204e1ab23f1c0ad1ed5088681687e30441207640e84091071209e41381bb037e346a419c1c1037a0a4488441f58be607d4557482f9066106c40d4821905e08e480a9121081208ec41040238046005407a5121849a08ec424511f8b1a0b4a17bc6dd05ed447637685e6a02b20bc126881f8836101c40f44bd979212f2126c0b30bb609323dfc7bf2029443609d910ca2370e5453451198bb63c527d9c2d11f65399618686f11cc9249649085b51249445e32b865d0da943fe29884269e03106c44c4efd8d961afc3324ddf8836104443b4d978c66162240ccd971032377c87f445388b2110c77e443f88aa114c21f8f00a21b07040df8689056520c67b98f7e8c5f05e40b3430da21a0c3441841058c5e041288ac6f10ccd1db63b687468d2f182434b51138c6e09e236dc6db0a554446165861a969b18dc333462d80622d322bec62d0af91bf61088aae8afb0a0c2be430f8dfa01aa082c42102090c36186830f0705443e2228efc9b8710fc6e1510d861a0c3c39e4daf9b5e11642208ecc978f02345e3418983121b52885c2131c45442631b8274a20f03147ba4d5d9aba3bdc1e08d4c95531b6c5544d5d87723572882c02f16c3158c5b0479d8db61e726aec3d31ab9440e135831a849718dc12551018ac2083c2de8fa50f992d365a6806aa1ff37942278f24a1fb199c869c6c50d51377e2478dde9feb06b41688ff49e473c9c2278de69d033c8c781844d1e5d1abe3578e8104163892357c2110d5d43062e783f4a15708ec10050a98ece3d8406b80f8a12f180421a5095896a42aa848c67d0875420625684b1122917be2f7841c938313bc28284fd138141ae37584b90cd941a604383ae95470d243208aa290d7106c4355023982a2482803c6eb0cd9287e50f887e9c7b036c7be4e2d94be248413f8a789b1338b471e844f1b113e4e36586bf0cd90e8e05783a29dc7158c2b085571c613b2e30a86170aa53926209889e9c37391c3258e48851f1bcc1474dc1a12a386c6db84591b81386e22d845d1dc5380e25882f29b5f3adc2218ebe9ab708040fe8ca78b5a0aba621c5830c6a0d6260bc3c7006e0c5a602c3cd078a35425fdc63509112fde03c809297eb02b405383aa88670c3c1a481090865221e522888688671224219855297e700dc5f5c55b0af22bf25f1ce190c92386a1d1c3a31ed52f7e7b08f8c97af173c7bb4191864e06441924bd5880e29c25e5c51307c5093e2f6824e9793190460b433986ee0ce418d4bb3868643125d5c58703d23e340f24ba39fde164a5ccc5ab09b20eb22d7c0890b5e08021f6c3ed17ad2e2e261814096e315ac3104b6d8f263e72570c4d508752b167c98f8c957b1bbc1688c4294d707f40579080947f14fc2a586208e8729ac53e82b713cd163e2fc862083af1d8c0da85ed01861d0c37c81d70b1d28f62a5843a8a47148c83542638bfe098a066c0cd01e91fc64f789688faf1fc43eb44698a5611a43dcc7b90fa128ee1cd8b48945719fc7d949cf86862b6a4e6c53d0a9218824adc1fd0102256a147c28f0c6e19b226bc4d708690b9e2b182e692232a3c32a8a98921322c48564907899a0a1448b48a18342424241ac0c9212d20ae3258d5a90532f7c0ca480b878e00dc18b88a101211cb610a8cf485771cb450d82bb13e91cb616282b715c11c1e39689108d93156c653456f9d723b2c2278dae86530f341e28d4c85cf00d410990de849b06fc803424b8de20a4433642058c6e09da0edc12b02cd0756021856f065107160ed8bab05ce09345c58c05006a07545cc81c5040a2f520e2c07f05d607120eac1db17562e2c01a8c05049a0b9c03f82e905d62acc5ea81c58d92) (ReplayFast.packedGroup 6 0xb144cc4987857a262215bc2b70586261a8cbc5071359459e0bc907c938305e43ea8ecf22cd216e4e0885aa32b44d425d515389760e1a7ccc03b19a918f631e91529d1f3a3c7cc8d6a87870f0c1e38d38a327022c095813705ad4646413830d0d51463e0289159166546365c3820d15cd1b0e36186d30bcd272627689c896fb15e45be8e4aa317462c1be83711d790fbe35e83eea2630dc4898518b99120dbc64851898a8e0d628c3c3b51ac1461610582131a49460e8c18c53041a31628c1c20b042231ca8c0c213042a3872680cd010422350a8bac3cd22e9346668c820d1a5939a629e8e68a2ff0ebc26d83e2a2fb0df462e436586ca0d9c63345ef878a17bc7d0517b8b5a07fa8bccd2f041e39da8bbc0ed14dd45d61f3879f86761e7c20e51739846084c62b51718422084c696516f899a12c448b50a58426391a5b5cd05041e381a579c215041e39d256fcd2d07a63ab24afc2eb12bd2b366318213185d257e08790a51f1924be497820f12bd24be67a820b1a3124a67c6890e85770aec56f82bf15e5249e37686a8850324a44a18927050224ba55fc635022124a655f827f050a2b32461cb6b000123064618283125224c2141c283118145b60c58f6aa28b451413b46ff810a1bfa668c11308ca118c655494b822633442308cae8f3716c42a944338f3610cc4a5516b8332187a71ece3d1f193a763378e9c8d071a0c1594b8f8b5e1f8a152c5ad05491a263448b8ea2d31bcc7c8512f802e44ba8b3c05106b10a9615281fe87330e647b54bdf97be3df28b2c47d0975458e0468994a2c301441ab4bfd8d8a0a8413d4b75a0b63be2560cb7504bd1a7634e8ac080b72ff40be805aa2bf2d2421a405b9962151c02d515da28a1b528add135032945661c18387096a3dda8abc6eb180d121e2a2848681bb03740134e9d8d06154a291c5230c7a154a733cf071d723a74782824f1ccd4556448885104fe22328a9c3490b1145462098aeb88122baa42ac1a310a9453e1868eca84b3096415986890869211617687bf1089453622784651ad12b4666f8ced089a3392560c6a30da90a0e56882831581452e0b181b0a29341ec3f951478f7e0d528a2c63f0c76154a8a1c681228304e427348d18fde234289fc5ab0da944f630a82da91a3104c468513b8cb2197c36a512f803a04425bbcb7702be056489742a385460b4a89cc65b0cc61b5249bc2c9126d3b6e08b8edaa26f020405a4eaf9d5e44dc778864d1dd544de325864f1dd93f0e79b8ee908c236f2759cfc31a753abe7598eb10c923aba127c64b0ab2093a89ac38308fe0e1a87cc38321f20e1a76fc5bf1a913b6e0898dbc9db33b6476f8db7098a3b6a899c6eb0d5144c62b083c50bde1f32580c6c50d76199a4e1c9c318b60df471849c386de0dc463349a5934a0b1416189c2934b2c0416489a49e033c045534be986d62fa2897c111032944b680a8b34a25706642a94afd8ab62bf2199c55b0666305a5fbc04d0af23efa268c58503c911d6067802688e71f4c3e787c10f8611cc23a86b502ea13422c7c56b0b1d2be644c885101ca219256ac5630aae34124f7c7510d4d237646e89a290e321cc4388281110124b620a8ad48fe327bc49687f095af2be413f8ad695ab100c56a442f806a10bc01a8bf6a253084c2cf88f08bff17fc12f5121a242100c89084151539448e891820b0426347a893c5ab075d449634084e68ecb01e43b2439d82720e74045512399f6083c7004e059c0a083c6815121950e101c5404133826e04cc0134ad184fe0a145685117820e0372434cf8501790ab643482aca21b08fc4ea50e983562cf2802d00507b9433e11185ae885717ac21550b9809e0dac089802d00d5429615381948213122408480f4a13b173c7b583f9196141e64a980eca0df02140ca505b87560ea42d584e4a05f065409580ee9f2318d425a866c8fbb158c0e3405180a21f723dfc0510f7d3d3602891168dc70144371482980a220a2066c0510199256e028895a84c701441314e9780a243a2392c0510e4917f602885fc833301440cc405b80a2016a603c0511f2103be02880ee8edf01443b7433d80a20cf2211c051084517fe02885fe96ef014483c4b3d80a2427206ac05101a919ae028866a8b0b01442c24b3580a23d32337c0510cdd1b5602886d4832b01440ca4b3380a21f741aa4093801600140494953a14a254a58dc5310721131e14284c691a7234c5988409118d1d967d680350ec92a365f287471ebe0cd249fc093219e3eb2292c5f304a110f624884a5127d064e58d849b12790606248891c80a301440c98181087a02f42f285249463152430f4a2780e208024dbc21307a6235241ac01d04050a66133883483eb0a640fa45258a4a2ed217bca9b081222620d2c011003a03d204ec2df013a0bdc0d28c0692c728b42788a2692bb13fc2768a308ee71dcc8374907920e29ba3ecc2430fb1252674b8949094a2cca4a9c953137613c44db495389e6141c59e49519dae2a62262c4c508962cd2486ca95080e2a32424c4a3201d20fe1938325001e14f41aa40e78936101c0734837891e20dc203895d16b212445fd8962906f123c4a884910946254c5fd8956905f20bc48584b114a520be25184a5121910ae062844f0855121e82d8109090d20b609d86890b3a0abc2d7854520b11ade10f86b720dd))) (q (q (ReplayFast.packedGroup 6 0x2bcc076907993f610244394e7b848606c40f683ef0d860dd42f385cb1cf63f544838d4f1a92191c8e28e7d0106456a7eac5e70b960f747ea808722893f561c186c3048639f40289135217e065273dc5e70b96090c0d890870d860e1c1ad85df1bf62bcc57591a1124e15b430f84bb1eaa3f5489a80111dea3ed48a2819485bb07b411d824107060e1c2d78d4907ba39ec16e89071ede1bb42d783dd1a920d6c2ef8ed305763cec83c90ff807e1e8a83cc375048605b427580ed08790b7611d90870bce478c7608011002e00740428a2d055e2efc16e4e7b87060e1c7b7823b0b5e0f746a4824106b60dd4483823b0b5e07b412185df1da639ec37682bb0a3e3fc68199079087939ee84385e723c600440e8892713f939de8ca81949ca3104c42949f59cf639dc728917117d50aee15d89f49da73ac46438ead1cae00c45f54e7d8bce0e0c0288bd69ceb0c5c87f8afc9b5f244473e8ebf19262f1c69e4aeb990e3ab46968bc71ce9109e2b084271f410dd6247824106ea2bac51183bf049618d424b8a5886eb2bac1ba848f1b5e0efc31a81929b5f288c575c48f070d16467f8859086eb0dd475e837f19110dd61b98375192122b66d78ed28bfb17f421a443d915a2baa0c9c43d03250a1e2b182868edb128c266428b85161db47e248eb91d634ea409c7db1025034e069825e9c8b15ac5b44da99c8a084c6b548ff8b42131a47cc8f911fd288651088809a3334646d4845d1d7d3c667af8f058bca1652409cbbf06a2204c2c182789a9b30bc6b68d4d1a26156c13587cc9d73176c8f44ca99d72332c1b78ca89d730df41b88f049b0b32347688eb906ee361472d8ed11a6e2fcc75c4e7f87723c62690cd21042a083c73f4d219a4208346a14c77985e083c63b51e9816608d28f3c4eb2011190e36a87bf0c853826683820f1c1145c6018803b1879346622c845b1b692bce5798d189e6f0c7c022472d9e6e45c43964a21881228828f2c5790671478e1138ef2a3c319d43f1491d8486224a24bc497095e24728efc08d0c1d477606b82b0a21f034c1304f379a5a084c7074dc38cea0fd24e4c50109fe272240dcf371036115c6e1481b9e6e443c40d4dc59b8a37642238de09f873f0c76e51db88963bea852d0a51ad913661f183dd09b2449a8cccd51042638c2680c0ed15c52d0e5a18d00a21717947754d4f878a353a456c41307fe22b26a7c3c9079a353a5a7c5e71efe3c5258fcb4f163d13262ae8579099129162ea8234906f291444240e7893a039c41b4cdf880e24625a1c215221527d64fa8a1b16864662516cbd70bcd27f6537898d058e2a624d2c9a5145a27f41638978829b05346a7814b19bd05360a681471b8d450e8a183dca3b30d141cb85529d6b060c75a51d782c605740ca51d5827213a28e9c68109c9474648484ba9f570984285872481a7034c7d551cf8b9a16228e6cfaf074d2b8634c867d224e0f82433c8670a962b82784cfaf07592d9637586668ea72d943a98f08861b0c3428c51cb8c4244fe28581989f5f169c89f4e95882a2c224aad1270ffe301a4a0c9411d2a100c4aa471d88c61c72597c0ed14e516ae2d385ab2271231626a84368fdf1fbc4628409165d2ed67f68fae912f2ed420d8407112d2a761ff8a9c95372a6c2038aa6a3930a142664a7d85920b0c53e51c1952a106c44a515d879a0ed46af4f319e6216ba799c03d23811d4e5b2875308c23cca175c2eb22b91a1678a83ab07521a1489d51c79ad6051c6f051c59e2a2e6436a50058a8e14fc2a59004894312bc25051c3872e0d620c6c18d1e6341ec2df4de39e0a378c2328f309367140427f89b29f3300dc7cc51c1806a00e466f46658d8a1aec3324d779aee28b26efcddf142d46fe0a090ed03193c962238f24a37b3c0c46a8e44a12319d41fd4f099e1a118c7844a1d90f6102450e4eb582f6059a199c36f0665374633c9090978f0f4c5e341db904e076a2d9ceb50b650ade15b8dd080b708bc02d51bb814e02f2823c107208d21263708848a373090c2c6510189aa0f5c29f83ad003a150421d458583a616125e3c5a122012a8e1618bc691e32a8c42344c7842623c224fc49f098d40462889010a2ff10244a24b31a2fe102459884b1128945fe42c84b1118d2bae57588aaa17f42fc05a4edf87623b7a595cb2b081222fa75bd17f1b52111475b49b5848616344da51b787923c0a8bfc44108b636b28a2d17f07b9404e13b8a1110293aee8a281bd04e50f2e508901287870f0c75d83cb1a5d3eae06b819485130a248388faa894312844a34b89838a0f4c5c4509f904e3e1275dc3c31d7526ee4078488936b3d3c3cd476587821d9249dc1a312611e8684f89b509fe14044dd46cd891e1e8449d8b130d9a26aa8dac635200d328e65184cc8a47148c36a51ab93ce46ac4ea51b391e6240c5ff88d8a3631bb435551af810e0ea28d6c2f3140146968d288f2a1d327e450d8bff12e932de16d90e905a923ee65b88faa3570b1c4b651a98cfe249a8d3c6c70d55469648182c711b1468e64d837d1dd534fe1e283cd1a7d46864ea89e717fe25b288fd11f05b5467e59f8278a33b42ec21c86888b0b01fc2c2519b8816185c732519991ee286c4fc90931429450e2f38f7f0ffd31260bc83df0b5e0aca500ca0111e6280c62489fc8ab315645fb434986920d2c8a149999312) (ReplayFast.packedGroup 6 0x23b44e84cd383ba2efa284c76d0a12246a660d04b0975241648284cc8d9f1af43674caf914e104c4834cad83c2042c7a04cab83ca07b2359cd571ae2340c3598c309953078c13c4a3383c607b2482ca33050a241263bc989050a236a5f9c38321b607b25f3cbe72345046e660811b185d2f9e1bc837b193d29f61a285d707e9022e096808a85d30ba453e8a86976b19d47b54b89853e05a252bce231dda397c78e8c9a89f31f2c27c410594c629dc52b810514e92d7e3ed83f916bd12f625e82948ad3158c2b48ec487f72b7c1fd42e9882a105c44f425b85d2096a4a6c1390f3112b625684af12992c7607b8f5313750e660138adf07310bf617e86f695fb2bf41b7837119a52c2e040805980b202d2559c29523a22ca24d7c8650836265245cc1ad03b5142625884cc89f32acc20888b889eb13d44d48b0909ee2c2a27ac4f5163a13e44d644f589ea14244d74b0f976a10445874b6f94fe10445434b61a27e187a5afc58b1efa436a545ca8b14da2ffc4c548d188f6407a3f7c8d10fdd2ca640e84ba963306140be8166902b069407a8815019e09ea1b6c36d19512bf6657837d1e192bae594840716312b861f8838295bf02bc8304ad180ae0fea559c7cb1e722c32549c81b1f8529f620d88929433129448b4181894a06021b6c37b06da0de465649fd82c2056c0ca49999566188c301909a926f205413d45fd88f617f2493c67d212d24660a38d7091db13d40824453817233da21fc43f08a5237e55584f11549201655284ef151d10fe21f88df08be201246fc43f1e4a3c1a440c4ed09fe2ad241ac4fd09da2a4a291c6bd0a45114e74084531e16110479445238d8a1b2c291450b886a142c2fe46cf8d8a1b2c3678522900b112477d46ff8dfe47023eece251afe052467b46ff882239222dec4cd12320a14538444d8dfe16f21eac3cf07aa309a154cfe1202e37742268dc884c716b4154883504c51e6634084e88d531bb484386a88ecf2b448a68d4b1aa5164602685790b211d5e10c87988dc329f44cc4651923e20142a946138dc219422dcc5b90c251b0e01d8031187d19be3a886a88b3b14040764427810241ba1e1c52f0eae1f721bac37511da237a1bac2c3126d0d3e4fc82851431047620b889080ff04741a781ed00fe047412086f10bce3dfc3618ecb0ada3d5400791591102296203fc11d00fe0d3e31b91090de2199c88981070ece0aec2fd85e103d90aee501833c80ff01fc0f6823b0482047415d8a0321650aee08e83750bbe36140e282db05aa04bc378856d0cae0744337801104023f5c31042ad8d363d320e2cecb216501fe08e837500fe071450186f10bbe249c6c283c30cae1a645c486d4838b01fc1d88adf048208ec5e283c30b5e2bcc581882d0a2901fe08e864506ea090c2c685df03da01fc1208aeb038a280c49386171b0a3d5415686571e9a004419e8b350d32365c2ce834d15c23ed20e2c5df15d6090411d811d069e27f415d812f038a1b1c2e58ecb21360abc100801d1ec50d3e2ef8aeb048207b408e8243038a173c765856d084e0f8c1ee8f55069e143c00887fe838b42cc08e407f80fe0712501c2430b1a172c2e6914e924f2c04493407f80fe2dbc8f28be693d3475c28f434d868a0d3425c4903858a424a259c9030966280a476c2c511d923d64f488f4855b0ab410a8eb2855b08541564aeb9d623ab464383771da50436431840912ed018608680609547069c36d4a138b422d824fac3d3195512fe5368f21099901860588060869f0d3c448411d823a130450989f5023a0dd41208281177e12fc551832917612a8e08e89f504820a045df84bf16be08ec1ba83b11a9a090c1ee85af18ee02e44534a1386ea32a24fac11d06ea177c2608d84855b0ab469d4881a10e1cf47bf9146909f0f148db4427a316109a37fcfa5062d13164398881050a213a213c427055a02e46448bf318d50ab66118d2f00620ab46854427992202e469d42ad8af234ec57e8d2e823b0ab4120811d070e090c50942ad9bf60476120811d070e0e0c156890704763dbc37f8386855b13141c18387048204745518f6f0486054c8bc892f0bbe0d6c84389f5055a1a2c37684270bce435c0b28628855b0d6c49782d5055a3c446d749f586b6177c16d868b01e6109e8b889f50b42109a551c383070e3dbc11d83870482047437fc24307c6452c1c186c31faa1bb416d84bb226a0d2c85f91d6898b090426289070daf0f7426dc23b0b5d13161c183871ede421c3618241023a0dd412184db0b7e08ec0f684c50dda1b5c21e80ed09d641044a846d78a3e3fc416b44c58706421c36183870486179c36b91e31d82452c0d88011002e0b3c820815f03a228b423d89111d9236d476a84c51d99136e1c383e307ba452c2d787f309b6089473b46d78bce172c37f88cf226a39f22cec16d21ae1ab216ecfe90b3a46ba08ec243070e0e0c120823b05ba04747b786d7120e284e46e8e508daf37ec57981539426102443b411d823a0e1c1ad83e30976144c5df890f210e426c2ef8af316062baa08ec383070e3dbc1c383751cf61b5c376811d02a62a8c28f8d4e9547230446ecbbf0975054e6fd8af321d1047612181b107060fbc361838706ea0f8c275915b023a014485f8e76823b3d7408e818304f21c1c429852b0fa21ccc20488dd1546054c57d515b8486)) (q (ReplayFast.packedGroup 6 0x103c351850d07ae137477e86270fc618d428580e689bb123c14a84dd0931103e18e848f0cfe0f7c829840f052a126412a82531efa23c41cd843a8ecb0544088848f1446189c31a8497892e064a2b4c56912e50546088823f0cb605e415a827d048605444ca89891322101c179898f09da239c4c9415184861d943d288e7102e244c53c86c114e614040a8481785e640642798aa48f4b2a6c74b901b17a91d965eb850113b9196e11f865b0bf9198e7628fce8cb70ad4121890d20be02b459f865b0cc6123c8188efa8cc70f2412184110d9d196e056898d13b2245c32d848f093640c4548465b94de406c54745fd848616ce5b7840d082a2a5228ec1ab1ae5103e80590530f4904460f581110a3a103a2b4c41512fd147611f862f0dc208e40f4851d04fa090c05b88cf1a3616bc1ef84eb0b66295c2b48925153516ce121848f1f822de228ec23f0c5e1b8411c81e90486147476b8efd22422f9c3f18cd113ad147611f823904fa090c247851d1516346c701912114d6146426082911059137687a8bc8880b278c4ed840513ad103e11f81110c5e08e40f481eb04861b8413e87a1121a103c26e8569815a2cfc05b8a570ad23bf481887e319a223f22b4c2951fc6126226ec48f0b65103e12186e1081e123c5f38b6e881f1e845bc9177081e2a2a088c23903d208fc59f81eb196e0b6c05480ad02223c3432d8569144a090c05b912115360d6c1c3838322b2137433185fc8cb73c3416d916707ae04442758b3f196e02b40be82b51e6a09f412180b7102e196c1c088cf15361d94492c243094a24923b2c243016e2de42f28764919f27744ea89e7212623ba32dc64504fa0e14247865b0cc62f5c4678ba2902f32dc05686018486448217ec191102d044616d9167167e32dc05680a902fa0b540bc8243052a2ff43008111144a0bf478d88691e22011278dc253222e2f242854f11852a2cfc5598e9f228e094c18f88689567090c5598385224104461218b3f05b6459c2758cb7015a0ad413e81110fad3c361218b3f196e3c2e056890c9e0f19948294efb882212722d9c2430b662de2776c24312193b5e05b8a2314ad2b0629e8541158135de0f48b2894af468c52b4a01a35a280473d8d768d231a44591462f835618ba50bc40d142d380e1ef85af1c05233e15288cf0da9380e56e837d16d527de2bf89f69b0b29ac6c24a17882a285a088c9351c062e4202ec05d02213b562f28bf68ecb1d946b64ed396d60dfc56e4b3d9d6a256c75a8b3c810b2f24087808503292e8e6a5912316d62b742bb804f00d2155c5d14bf5815202b48c48bf49d9b12ec7bc84c091f3090c47c4ec9903e449c3534b5596aa164a762c5af15853ade0b2909f13f92d161ff8b448adf3adc2b74ca79962329c4ad4eb38ae2401c31047658eca391a756c7bf06ad3a7e5e490b706b11d963b28f1a9d2f29e480c899489bf158c54e42fd8d460bf20c3c5171a9d021e04384df030d3a0603c8b06921324247c64e7d8caa279a73dc50109fe260a72fc1bd00be009a650c23917e52bfe2b587a895eb2bd42038afe92db0adc4ee896d2032275263ecc6d1942321c1278c7c9c93085462c44df89be0eb2518cadd1a3a0ddc5b549b18a7a28c228ec6e11c9240244ea4085810a0a9c28e910e8d9f402453c448d8d9e12324d4c9b1082226a26e1c5610aae157c7864c839fde000263fcdc319060dbc63f4dc386fa0dc474f46e18dc246aa1afd12315860d7c68e4d73848635ca6c2c1fd03fe005c8c44d739d9e2c3a26cc3dd09b216bc1584d4b96d62b741b59122953b155c2af8e4e921b24342088a9c83eb16840fa471d8abe1c72693c2151a092dae8c28b6a81a7034c6588d848bff06a42ff4cd18b5e346a63bc20b1a4d2cae07688aa9107026c45e463d8b9a18f21c6c38d1105121e423848691970d0c6e1485591962caa2ffc1a710a9096e12d85fe89c7416c2714bd781da2752085c6cb179209ec0858bd698eb263c204886490fb21f42788882926718fc74b492b925624ca1f6c3ed21a12ad62c281e4888311046c340dd82560372277c9511dae13bc55a48cb87fe104c4654c119dd615e472f4aab98ee133207ac0f52196352a54ccaab151e13fc54c4aab89fa140c555422f845e44da56bc3452121237e6df8d7f1b3e30fc66e855d0715220644088de920313bc2818b56840f240456b41f5840e07d2587cfed161d0b762df82dc9037123c40d45678792457206cc43901b114a62b385288ecb084c3b240b18162423202dc18500b508ce2d4823288eb070423a4b75802e464a5aec6d3231d2c7e1d88b7488671504219494b99a2252a4e4c6eb232109661b88c7481b3036412c45d193921742131d1e304c5287e86d838493970d1c1cc49c796ba272c27889c689bb365458f84dd188d24061428900868f0d1c1fd49c59822287a435c9c50a0213b44354d6599d235cc2288d649cef091c0efc1df046939460c5908e9c93279c283896c9bbf07a475c82469b5f478c36a4d97a1e212ea5aec50709e62d726c2c25f23ba09726a6c9e3083621ba6a5c0cb0919340e7c684ba93c3106c431426384c61b52457cddf0826104443f486190c222ba4e9c25f04ba035c7f4498783ba091a15bc2b714c6261c4ea49d183d22f22119c233196120d61168246900b20d440248ed93a6277c4ec89dd13c2) (ReplayFast.packedGroup 6 0x313c23f8d8f1b9600c42ef85a1041611324efcced13be36942ef823b0b5e375c1e0859f098e063c6c749df8b42313c2ef89df03ce363c1059105079a33b24efcc4f031e363c4c88de893ab17941098a0e93330dbc6f449938aba17941e68f6d098d26466cd85791519107620e87e89307079c6c7496581720dec2a1493f81722e022acc0b90ab121e643b8417140921c620b8964907b06140be816887cf05b4086433f9ed21e4c02783e716360cfa407c80f09191d0e363883d0ffd06e60dc8be08dfb407c13a4441a0e61b8c59a43ff9a0a34a46a286fd1acd0afe3a1868b16060afc1628a6287eb11046c4415382a6104c1ff887884670fd411983f6886b088c0f640d9886a03642a58cb08f67090c3eb8b91050a24d23d5c13908751e462f28e188eb300d4109893e893f133424f89de826704cc7f445238d4a2d92125c6cb0d8a1af40078013049511ce897842688db124421084ed08e64072160c5eb08d908262b18209006a0b043a481c8890b148c2424063819e0704434815f1eb1002600480631ee91706452858a8b271e4420ec74f17c90f467c4811307a2000203bc9831c1a01dc72a8eab190a0df40268d2b0172084c4f841f38f5610720eec36717a501de75585c1044639cc10c89831c1a157464281e91d3208dc11c81dd1a5601dc10480a30e8a1d1c3d98f5f03e614c41be85930c8a1d622e0cd2b130638341098c8503d23a6469588711306383475589670e9a1e3c3898bc10b8121c64388d2a8b833a8c452858b0b820d6c7548117000117064c18e0d1d561574452858b06b60e042e0498f8c6e2d9203bc07900ee3a9c8678e7293073aac642818f1d4207ac74c81e7078a440c72a470381721f2438188b4930302e476a447f83d611fa4bfc5a300fd21c605c8c848eb302e4438444d8ac20f141b8844c8b83305c75042c180ee1d6438d8fa31ea2025c16085c08f0b090c3c2497d8daa3d34844816e92f7123c87b849892f30db452c4977923613341428a7292eb35f4708844f1c2925ce35e90d292e3288c7bd4021893212ec010496f8cfe2ee249dcb8902d923be4d8856d2255151e2a3853f211227ba114c247045207b246cc1bb048e079c52248638baa091a411cf4705290bb610181fd0a8e16a41768b3490272c0435346d3902642b2338c035177a028a326c24705263fd224fc8ef0c9a278c20d886f093e4432326c24111de090c437848b13a917c65f1864f0c9a393a2b4c6e11d5d11062b4845b088115a671584451b01126e2f2836f089911e62a290bb157511de080847687b7048c7fb424b980e2afa086c10d12fe15a44f0410d8486126c23c8991021a25d41ed824a8ad311e44bc824312fe126c4c8840712ea25dc12580ad09da3d244be449b91b215a424d897e8ad3090c2e7810c8937106c431824312fe15a4203899112ee25d4056823f12e2126c4c084b1050a127c076897b06863e7c4c9449b848625fc2038977047e25c42e985d70da6208c4bc84a5093609f407380ed1fa239ea24dc9711046453c4c186e1212511e64b98569082e24ea125c99112ea092c1ca897d08f217c44bf86e50836218c8628bb311b20cbc4bd81a3093614ac239842112f111e64c88975072a25f41eb897908f20e048628863083625fc859911d1efe26044c186f50ce21b847cb447992f223642528d6b19923cb405c85e5131d092e3f183f510c60cbc0d38417083625cc4bf83430be225ec1c08979223a12444c186db0fa61f0482b896f11b211e412589808be3090c431841711b225cc121810d07060d0c4bd8243021a173c120897110c642cc4c0848b8be2122a1edc4eb0b9e208c4c9839507b629a453e831d0d01264e4be84ed12f126462088413131f25fc49dc24310c524b6100911e8943128458449259c22084c69747978f2e36ba489c3dd11e316bc49748cfa04a0f8a43accd904163352416cf331f31205e0d4893a8f0b27fc121878513d91dce121894115ca09fc4968ac88ecb09fc52d46e38d7e469a2eec5dd16c10b86170809b0ee5188e36a826f0dc511fe0f3807e80bb11fc02e45ad8a2605b22d5d0db15a207922a7ca0f083621d226ec9fb080e27fa26cc5af0d11039e2d6876509ba1e9411c84d9052208fc07381791f6207ac053854f0b562664311854b204116ae6ad8d1b05562c0a2a7c4dd0b5a1d947d880a703d61e9411c905f09b20a4411f80e70486153c1ee8b87155e16bc2d58d1b070e281a2a7c0a702f201042a78d5b1a36233a3d2c5130d591d962d684d901ce13740b287650dd6417c7d883df014e3b223b2c0e709ba05942d6823f05aa08e482f8fb121320f8c1ef80a70b2e010423a90bb224e3122332c2631ab5196e0348fef1735136611f85ad01ce090c0f4823903d603cc0d28bb720be2cfc0bc865b204a143c28986f70cca033c23a8fab00821362332c2951d3e2aca32dc295167e03cc82f8bb704860f8c1ef80410b5e1e8c5e48b291d3e12641c28cb31586281a2d6c4dd0a17417c77644dd81e6039a207c5ad04010ef67a18fe712b505460a890b1238d05466de8d4302923ba2088c3bd1ded039e08880e702a2123c284866522650546073823f022208e40f5827d04861ab427580ed17ae29e45ea8e71171e346a073c1110cb6039c289916681cf0544247823f05a6196c0f4823902222cfc1218765070e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f541de43ff8faa0ffa332c7d50cc9188e3ea862295d71f5475640858faa02122eec7d50bb92b463ea8ca695931f5475b40d38faa034a131c7d504c527a63ea89e893fb1f544fe42ad8faa0ab22a8c7d50aa1190e3ea8642957f1f547844abb8faa475a559c7d51f5d2a963ea91cc8d0b1f54342469d8faa1a7254bc7d522c12a463ea8b76951b1f548a34a8b8faa44ea542c7d522712a063ea912c94f71f548174a6f8faa2cca028c7d500a11efe3ea87be941b1f547a648298faa20a2066c7d50199256e3ea895a8e4b1f5439241998faa0662391c7d50e4503be3ea80ee8edf1f543b744238faa108a06ac7d501a919ae3ea866a94171f5459a48438faa210a36ac7d50da906563ea81949413089477a49c59a3627122e8ceeb19363b7460883388a0f260c2b781131ff113ce2e884f30a02141c5ab445f88c2117a35cca0914161ae45064a698606198435644d18faa09747b1867f00321b542ea84d094b71f545db80b50199295e3628e9c8fb31f645874a2d8faa06141128ca68337066c49847658eca29ba515c91701ca2a3a507c01304a6404a4cec7d5239512b6256899c93cf23c45b1445ba3b22ed222cc45908b6067a4cfc2971641209686d8f7d203d1f161ad8824846741ec2d78232877336fc1dc8c3f1afe33743abc9e720923eb21dccdbf077236dc61f875706b61f141c08db9009e2a5c3f387131cda33723e2c5e503d6369c61f85570eae0d6c6de8edb210a1f9c3898001017233723abc3b90f8a36da1dccc3f141e00c47d083b91afe36fc0f38d9304d628aa1dccdbf133e28b41058d9f1b7e0ddc2b083b90b6e36ec86785af0eae364a522c20b179d117e22f819e945b15845cf874d0f1e0f142194a2b83d6369a507c3771b7d237e5078d7f0ac630fc0178cdd042608e446f80a30b5e14cc6dd4a0f831e36dc61f8a0f1b7d21fe2a7841510fd283e0f581e71b4e440c6c940e78faa039a503d0cf03d927ee4eb8a6d0586262a4f8c9f1042a084c71449f19a0e08446a344638faa118a2f5c04107c503162f58451018a43624f7c5f11c36385a225c44b166d255e71e8e5e914341d41c1470591421c12495c5e5024d14e618480790a71081e103892b12ad1f563ea8bae831b0f5c0c649ed9c5a275620a8a5893430134018855b0af20ddc5aa449b8ab6126a4b4c04d016e0962074c0c301d1246634c869f0b09219e23d90628eb712d41c247518de2410a3a5cb091272129468045a58bf62dc20bfc5a51fa61d6c0bf42898bca02e4144465b86ee2faa0a5c65b029605246a2465b92323bba0b3c1ad02cd15661be855886d70dac027865a8bc72ea41be85e28b733f942d790ed229111160a090ed1fc910ce1b887cc885b1e3c2db831a87ff2c6459e43419c92306a0fac1231f4d07760278968839b1d4435540eb879a0ec407585a31a0903ae1ed83b1079235c40758d67031b44047b380110026219a075c1cd19d60f246b883db07620d046ba856b031a35b42228c33007203ac4d0418d986615ac20f80390ac6070c8798d59009e077469d8bf10cc235144f28d2907fe07d414b818d1a4903ae06287450e9a1ebc39380eb022a044c6b68d3b0cc22fc44f28d451a5207d45c18b8b1a490d060e68ceb00720f246b8856303860f6c1d8842d08a2130c0a08b6b06821d343a587270fbe3e0486a8c1e839b0f246b883db076201048138fff205235d48808d670f46409469485631a8a1a4c0fa8d25237e16fc83d83811ada30cc21990c7039907d62b181f48abf433c5b544f7886a0802221c511116110ce2218c1e885b157c2f58451085a1edc3d7874f0ff616e41a043db879a461a1cec01f07390c2e2a584328267209c09941b9861606e21a3c4f707b5006e00d8346920313f4480440f881e413a0d1c4ff034520b61668a2a845f0c54416405780ae08ba4ccc01116e915fe2bf8b5c9323155c73a40f181e22c7240ac023102915462b5916a873b005c1ce44338aa210ca1a3c00f068d19be413866e9307206c6e2437586ea469248eccf511aa34ba449c3950fc50e6e2a9839b13691d0644987410999224e3788f7f0db72a0489084091239068e0d184a50db51d0612188932102191412084bf14da03b4209840914fe2a042e785e709d61bb453d8a8488c7109c100444b88222d121b2c74106ca45f2224cd650892067c2258d68889311242318ce4928738fc4a18d8f0896390a4a1c44908c6361a14dc1f1057a0a6a397ccd107b9100e5758403082a2d2a327c4eb07be254a2f1cc4d06de310220cc59f076a0cec3978f6908323e6a2e1c6f11459164e1f18a04889b0e541ef43739fb23e4c2d8419f989e37a41b9819f1bca26446da85710c9e045c4a1819f089a0e1a1b9c19f1bca11346e583731bd1067e6f4844d1b960f142478c4f033e366c4c1844d1b9637a462789990b86164c7d045c3889a372c0188c4e833f0134018856106360ddc2bc878717d62d4c31683391eae178c0cf85c31c9511362268c4e92d301e401580b9067e2d9a226cde9089a26446da444d9bd2155c676802b089a09f41be80b90bca2fa44b48bf71ba6366c1c089d51305279e1be8992932307ac0f489911b1d25a66f28de9089a36d42b8864f022e25a24f0c3c10511277e8388fa8889b277c6f48c4f08fe363c6e58377047611346d285af1bae0ee4574444d93be) (q (ReplayFast.packedGroup 6 0x1a9449d817d2152098400e802101a63f9412e8b3504e208d412386a11efd034e2fd81c110be1ffc2b58674804302fc2fd82cf04c2004c0e8825d0032007404f86a50d421a6c168802104de188c3cb80d31e6a041c43a8ddf0ad60f843f741078bf6070434585df1e9e173c2b583e31df2376c5b58d1d14622642069c22d03ee20d2010c0bf0bf61a940119077017e0b3c2fd86a504c2004c0e886a105a2008c2fd825d04c2041c00e80131ec2070430f85471eb6080c77c890712e200844978336817f008c2fd80bf0a7e15b4069809f1ec2098412e801d020e08940ad820302da144c68d8ca312e2008419bc6411f16376a0adc3370d321aec0ad433d900a286219bc0d3013e05b405f856d01a617ec12e826f04c2007429f85130d3e1b541018d1b115e173c6ed42258bf609740d686ef051a0c0a0fbc5cf0169034e05f853f0bf619fc11281f7035a08dc14680d283ef089413e905d017e15ac0118295066e0dac0fb81a509ee05b42d68f7d215a13ac24784c106863b7c8bb4337844a008c05f829504de15b42b584bb09320cdc2b785a6866f19fc8d8833d0a26173c19b45a7897629e420a841b070e22a22b7c023093212ec13e86090d0e1dfc40186e9099a0db41c390a7164a106c45b436b804602fc33f856b06d6110c8d890f905d113de33f84432362091a1b5c225004602fc14a826d04a6417433f856b03823df485684c106860d2c0138a0906d627f41f191b10fdd0dae05f856d0ad60112112c67f20ba02fc2b6856b0046089219bcb431bb5089629f82251fea10d40f682470b5e2b0437685ad04e21b542e78d49120e1cb46ed4225834a13da0adc96f013e05b205fc9e50047185430b815b0d4a008c10c836b017e169c176864d0356089415d85d70d0a1d0c3ff8a250b2e2aba176c2430b1a3d3a05fc15b059e008c0fc869b0c2a185c05f85cd136902fe0ad86170c2a008c10c82ed0d4a19340d580bf070e0cda05fc6170c2a008c10c815b0c9a1a9405f916686d7185c30a80230d960bb4759433787c235ca112d05f0e1d01467ad801320c5008e0ad869b066e057c0ac8bb70dd62cd460382cf0c2e014431a8023105240540c585b1044a256a028c15b05a21a6c35282ed166a0cdc0af81590dd618d480883ef180e0dac02881a507520f8c1c28afe80a30144621436b82b2057c31a836307e601445484363a18a242a19bc15b0d362cd41f78a8b05da1a9416886150c2e0d8c19b916715ee08a41c2889708b61bfa1b1d16705d10cde0c7838685db056c34d86150c2e28341768219843220842ea42ed82b60b3c34d8a0d03f2198450186a50c2e19340d582bb05da419c0118fd1066e233c2cb874307bd0cde5db80b70c8a409c7718ddb16d6347452084b515ba3ddc018836b22450bb6330815b0d362834501864d0d4a459a15dc0110eed07e61138ec082b7185430b86eb104e056c33f905d03f2198432b897d057617548f1864d034a06ac1ff41f982b634cc82e867f03f23d140d291e322ad07e60ad8615025e19fc413861702ce2ce40fc8a8b0baa3d3c12341f982b604bc59c86eb20ba209c30b90071f2640540fc85e70c99056e37587090c2a185c32283371fea056c58c85ad05da28b48da900706c6400431b818f03ce11fc46c8fe5115e16dc6ae85d114ca05842b745b7929216dc24e4363a36a401c0f6863711da346c21a836291db23f44764a2d82b618ba176c3370dd6185c30a8ff502b605b434c882712fa17547a7862f048d05863b2891682b7435c0ad83371fea209c30b81a505da058437184411e7e3ec48598e7682c3185c413815b034a0bb468d86eb0a261a6436a8fd11bb5056e04f86eb0e12209c30b86c50d9618d480a90730c6e144c0ad8161176e0694414818b145a346c2d883a907de02b445743378dd6209c30a8617149a0a4c32c88270c2e2cf4371816d1e7e06941768fb1066d2cf60f588270c2a185c289869915163f442ea8ec11a36376a59bcecd21c12cd6350869b0da92cce47d8f9111f92ca623a901290ff1bac409454f90fe105c2a74b238cfe32d250cd17714322a3a520d0d701e6346c0af90d71a36409432e8aff07c61f646b98a40925303cc7fa892909752c7621e88d3050a45fc42c4a558d761bb446649b39366465c5914a538de2090c2c686150c2e29367a785e6822304445264a51870228e2527c20b12cd0f3e01b8561219904461e78110949b39fc7814a4b929206248b74a47879a308a521cc8911aa315a520cf7f09f128d68438f94921741ec12342fd85fa1cf2368c6d1185210da444c6c717323daa155c2ab057d20be2e78cbe8917122c51a88890836102452890b5149501be037919a89172c745208b1d148620bc4858b2914a628d444484130812291c52585cf223a122c0768a55149a13c41a18a4f072a4302594cb1d14a6242c1428a40963b294451a841b1111290e5218a35082e2222520c241148128d611c8a3494bb17944c8491b94ba246a540d14f1501297613f8a5c96373e740278c0c961f16e468d4589a0e616240e648758b1a091c2ea83368bb3077469c420f90ea083c1098d7883bf077c123417f9b3a36c46d68cdb02fe36aa0efc5d903bd2c0e2e7911a8fab1f5460044738faa11ca220c7d50881109e3ea842691df1f54477497d8faa25f2242c7d509091e5e3ea8796877b) (ReplayFast.packedGroup 6 0x63c23f412d84fa0cac0ac83290a260574096817b057504b6096801d00223fd43e38a11059e144c13b809900a609843018f95048e06ac0538a7b20f9057613e832b0f8e0564289815d02e609dc8b385130bd611d20b9cb3f02bb09f4195815902e63fd4651833706520b3c2898247130e334c04c815d079609d4408860b0082014c4bb84bb087d0cde19485130dda1e5c19b8279079641b440843378a26079c5618e4d04ee014c51a43298a263fd48398f431e7e05b413b8279019e06948328fb1130e1bb4384914282e70cac13e848f02b20ca47f5817286530cac13e81590a263fd4194867f059e41cc7a182792362261a194c27d0656123c0b9cbdf093105762908c391ec23f9413a82730d9639420acc27d1fea32bc195827d1fea06ac4838ca304720564844815d107214444bd8173040206941ff41739a3634840f388dc82bb422413e8ff5047225dc27e8ca306560b3c352805303fe3e3419b84990976079c747415984fa3fd44bb890709fa328c0d5824306560d7415a82cf02b214440ae897b201205cc34e81f9065212ec087872317210ca6561818f065105ce4bb8641099a298c53a817314ed056680582cf047206ac3e382bb03fa459c0ac8b29007e01041af810f093212ec747435f84ee1c8c7b08b1e86bb1ab413e8ff51946241c195851112f625cc3e3862f034a2ca401f80411686130449484bb0886043c7c583a91a910cf634c869f0da90cde13e832b035609cc55b818302d241946a7432b84fa3fd448741f189fe251a090c12103e21ada175d08b0e750ac633080e6854f0e7c2d8429f88722efc2a2426f81ca2452131c0e51315097677381471acd03e627280f9139a1a0211ec243133623a413f89a6846b2ad40f6422d92fe07b2115cc1b04223092112c9070e5a27620eec2430b1a0e620c9c5cf072a439c23d90c082ff02e469c41118486163416a8a571199041e1b381dc81af1b8484d82be81a73a2474284511b4102fe43886da813f08fc0698239013e16bc0f5829504da02fc13e8053211207fc231867f054e06ac1ee8d4922de035c5a18ecd09d20cf206bc10d142a16744fc409f81a607ac0298d1b17b6041c2fd809f04c2035c59c896c820f19fc0bc82b081a7014c2fd86590dd60a4406940bf80a617ec81d86eb0cb202fc069c25f13a6007413140bf852240ea029c053017e0e1c05f80530bf61a940e0856b0c3e041c5a0825f0a8a11e45fd8013003a00647ad83df01a62cd480a863323860e12083c5fb0222187a05fc5fb00a602fc30b8107022318dc1488eb2820f02fc30b80230d4a1a6c02985fb0d423d145a08bbb04be151423c8bfb053a004c00c8aeb03a20cac0838ac3021a304c1b086b8820f02fc30b86a50d3617ec12f801306562eec0e886a10032014c2a28b4117f62bac14e8f4510363f6c1af8192817f014c2fd80bf17760b34511861f052a3d2a05fc0bf166a09bc13889e50ada07b205fc111020e02fc02985fb053e1a940bf89e50a7e10e407c822504c2007406983e11df2080c4ec84ad1585089614e82cd044a091c2ed8b2715861012112c5cf164e0f8c561815282ff17ec83f41118bf641fc3508111017e014c3528239047e2c9c12185fb053e187c2ee856b06ba12fc4b8826d0faa1eb44278ac30b25044605f80530d421a9459386cb0bf60a7c34d81c10f7e2a5c673858b02f606ac0d7867507e209e42b5836d07b23f7c088827d09ea1d2a05fc641166a014c4238f7d1ec21a942fd80db087640cc1f8869b0d422a3400b8f150c3e15ac1f14053817e13042fd80530d421a9405f8225038205fc34d84b90c822cd42ea8675021e090c33091130da62b142c280db045a10ea05fc0530d4a090c0bf85fb053e0704115809f04c242a483e8013003a006405f88a1046a1a9435084bb0a8e19045e88b34846b08f416940bf8d4a1a8434d8c071fa202fc8ac83df1eb508ae0bf85fb04a608ac4338ff30eb62282115c053167e1a84352824302fe1a6c0e08235180e19847e891130456161438783df121908d62fd829f0d4a03e416686a50bf622841c083e31a9e241c19e422d8e1e40ca112c6170981014e083817f0d4a1a8434d85fb07c608942b68f550026302c2b68f550026014c00885fb053e07040f381eb08fe2efc12388d920c62114499907b045a416c3cd4225844a1a9401082d3020e0f8c12086fe844b041c0108225008b03cc0224225820e1a9401083e31a9e0a743458f5913b234741178b6b146229720bfc23517760b3486485fb04be004c0e8829d044a24bc35086a5003a0b3c14b84790a8a3d140e0861f0a8e304c2b5902b02fd08d65dd82cd219217ec12f801303a20a74112892f003a0b3c14b86a508f215147a2869b141a304c069817e844b2eec16690c90d4217ec12f801303a2070448786170cae13440f641f788fa190a083c6a50bf607042b5810704c209748548013003a187c7ad80bf07bd041e2b585fb0382041c7a7856b21f5056e0f6823b1569041e0838013053a15ac34d81c102b62cd47ad816f0b620e5c44b415b8bf60b342b581c110c5041e2fd856b0d42070452685fb059a15ac0e088630d4a17ec12f856b0d421a6c0e08c070a8e0baa05fc6a10d36301c7e88954804302fc16780210bf6098400e86a521521a8401181c1020e151c1d74107817e0b44167809f0bf6))) (q (q (ReplayFast.packedGroup 6 0x8fc487445b878a309a1ffc50f20690e6622d909085ff0bfc123435d9aa630d46ba8d3d1a2e09ac2194347a02a19b2194c41b204504061a386b502010c2e1c0831d239e154a0fdc5570b2106f61c2858700be0e1c18f831d037a2cfc11c81e507320ca41ff901f104a0c4c5ef88b106ba029c0fd830a873305e459f805f037a02b422d854b04ae3aec00e903904aa2bb41cc43d587aa169225ec1e9097916964fa8c308417381410582131a4515660f58d1a8a3b0f842e88f2e8a070dbc1e28bea89f342e47f78ba6849f093c61044e18b5e358224ace571d6213f4643446190563562226c0f315f20ee4448886f058621921b0c3c106c1111e148898e8203125408041dd8b9e077221bc56314890e76018865a810f2acc04342718a7a09c2185c011073908be31c830a82230b3c0884033845e00ca0b9c24302e5066e0cb819a885b007450743ed8ad6338a00dc01900350e6e5ed8a0086cf46e41cd41878762061a1acc01f1331036606c84368683143c226433f837623ba193cad103290b16015855885430d9c19f42718a922b5a12dc25b04e20a82116c22d1bce37242238ddc845b3bfc2308f22844f089c28e8227048608b4282840d135108b61138243131a26e42808e94844f1f6427c85cf223a089c20b8413162213fc5844227844e140c20688ba844f232427f88be8407089c101867b0da908960568b3f206107c64c680f3085904466998243004246a207ac24103e209f407a8931128e292c112894f09fe0444804422583e209f407a8a4b128e24c4096898d203623da0f8c24310b210244a285cf223a24c411281f101d908968b7894901ea090c42c8409105e25120f8c1f1129d03d61218859082e24e2052c0f922de029427b8241058a03e41c28cb3176102962d18241102e08ec162824301f2106425d822d08d6074c11282b501ea0d0419381ef04662c74268843d05e21dec3af80a51106086a1a0ca151bb623dc4fc8f7f21261bb450d43279e6a054c5b5912307da2b7207ac0f9058a12ec1f7804101e9089607c85a304820892192c7970cc90bf602080ee858b075412186ff048203e4657916f09ed054e56e892f0226083a088c2c511ed03e62d182fd064a075425a811102f23bb48628adb20be1b2c35f8ecb0ad63d6c0288011002a2afc7e8851f01f1044637f82fd064a12d41f786f1216a42cc84391150b9a172c50185dd0ad63d6c028835900222d3c2708951048242ac0a981110d5d0c961928f9321661bfa192c2fd070a15c47c98fd903da08e486d9157167e169410242fd868243ac76581d5064a0c9c2a0801314fe0bf437886718ce21f6217ecf651fe60bf2338d0c509f10d068758570866f0cdc0f6422b8456084c1a0415982b2214a327ca7923922482319c63312322d92326cd1909ed188e02f835488ab1154348460b807a258462d802b19f1180e29e85490c663aca066c0f3035603322eec56b0bf60bb2019cf3319f200cc6c045d78812276a216ca2b0771076e0088017034a076a1accf5b0b1e004478a884082431d7c3b8812086ab0d5425a835886272efc4ab8312840f081c20387f086ef0ddc2b08e4b16fa10b43aa45d593fe090c43945d19cfa27721f3c0df09d605241f345b787de0efa2d6cf311a35169e7db85938422349a2c5c5fb00a6188210fc73f0ec2087a2c2cb9708362e522c1c16d193a26322b7c2fb119915a639e8a588aab03cc1af826384c62a0a2a8c4c1144613da2a3c0f30d820d7a2a2cc1301e60d7a290c0f30a41150e5638411159514866098ca306bd067e30e8655033d13de6468ed10a42396c0f384f68a4334dc27ec02b0aae0df44c043318af20cd43f6833089ef385c3ab8d3689eb3054272c0f30771138e067906488330d6c27184190f95138e1ad87d889a3221c41b447f82da254c35742a18daa0a843924451a122138a20cc5cf210e108a12ec20b142507561c081d521e60c9419381911ffe3cd429e800f06ae11ec12e841919fe318472083cd0172179458682431165106620c8451185a11e67d69049132511462f287571ad22f943a384c91ebe34442ca864b03d234d220ccd67198a0a1e109832a84bb0e04193800f064a14f41ab847b03aa3ffc79a819121e6110c143838103aa0644193800f064a14f41ab847b088611f45b9883f07ca15547ff8f3521e611440758d671bba331410980b9071610640b88e8d1e2e04fc12e85af044e1a7428f445187ca0df42f28c2d198e084c1e68419078632e4345869307e627a464c444398c20df47204287850e359c6ee8f27198a3cac10980b90e390a1e1be85e5185a330c6638213079a0a1a1ffc1ed04720ffa21fc56909990ffe80f848110490f864ae896287971fcc32743a987ba35244c6436b932e2f3a1b0c563042619c21afccdb187a36cc1be80b9005617943ab85571afa2fdc0f38d9086bb35ec75d4337846e2ad2137cabb1e7500f601b8031007a306a131c26304de2382195c0b90ac6028c2a1874d000e42f2194cf8d06b2160c37e41598812081a096c27d025a008c0ac83ef16c904060808c0282b309f47fa812d0046263c716817302b2106c208889482e704b4011827d131e05647fa905f02e638b2130d009172105ce20887d71722101c13f8ace82b3144c09680230dd609f4409412d82b204b4289900b0d961af42a883e282bb) (ReplayFast.packedGroup 6 0xd6c04a81910076085460e403b83d6079c155835b012a064401d90d707260ecc2ad8315078a0854127835c807708541b4803b1831064605b8031064e26840c8864504ca1692193c55b062a02dc1e287cd13e61e240898f5f07ce435c193864b1e090f9e10a8cd6864f08541ae4095862a02dc04a8d3f07ce156c200910313e60c9c089864b11be435c731440198da30941f4c03706d10c9e2ad87cd1e321e22155c1e703d60c5459f824305562e1c04a855b064e12fc88985e517410c9e6438d2d0cf6395a155c1eb064e2bcc15589fb062a4632155c179167e06ac59c816b025a1a34155432784720c540bc8b3f0b5e35241ee83e9131a06ac59c816b0d1a0c9a1f4c3dd04860b0c7c343e79a5a079c24a4393807e2cfc3d1827286ff014c139436b8356417c0bc8a6e86d31794281424591e20f7a0c8c4251c95050e02f858706a903c622486e081bf050c7118c5906f6037c710819701260dac0c885e501be065c0a18c5907ae33dc2298e1f09fa45d46f68b5f1c39037e0cb81431c4631641b480df077201047ff87a901a22bfc2a08ff3012612041bf82450ffa03c2122ce2907d2389206fc1431c46065c06f8e2908ba316408a837b1279037e0a18e2318b20454413856b0bf2037c712818d08a60dec42b824323c2250206fc0df0286388c62c84eb04890da61b483e707710da670e8093072638940a18e2318b20da40cb8aff1c520fa6356845487cf33dc70e8093072638940a18e2318b20da40cb80df08ae05240b689ac8727050c7118c5906d2063470f8cf708a617948ba41978126155c1ad81431c46316422985e5032e383c08b8c832109065e0498cf718b213f40cb436b8286388c2938e24832f07a46f6414399ee0e4c0498c5909fa37b40a183b906d6387c1eb8e25219e065a1b5c09318b213f46f685e506fa114c1c983b122ea38741c087db07ca1e7a0a1c09318b213f46f685e506fa114c1c9814307ae387c8ba8e1d0702138c20041438082024c62c837d1c4a0dac0a18e1d14a20e0435689b28287024c62c85e50aae114c0a1436b87260f7c0498c5909fa37b42f28557076200ac09f90cf1bfa346c1b5439383aa316422980931c3a00ac2ab90c2848b1f740b683b91c4a115c08a88e4832f346c1f3414ba066103c8bd8a88828700ac5f440938286389c64f802f01c6158c0cb8d450b4e03ac1c9809301723eb40b8853317ce10641dc824502950e4e0a18e271a8a169c195419782863b845c383c5032d09161eb8ee48287063c7708b8703ce327c2b08e610cf63512071c0e301d60252071cd45012a327c05b80e31c4e169c2b1832b012610bc0b8835b07723b940a583d70d09038e0f58eb1193e00ac05b8245077210a474181e71cc208e40da804d173a16bc38687111dca3da438d83090b3e0cec03c83930122030437c83e907d6048c0a180e3043e122a214c245077207ac7588c9f016e079c7308b9d0e221c6c3e44245848a025664f8ee106e20f1404a819795d2389a04acee106e215841e280b703ce2e0473040939c4e158c6a283cd01263a0c1c58c9e812735141e68e271f5a1d343c785630b4e1fb473081ed086609f41e68fad0e9a1c7c2b1803501be2fb464f80b908523eec026832b0e52024c08f807312ca0d6c5f38197012a138c39c8ef11d3603fc60747ed9c4e158c6a280351f5a169c29990cf1dc910ce7708433193d0d3e5508409114503d612184c508260d3c07a47cb89ee24bc51747bf9c16084c69442d783fe19ac16b47ab82ba24ba060c04b01821be23cdcb9f0e923e8c46a843715cd1e162d78ae6867f422419f421f85ca087a3bbc1a514b51dc611d90da8a7714ec14289c68edb2bec56c827f12b117666478ec30bb23b1a3b0c8a5203d0d4e25d83528eb7227c8b189e28eab4014557468d807e1a340678ac88d0b1a145024227844e4022131c26307711d2e1488ca8819b00fc0664449856a1124899412f8dc204bc15f43cf879e1f34611473f81ce0a5404f89d088e711cc3cb473b8cbe2672392cd4b22462b7458d8b6a8e4734246f5471d92d612945ad4525847e3c02064c0c90a491c3e2b5858a8c9b42cc2ee840a88031f6c1fc85c0879300fc031437793aa1e120e5c3cd079234e2002c00503950d461c0835084cf2e9c5f487e108022db203bc077031e15c43b6823f0482099a03bc23f048215c403b876d04cf2d0c6a6407780ee03cc30d86bd034a2edc11f82410ae200fc8658b290b0a22b203bc23f04ce01dc38742679b8215c4266823f048227bc1088d4c80ef0d6c120857103ce13343b68819053e19346f1864b1cce353466680771cde099c1bb470f84820ba2084c0410b2e042237ec98911b609fc4c2430f81860c3a36dd11913ed1b4e7e88a0a8d7730dc60c82e718891ae662a8c2105ce320235bc54b072e232a246c48d09751ad601a90de8d5f3f4459a44b9897213da350c343072a248a34ec29322d10d4623d83508d270dc433d4449856e19fc370419f8d16067a1fec6eb21f90d7e4a18213089102260798af906bd0206040808907f91a4637a8f7e868f1bcc1a3468789e22a8a318cc3118ca23fc63c46078c62181a342c243142d0ede208864e820f0edc083467b878e24fa332ce09042631da32dc3cd1a7903560ca80d50f5518e625a857086a7126427b435186a20d4c2a490a08b4b)) (q (ReplayFast.packedGroup 6 0xbac12284e710b61762175c48f09d60a62140c64112121b5427386a30ded037611c8259125e16bc06c84f70932273c121828116b103660f68af7007603e418f8179167e025411c823f037a123c25a8259048a24bc27583d7204a0a9414c8c3b03561dbc7d885132376256c06c87b501b909661ad8258812b025439682430443101482f8544842b257c4ad409586b61cb412c403b848608fc110800703ce085401d89e3012a17944b48e5c8443462c11c823f048602dc77181ed03a60bac489872d124a45cc47582b506362d4c3c480491ebe179419a8aef149215d411042eba3160962018c03102190b061218cdf12410ace8dd8f37004d0aae1658f3b22210aa612182271f0d0a7e12183b6853303b42a342838ae23b2c1c090c48503101c5a384a50b0109e624b84b884b3090c4f187910bca34ec1958c90823f04c428f8015a1d6096425a80510cba04c45c285151eb60054008856b0c4227340cc87991f8e047c82f86fe84b304c42b586190bee39a42bd8a6116d23d6c00a8011001e168c0ea902710820eac83d825917e2340c65542599d6a0962139c273189504c60988207840e1872139cde719d21d5c6c542078cc203e2098c207101204c2103c61d0cc209cc0478206826315ac813816d0b16204441e91671eb60054008800f03aa43ac12c86570cba12d410280510262168c55f83f70fde1d44843823484e73d6c00a80110ad607548759027019a1e8441e881104b212d40288901026304c4877845084b315ac5b48a610919081e103824308262132047c2590b46023a12cc50501f1023e28f80f9204e023c066c3cd0199023e07c851f076a0964047820b140e357a12cc0f90a3e191412c827303aa3e4a139c0f92166428a12cc3cd0d65081e20888e8823f1bc45a74035806a31640f5811f192a024c5c382070d86096401a8c5903ce435c63e426b8e822a1a12cc2590bca024a12cc03518b2024c0f38c6d0af2096464a8333184909662718093023e32543618207806a31641b48206823f00d40c78c5880fb096408f807d05d509662cf8b070722048c1f582ea806b309401a826b038608ac13980930aba0964299823b0b5e325a139c0930bca278c0e1822a84d7024c63985a10bca070c8c18ad3079a3092131c3c5093509861ad847884b315744b380a3184908f65f280de840f079c63641cf87aa160a0ddcbc90217042c5d540a18436087404d80a10aea3efa0d7c0f304c506460ae81ec81a716bc88f40cd99d234e40898c30814f34cc16780210d5902562f28c908063090c47c80e51451001e0f58191035e06ac0be81cf014e090c15a818f05a60a5c11c80070062169471686eb13aa10447c88161019a093c1f183dd0d4a16bc04a876701a620346234191817a08fc0f580a91d9e073c05382b50376063c00381730b4a0b4c375867f040e08f41c3838322b225f40c8423d951a15a2103c53d0ada3d940c887c5070629620e7c23f03d62cfc0e780a703ce0dfa0e7c0a704860ad40c7898f03ce2efc003864f082a081a053c179167e08f40f5823f048632dc0c782db05aa079c0be80a9014e02b41308013039e09cc487825904d623343418621160109ae76f875502c1096612c826a84e72cfc5df8279222618fc4e087c5070612fa135c90f04be15c476585490a960d5455783830ce1098605680a7031e06ec7aa8f850a7e411c55783ab1a92058211ec1eb031e08fc15a8007a316079c00382159a5e322472c84fd1d7900de3b684b3006e08541218407154e1c7480d42158486101c5824037847a101c3b689a311c6240c4de4031848608fc018803b13c608e40f3831504fa2cfc0dd8ca3222600dc47a838303a202b413882150822058210ad05f04860f741f189f7072e224c7dc830d07f9074612184dd179a23e201bc1e7167e09f411f80310076328c889835b06ed00c611f81e7062a09f459f803106e20dbc395836d186631bc1e38037042a435c2b681d10bc6004c4338cc5089e1fe43c3876304b20a6463f425993ca444c7b14215847e079c018837106de30cc1e3831506da0d6c13e8afd0aca08541e485e31f061e1c3c687af0fbe0a7c66282c11f9610aa10ac35b04fa2cfc121827313d906466218666806307ac18a8b3f032200c48898207a2a612fa018ca59062a07ac0c88387040e12ec59f8315070e0854018824f923629ca10ac0ad0376195c3578cb6840f08e418a8387091e0ad40bc8243040e0854018856d03a2195c32e858b00221e5c4ce8173223d0856121844b15ea479c1f1419184862efc52c838707060d0c25a820680630c546e181eb042a40940c88031177e093c87c8280849f18e476585710ee611ec862421583d60c541f18d4f122e252c10a83930ec9085618a845f0ea636648818c4a83230c546e18239056a07ac59f824309d6409422c8031087209cc04a8d4907ba245c1418ecb0fc6098204ac43909ae05e42d78bdd09aa2314159854b003a0ebc82f82d280630c543b38d95188e0aa41358c16800f0c542b08dfb079e1e247af8007192224ac6354007862a37ec2b083cf0f123d7c12180b7006209645c089f3000e3974685880b0bca44c44c885951bf212c41f28bff15e900ee0f5831503ce0aac1ad8095032200ec6fd82150bca308c1ce8d0a83230c5460280b70ac2085468a8b81186500ee0f581e70556) (ReplayFast.packedGroup 6 0xb6a00fc031047e1b8400f4037870e00da01dc39b09e61464105403786da0052018c179167e001c0738239047e07ac0f4809f006200dc7fd82b7052a037413d8bc9002a17d4450803b1b0a346a01dc24313c62f6c25d910a806f00c411f8f5d000e039c04f860903d208e40bc8b3f04fa090c15a86a501a60a541ef827b0c4a1b2c3f18b910fae24d425882f48063001c073809f047e08e40bc86eb0c2e196430a80370d4a2cd4069911f0f2e16a41ef81bf002237fc7ad8030806f001c073809f047e05e47fd82b7003f024c2f2801e80631cf41c1801584860054543401f8486408c2724015800e08fc13e8243002a250457281a10dce1e0437d84070fb2090c00f8403003208fc572894100622c5442e8b12806326ac003827d0a1a2c4c07986cd0b39007e121894103462c5a00cc0070a262f2c8b38aff01cd0056208905f047e27ec0d7905f000e08fc16d89fb02f200540738239013e1a9406983df0fc62b8c1138fd10959005611f854d003e0704413824d1259001e00a8031000e10341354015882200c2003caf7006e004400e8869035600ec00380f70029001e018823f006e2bdc008801d10d206ac01d800700320a7c01883b116c638cc0e5403b847200c4121805100762d8c2d7805a80a300dc0088031076201440318f5b0505018e57b80370022007443481ab00a200c41d88d491c66353a01bc03700a300c41d88eec806f00dc11c8179167e2bdc01883b1015a417c841827100c63dc40368d4f0506409c2b5805123a611042d1808f08fe0432036caf7015a09c401883b10a2e222403685d3054d01b64e4851e80c708e405690830062090c01d805b95e6016a01dc031047e0a7a01bc031047e00dc00a803b053e37ea01dc037002a001c00c8239015a420c018823f0076089414f87ca807708e40038037002a0064056908320be0f9479a8031076208fc05b81d50e4a148200cc23900620ec411f87b313ce376a00ac007047205e459f8af700620ec411f81ed0076005410290db070a01b483e801900c602543578eec80db00ec01883b1048601b43528283121901b659f80310762090c78589e8802b00ec00a870f0ae1005601d84b508720054031805310fd018e0bc907d00620ec412187a1023e033414187d6803305e483e823f0cae402c16d4015800e07b411c80150dd618cc29186a5169a0794365801904b5005601883b10486147c00a851520be2c0441d8ddb0fae16fc0a9403b800e2cfc01883b1194235246a78387070618dc29184b517ea27a201bc031006e018c02090251a9d00de003803b167e2bdc01883b1047e09dc102863b00da00dc75d87b320be47841cf9029030d01b659f8007007608147c682390a7e08040188243093212ec561805b8822278a01dc23902f22cfc01883b103da2fcc0208f670a7a07943b78e78806f00c41d890291bf500c611f805b0076090c32784070b7a00c401b905f05a600ec02d890f000e01b457b81ed037a026418e8d9681332cfc6568239017a152c79e8eba80b700dc0188007007608fc04c805b15ee08e45f9831d01b2417c05e913d0505036601d823f0132016c01b8031000e07b40de848f049e090c7168407056a07445389009203613fc37e81730ed9026601b883301c600ec0b981ab01b218dc3e3823f0062001c30082d5013210b415940e3967e081411f803105b6014c22340d9847e00c482f88330c6e0b6c357898e806f00c40038037047e036431b80f91066038c519838703da0e0c311905f05b61abc22340e3847e245c01882b50552129425040d9807608fc4834037847e245c0188007056a00ec46080f91942090c7c3822704fe12bc2a14031806e00ec0188173047e090c716905f080e07442da876c806f00c411f803b048600dc317905f0c02026432784070b79026659f86370e96081488990ff09c60e0c31181bc806f142c018c0e301b200dc11f803b0062241c04c89730c76190483a9152813308fc01882430c9e2cfc65186e51556467c04c81d3120a171c09986ad0a1a25dc079897b2036403c36087cf07721d7c106821c82672cfc13b8099233e079c2fd90750e5d00c611f88270c6e111c3e3861701e605845408a0b0da645642d48eed031e0c7c0998d1b056e00c41dc41618c6e2cfc3a540e381b200dc11f88270076180403680ad0c6e1bac333906b0c2e438c36940dd806a0df407140d9847e00ec02d8037047e209c01d82430dfa243c0b08e2d07fa1bac30a8407049e185c7c88501017a074453882c30302402205ec0ad0731016e12189ec806f016c01a803701260df40d7406d8486193c20a84be806f016c11f803b0486024c05e805b01260d6c01b83e50c8a179405b81f30b2900de02d8035007602dc01b8eed01260df406c806d0c0203cc1dc83d103ce06f425a819717dd0366049823f048602f62f2864e80db18dc8cf403780b608fc01d82431c5a101c127803714e2424c160405b847e1b8201dc03b031e00ec02d80bd01f208e411f824300da123c06c84eb01ba03b457240dd89d6123c11f905f053103661218245044101b611c84f711f609e459f8bfb00da05e41229173125e0dec2aa81ab0faa143c81f8462817b016c2a8409590fe0b6a02dc35b012a08e401d823f048605e406c8259125e16bc15281ed01ba0e0411984bb04620a0402d80bd0356)))) (q (q (q (ReplayFast.packedGroup 6 0x90412241818d32093c375802304821b5431a8a0d011240040c0825704ce1084056841b1559099e00c841b1561095e0798dd906520702127c0230d4a0dfc34c86eb0daa18d45068a8b180e0224127818109ed093e20d911d1c59091e01180f28113095c3758267048e2a2c6038023049e022420d911d154d099e30b861502de0bb454d42598c6a28ec0d0425781ba1b1c20d90b3154d091e1208524847f185c1ce421585a21bbc38442038ae210fa0fdc3cd051107de0fb86d483cb1bac53441b183620d9a090c2bd02410776320831283132aec1ef4185841e1194332417f856602540f2414b81da0472098c2f3082e175208dc1ed046e287a08cc1790111043610181fc81eb16bc0a540d18c8a373c6e38c4b1bce15dc19c83d319d1032e1c180cb070e1dc41208189012a123c07180cf021e08ec0ae892f066a0852067c38d07720ac41b891b302320432065c09506b601fc1c38383226a123c4688241210e08ec065818500b2020c27480ce81970574771807f210e032c867883b019f2f141ee89510a2a0c9c0bf8c8e819704fc6fd892f123a376c1588a43017205c41f189fd12e902be2ef8add16d607ec3914095815e0e1c04a80af10621a4485a849909ee328c2e7801b216a02bc4188385068a025411d815d03da12642d5908707de032c33180a5063a077400e842d04ae29ac11f89b481970c7c33180a4812b02bc41890b5093202bc85a81eb106202545a1849e812b173c00d911d07de02bc348838703d242d40f5829504760e141a288310bce0b5414b80cb04a609b43da82551586025430e84390ba2046c6b7880d1d21025616d8027048e2aec1d18359012a0e842b5851c8197173c52a827b0b5e45b2057c0cb015e0fbc85a85cf070243040c690e0819742d46cb40afa16a032c6cb80af070220f47c740cba10e173c88e90b5019613cc25d81930f41032e0ae85cf223a02bc1ad80cb0762353c1c08131019d032e0ae835b0196333c63284791861032e0ae90b5019612ec1a182330415032e85a848f0b9e44748438691019604340ae80af04e6039408989a50735032e48b8375236623cc58180ca819f033c1e68c30819f3cd42ef84df079a03ac1338d56819714ec80440af9efe42d40688f730932096405786f50d7a173c00d830d0082077400e80cb019e05745a183cf0e0e03d21e7cf4716510c361c380d184b23dfc35e90b50b9e438406882a700823b3212cc1a51efe1bd435e90b50b9e09fc07a8041166e03d4020838681eb173c00d8f7f0dea1af485a8475004e432c0658f8b21c2126427b829503d20c32057c3d50b9e006c7bf86f5079e1af485a823b02ba07b412c8831070e0e1486d8b29003a02bc15390dd014a16bc3e580f50932198a12cc3d51efe1af485a85cf1b2e0e0412c80d121c10f561e78f7f216a0d6c37a86ed07ca010401485df05b605942f58d4f0c3a09fc4888ebf1a7a324c05c85ee879f3dfc37a86bd216a173c14a81e9102a010459b838686930f3422d42b98dc60d220d7d0c906da0ae40d740a7881a0f3a003c007014d0d3e003834e879f001c43c43c9800e2c721e3c00710f9005600a86ae83bf001c0ef43b9800e28821dbc0070eb50e36003838c8767001c3bb439d802a1b4a1ccc0150d6d0e5e003886a8727001c2c24059800e01621a3c015068d0e4600388008113001c0444159800e05621bfc0070899035600a80d485ff001c17f430b802a0c2a1bbc00713890c4e00a831286e3001c83c436b800e10621aec0071a9900860038020817f001c05f4355800e1b42037c01500dd0d2600a8588866b001c5854333800e153a195c0150731073600a81cc864f001c595431b802a203a114c00704510c3600a893685ef005424242f5800e377a175c0070bfd0ba600388548583001c63a42b3800e0bda158c00714390aa600a9140854f00544e5429f800e22ba141c01523a9015e00380568503001c430427f800e32ba138c007135d096e00382e884b300541fd424d802a2532123c01515bd091600386fe84870054328411d800e047211fc01523b108e600384c48463001c2684227800e234a112c015212108860038896843b001c598420d802a26ea102c007087907ce00a834883cb001c78041d5800e452a0e8c0152249072e00391548383001c57c41bf802a39920dec0150fc906c600a86808273005409c412b802a04aa0d5c01517f1068600a9014832f00547e84187800e400a0bcc007114d05ce0038ef482df005433a4161800e3f720a9c015141504ce00a884281f300540b740b5800e02d2073c007048d038e00381b081bb001c44c40d9800e223a066c007114502f60038890816f001c44640ad800e226a055c00710a1009e00a80268153001c43d409f800e21ba04cc00710e5025600a8552811f001c445406d800e21b2031c0071109016e00388bc80a3001c4634037800e227a018c0071155007e00388768033001c44e40158b1a001e0038031002a0ac40188015000e007c028905f1f6202ac01b801901ce001c121865f0ad62672028c0310bf9005600f81ab1ae6288c2608015000e007c659836b003239a40734031800e039c018866100a215ac1c34031803e08fc00380e71f6202a482f803113623c3a028c00701ce007c7d880ab20be090c011873a8063001c39f861c803f001c00f82fb0062) (ReplayFast.packedGroup 6 0x3e8c3c38f69060a0904018805103d607a404a807f0b7e177c0448c671bee38ec0da8b81009a01e42cf80bd067618b437c85bb024a03f404e408980ca0d6c4db401f80ca007c044413d8476023200fc05103d6007c03f85a704760a9409e8d051866050c005807123c642ac0fe8297059e0a743df81511aea2a2c530415182ae14a20a1c05103d604f46198d0500ca025403f85bf1ac208ec12085a701d6007c1f7814d0f7e05440a18207070235d46ac852905421d120a1c051186607a468a804d00ca025403f85bf1ac20c24682814321490546699866b03fd0536615866b0f69050e032802f03660d6c0768ceb204e102c8b7413d81d601440f5807f03d2019404a85bf003e04fc1ad821300c638ec6fb8079009a02e4063c02b018d03b608a830e81d7019404a805b00fe16fc1ed405b8112019200fc0eb00a207ac11d8065012a177c02d801f011a02e463384c701a2168465e85bf18f502362ef8c331a0a44142d0859f09c2349202dc241131a066c018805103d607a41f7823b00ca02541ad827d16d6169c2c981ef0b5e0b5c17887810ef61cd43af805b011a30cc6b08d150b3e0134046840923be2cb41c790330f4e13ac38a80ed16f60552075c0eb1809018e63382131865016e03185c900b5019602881eb0bbe09ac09e8143122e01942548a8e80cb332c03290a5003d050e09e85df04d603ac1b6413d8bbe0dac135411d8abe08e2028c11d01d6014208ecc0500a101fe0ae8b6a80a3090403f835b014a1f642e7918b2166245c0188285082e014203fc741012a01fc05283870706057412081431bb60f24475411b81ae024a034ce4718ce341404a835b0bbe0f3405c870300d2381c38687110b5e3da438d8fa31c76167c05e8079043a16ec261809106320f7a086c3810d2638c202ac5df00aa04342648e3918ba0b1467d410d9cd637bc1738d0e80ab2e9c3f087e90f261d3c86880551f8a3142082c5df0e462dac89180550aae194a072c0f301b3057c1d9408381060162068c5630d6902f61e08e80816b02d462b8c910bca291c06880b5017a167c5038c8a81a3131c61140bd984602d462b8c710b42291c64885e5098d02d605a818f191102d605e8315016a315a05ec1e7062a31ac6488c2307d2322205acc231912462c4db407f814a01fa018c031016a00c420b8ae2816b454404a82808167047453680bd0812106c538809514f1014e30e85b70bbe09ac029861d147e2024378815d1efe42cc1b6856b0b1e28e44f582f7002232cc8558ed30925014e02986ed0bbe09ac7bf839080a702cc029815d0bbe09ac115837d0b4d02ce00786ed0bbe09ac7bf911d01660fb451189eb1965014e0078053048212f2059c36d070e1d02044c0951bb50206007857080bb1bac011825b1efe02fa021c1851a39008e25a848f002a0ad400786eb00460b4412082cd0a4a0914138881f06ba020402e80428103070405680d90032184433b842120a21ac2021c271056a023420d826712422ab409184772019008e011817f0086017600786eb09d61a9c51a867d072d010e011801505a605fc0078447004603cc25a848f002a0ad433f8043223a2a1436782990836072a021c00f088e038c00a86eb0d963b2c239827d03d207ac5eb804305ea0882021c35b216a3cd410780af01ca0b02011c4b5091e003c3758b23025a111c011862910fe07a4859803f830e0882011c4eb0a2200fa00ac00f0dd6005413e8293052240f489986ad12e619fc2758627091e008c0d5803f965e03b40824023801e39c488e825a802b0ff4007c015004600fc147800f00ba046a007c0230526008c01f8181001e19f452986150c2e1bac8da866d068e2d2412c839f1219003e011803f051e005437580431472003c02e8fd9066d017614980228087008c1498247002a00cc01f8ee30046060417780890c8a46d413c90011c5e141c145403f8046060430a86170cae010c156815303ca05f401f834d0449010e52986170c2a05ba01fca530441008e5298221002a060430b86eb032e008c33082ad141a19fc01f804305720204111904480871c040f6403f8046005452986610cae08fc11481de8047065c12380150302185430b80230dd600fc3558a8b180e46d4021838712f209e2021c6d503422a2c3018c07008601742d581ec80bb038c36a81a1151602cc1958f5b049606541518373073e216c1058c1316663782021ca390622003c2d88435046900fe0cb8a530dd61b1433f8fd9007e010c08682f48087004400e8f5b054e28e201fcfd90cfe1a6c123801500460a4412781ae802b185c7aa81810112004c021803f002a18d432b865920c6206c283884f07c6245a00ac6eb002a07ac3364015808606041f1814d002a2cd434d801114a6060430a8f1500ba457c25a912080bb008c0c0814d008600540088b351e2a3be44c68661001e185430b8219016a014c01f801314a60c8c0f380e705fe09d451582cd027a065402e885b01a1053637581810c2e18540088013008600fc0a88657039a15cc04480230c8a1aac33e843b045a095c0e78abf1df20ce44c6814d1db1095e0c0804307c505460c0808900461bac3558dd11036213c0a883e31319093e34d818101120d6c0d589271526206c1fa8983109e08448de88d523b5060630a861703020bb40b7c16f044106060c0850d049e)) (q (ReplayFast.packedGroup 6 0x46413f82310db2081201cc0030aae0d6c88e81e9052a099401687ad037500b62ef8038803f007c011c02300dd007e1f7911d210e1bb47bf866b0476007c1ef83e31f2a46c418f80e50bba0fb401688110e86005c41181ed04ee2ad2016c0d305a604ec834401f803e0fbc88e908706b61bb4335823b09d6143428980e3005a408423190ab002e01440f4829504da02140854051853225ec0ad402d8a2600b43d58544805b13ac3768f7f000607a414a8265005a346c5ed8bd6805b13ac2ef82b5005a155c01cc72316fa2b72016c37117b6402200fc6ed1efe00360bc84090b79000e0018191003e00e411d809500a217342e5802d0ec2407c006847b1af60c741c3400d805a00e400180950322007c11d815d001a319c1ad85df104a0e0471880530dae381a029cbc71a0900b6028801f007205740068c67000638641209087012a0d6c1c18e37063a0bb402981c5001e17e42fd8e411c1600b48f188cd023500b60278071034a3634269802d03721c32029c159175642b4218890880a3000c0c8800d003e00e40ae8e1904820254859815903c60784028838317560c7c18e90ad1f1a242408780db0c0a090c01381b101c6109a028c00d0006007c01c815d1c3209048598c67032201441c08d0507ba02e408e4051803e00e48598051001a000c0ae8e19048202540ac911d18ce0644843823b070e391c412818d022e25ec7228d05187617c40b04051807202540018191203e007c11d8761001a057470c824102b2078c02883871c8e209418f831d12f635ec0ee83a503e5014600f803907020f8a01cc00d0bbe09ac01c85cf21660574633837b0982391a01cc00303221f6c2ef826b001a05741b2400d803e0ec42ef800d0b3e002c04991290ac609040288ceb08e21d247d185bb0d160b6c2b185df003e0ec40069129000634ec0288ceb08e21d3439380390b3e2b4c03f800b012608ec1528389027e30ec6198113220e03a46b388b11a51014600f83b10bbe00342cf8ad30386000c005809300fe44a469d824100a21efc11d82a50ac60e24029868b025a16ec16987eb0fea0a5c3b1874f01921e0c6b385972331014e16d8165187622046b840518f5a0a7409682d48017167c005400d803e0ec42ef8051012600340298d61098e082411d85991d1607fc1008011026e1e8c84382ae80a7136c02880930422007c1d885df15a60f0c2d0869500b60f5c749400d80a2024c1088563003e0ec42ef80531baa071c01c8ad30e9a09742cc871f1d16024c00f83b11ac2003459d4051803e0ec42ef805109b6018c03f805b086e16843fa84c70e9e2e7c6a8405b89b6016c743406380a6090426d801f0762177c843807f00c616846928fad0e923e8c271852f0d162332031c23b0386007c1d885df098e0232029c4db0ac6007c1d885df00a60f5c03f80630b422b4a031c07f003e0ec47498da31a4a05240b880b918f5014e0e184db0ac6007c1d885df00fe00cc0e487491f462f3c3cd8e8680a301441098d6080a3158c00f83b10bbe01446ea803908e22b4c12e87450a6e16647458763047630ac0ff899f1d4901460288f1f003e0ec42ef81651ac2131c2cc85a11d1603dc855405189d60f7c00f400d80e242aa005c21115a5000e005800d0426000c00f83df001a002c001801f0762177c11d85af03d2019405c806d0ac63eb42638759071605c43a285310b3601d40398e931ca605147ab821f0e5203fc7de400d8016070c00f83b1001a358411d808d0b5e01fa006c00320aa007a005c0510016063c682400b80160574633400b82ba000c00f83b10bbe08ec1ef81e90b5e37dc03f8e07009a1c0c3e4837b0e42391c3fa8bcf0a5e137c34588088007014413e801f0762177c1eb823b07de05740f482410006341471d8df718ce041c01580b9061201e42cf81b5009a38dc005807f0b4e05343df8053153a393c031835b06f6391c8128d8d0186075c29c800d0ff60f943db80c506a2110a031c00300a2007c0ae83b10482341463380b907ae38ec03c81e91bee01342ef827d0016169c0298a9d0476041c71b802b0e820434205806880a72fc4352805305b60d6c09f80c6801701340da8079061202e40158ba513c2026438b87190e4214b47ab86f907761fd47de88b500ce14bc08180a906f61b7407087048007014400f815d07ae000c619806301a232f2001c0030ac6014400f824103d205741f7823b07ae00bc044807f042605346b08d150f7e0c242cf804d001602746ba8bd90e8a075c0dc8ceb0b2e359a04ec051003e08ec001808900fe084c0f48d1502ba0fbc120814d0f7e002c02683d71ac20c2401781b317e21a9402982db1ada0d6c0b280ed19d5002e00580711de607f4859829702a23f246ba40898ac6014400f815d04760f5c1d885df027a441406880b9071616643ac8a271d15000e2b18051003e09040ae83d70762177c04985a7027a028c068874d0e9232f438f8fa30172000c29782c70131014600f805107b9019600f83b10bbe23fc63d4051803e0ec40f481eb04763b8c2d7807f027a0144032835b11aa0e1c1c18c67021a37da032c1eb047616bc00f83b100fe04f402885df04d6270c02dc5df003e0ec43cd4051803e0ec42ef8e8711fe38c200fc06500b6007c075835b00a207ac771860b233202245748d04811301941ad83170f16) (ReplayFast.packedGroup 6 0x16411780d4801b038c00e86e1084e00342fc8431081600ea006c1b10875002e0ae802300020e141c38095003e0fbc11d83bf03da20943b0901f09063914005800d00120b6c101400d89ee0fbc1df8003014a089c324865a80131814004400b82ba0fbc00083bf0046025400640099162247c0de400182ba00140ae802306b6000c2ef80010aba002420e8ba6801300ac00180010aba0574011802d070600940c8809506b6007c11d85df1a622e3401885af00ae35541da800b014a35041ef803509d633847c48f1307a21d1402580bb00123da403e40358082010a018c15d0006177c68f9123149e16843a391051ebe0ec42ca811f08c100ae000815d00460d6c143400182ba008c0168383004a0644247809506b608ec00185df006200ac05c80351c262eb42ab83cd014a0c7c01e8e010b5e015c1ef8e35061207ec2cf80792302010c6c181131186000429a870d0e2203047b4871b1f4602f419d80910b760fac554404382ca0754077403d879a277c3e4403584760574011835b004a00b41c18031017200ac00185df0aae2fa2018c0030bbe2b5467a8cfb060e2e9c2bb804f09f21f8466a879317260b8c67e846b0b5e33c40db85e91ffa33fc2f984e319e500b60ae8023070200c2012c02d004a00f46bb402d804a010c0ae800503d2008c1ad80030bbe155c14a826516fa37b43ab8d0c804b057400f805105b601440ae8023006200d418f835b0bbe000c32285950fce1c4c05990b30086001404a801f0476036479a8025008e005c03591e3005a0e3484982b0804b057411d8023012a00c401a831f00a2036479a813f003e0b5418e83b107020d6c2ef80030c8a16543f3871f096a42cc247805302c60f7c2d78025233a009c038802d07c2025c359402d82ba007c0288023210e23341248031070202cc13e804305d60bc43bf876b0006155c0f4835b005a2a7c082405382ba00c4011831f025608ec04a80d9016609f45bf816880a30574011803106b6177c00186450b2a1fa43a78043047a0012021c15d04fa123c00f908707de08ec15a80430de2198414880f1016604bc06b8325034a2dfc0b6404382ba008c02884bb08d6007c15f8043056a07a41ad90870476000c09780d7055e16bc029838109c63cd402a405382ba00c2028c15d003e1872021c557000500f60ae801f0f6a0b6c16a81e9004602541ad83ef00060a5413282550062155c1c0802d23a2376c48f830a80730574011809504761d8440e8190806b0574011809505d2376c00f908707de08ec0198011003a06947b38f5b0a82102c84a91151fe60e04148835f04be145442084d905aa16b2019d0b3012a0ba46ed908723c63c5468d88cd0bba138c84a843910820d7a018c023012a0e1c1c1803117de12ec2e181912166005c5db86610b96478c0198ddb00860ba2019d145155e038c2bf403180460e1c24783831dc6001404a835b003e08ec001913508f612d401881e900660f8c1ee85af010609f42ef861d052a09940168b7d0562033c4fe8d94806700c40f4827d00460e1c25a860b1dc60bac0598005012a0d6c11d80030bbe376c118822700f61dec3af829504ca00b45be81ef014100c60118387096a025400f8191001a032a002c023012a00141158038800b00cc0188023012a007c16a8297006a376c1028add053a08ec04a8ddb15ba16bc1ad817f027e00f415a80031532014c2ab8051000a1aec0b28c6480a728fc7ad8011215501460018557000a31a422e9008806b008c04a803515ba00e62eb809e806b008c0bf8033047616bc00f82d5053a000c011835b07be05940b19087187600c418e82970bbe00d430e8b710c8a17a42ca87e10ec600e201ecc5519020d8461040398d722c8435d4035812a0d6c843823b0006155c1a786b9000a31a432a90b3037e42541aa86068067007c01940058006177c23c8c350bda00143f48595024e192c60e81e9016900163b4874f000a0942019c2db0dc200d2018c03100463b8c04a835b0006177c32290b322b2165400b8bb70fce1fa48f180330f1e1d3c1a48add062e076462d40318062008c1c1809506b608ec00183c5007201442d78c5f0b3e00f4131836918a207a43b0822b016a30ac80283c880a3000c62985a10c162b741314039878a2ba2018c02306b6000c62d8479184d008e11d80030bbe09ac1b7837d00460d2461389c32252131c65285a10f09008e05f85cf2166000c2ef826b06fa0de400f9087047600c41d880230072014c0288c2f18c644a465d40538762177c1eb85af072a42bc318405187be14640c984b6807302fc2e780030bbe09ac1be8379210e108c5664031814e0dac5664023817e000c2ef826b06fa007c843823b004600c42d7909d21ba14fc3d48b188063035c01a4023817e421c46b85cf2166000c2ef826b06fa0de400f82b500462b740188417078e04c2018c4170471008e05f80030bbe09ac1bc823b0b5e08cc535829d07be1704275819104fa052a00fc6ed1efe02fc3768f7f003e376c011835b223a000c018812d022207e449781e9052a155c132802c8063007c3768f7f07de19ac88e9087047600e415a82b70d52346c16e8af10bba3b7c1d482c3006100e600f86ed1efe0fbc335911d210e08ec01c86a91a3607c42df8ec11a92177457840398072007c88e85c50dda3dfc11d819103a6))) (q (q (ReplayFast.packedGroup 6 0x5c23387b90345008601d8035063a0c5432280050062191406e803d10921f3c3e1802107120fe401d8a7d0fa21ccc09184ed094600b4377802700661cdc0554033833a0ad40a3866f0c1211a2013c19d024600ca002c031007600d40088005004d00de01f8037083600ec0268005007100fe01b841b006a0f64289804d007316d406640378836037400d8019006a1b7c322803d10921f3c3e1802107120f72019c1c1029d008609184ed006200ec4df84cf015a107c1a190ad002e015c6e680b68037106c06e8031006a0e541ee803b006200d41ca80b114fa128c3228315063e0c7409c834103a20934364803d09d6107c06688490caa1f4c3dd846680230b4455e85130f4a19e40029076800f013c0cf800c800b001c16886ef042a00143d289731ce22a9455f801b0022069445c4005800e0b440028fb30cf2008400a90751795008616890730dc61bbc0d6808702d5001e00380210061001e34780071fc90086010802d0bb6012482580431d72079c01b8381006500de2b8812d0f9500ce0168eb903ce010c5e5812d125e0102010c02d2096003c0108d331fca010c0968352804f0fe401640178156106c00e4005804e003c84489b10a1a1a7c3528033000a00e419e833f002e0d5c23e8a23006d005e34f8699004e143400790890066001400b8039067e1a9402f8061096e2c9c01b4017875e005c546403987e21ec43fb4005804e0f5c1c38033001e001401c916506790016352869f004e143401983d70d32003c844803f0ada00147aa83f10f2900fe1c3800f007e33043f9403f801e01442ed83f30332423c0fb4033804e0f5c39e86a5001e0e0c01984c1070600dc2538b27090e2c3a01bcb43008d00ce007856d0c3e17ec26085b9144634844eb4027807e003c844869f0d4a1c2434c80330756018c02c833d033203e42b58065006e010400d83431a36190c7f2844504a60114013405980b201962d6804080c7168c0028ae1006d00ce1d08032807f003c84481410d4a00fc2b68d1b008100fe3528647075a0e9c34f800f0a2e187c0cc81a50bb6059c0164001800200fa02dc001076d016600086da80af00041c9405580022a9a029c00113c501460008376809f0004811404d80020d72025c00109e901260008362808f0004199404380020bd2020c001053d00f600082708077000412d4039800227da01bc0010b6500d6000824480670004486403180020882017c001093900b600080e6805700044ca40298002297a012c00114cd008e0008a36803f000401b401d80022482009c001155900360008ab88017000454a400980022ac2002c199067e00542f04003801e3c1a000c24102ba008c0008385000a0d6c00185df001607a4004800d0026126414a855704ca2df468982871be9004e85985c3002e478a006c009001609f4175815d0166008c0008387003e003456185590932421c32688cc801b02541c686dd05f223f415887810df63022004c00b02ba008c000809507de00247be8489030605ec0068ddb0026057400f801d03d200040118387000a0d6c5618559004a059479a820f022a02ba012c169204e102c14a401d85b61562009c15d004602540068ddb00020fbc0048489031605ec0c18387000a007c843823b0b5e13a400983cb0a3636a400e811505fa09ca00ec567122d004e11d85af001a00041f780090912062c0bd818302ba008c1c2834b070e007c8438013026601044208168802704fc0ae8023012a00346ed800107de0024244817b00160bac059807103b600041f784890306421c11d85af09d207bc07d81e904fa0b7c0ae8023000a0d6c15a814d05e21e043bd877d0ebe1d740098217079a0072006c00107de0024244817b01f6057401183850696002c0f4827d05d602cc16f8387000a0d6c00f90870476000c1d8831f041a01c400681ef0b5e0f7c1418519027e076c15a814d05e21e043bd877d0ebe1d74009801d042e33f41988cee803b02e40638049009a05dc10d8df11be6132c0474013800605740118001070a00141ad85df0072191420e8594801b000400483ef02ba008c1c3831f041a0c74244800b03d200141ad801f0006003437082db01be098401785df09923432006c18b02f6022c19682ba801305740118001070a0d2c00581e90c7a0e1c04a908707de08ec241800d00260c7418f8009048604ac00e802507ae26d42fc840b10450096843815d004600041c3800b03d218f40068013047602541c2848300120c74121834b063e04ac00e802502ba008c0008387001a0fbc084816c804b002c0ae801f210e15ba00ec5af066a06246ad82af003a28f40ff4013801a05740118001070a120c1a58387012a007c6ed80130a9615042188f670a2a13bc00890ab0415004e0ae8023012a08ec1188ddb001609f417580b300020e141c3800506b6007c00185df005600440098029064205cc019843b0c320bb411385570bce01ec012877f0ef607bc0fe80f50ed61d7c050826f16fa09a42c8402b9bb60574843823b00063d9c7ad853f0816089c01285af066a42ac00e843b055227a45a1864913e100963328649158500360ae802300020e142418095003e08ec071800d1bb6147c3d0820b066a118c4ad81950a962f0a006c0e302ba008c000838509060d2c00581e90c7a09f41c38095003e08ec18e831f001a) (ReplayFast.packedGroup 4 0x1e09f805b003e0ad41ca80550a02005c16c800d20b2107c003801308721244344879d154608cc0ba87d3065e2d42003c0550d3a03cc0034017872a239c40f850d064604d43509062801740dc01a40058006007c00082fb00563fd400682b5059600943398413001600140188301046e008c00b800909e204a482682e10eea1bec3bc86871f9a00ec00cc48f083e11bc8728012802f007c46b86c500aa13fc7cb84cd1fb2123c34b8666800b069c001801e80030ad40008004801f016c015860f00110016059902d0f021cd40168003006a00c401e801f206e477c0044001800a07a415a80b3205a1e0437d86e90352003c2958035006200041ff82cf1101003e0168003007600c4825802e800b0ad4059902d0f021bec00784cd000a0b5428486e9035214ac00d8035006200341ff84f100110016002800f801e0174040400f856a02cc001902d0f021bec006801d03460152001c41b01ba006c266803b0042033400786eb00ba000c01a8031103e144c3728019007a009c0568f710cd203ec00b827d1ac5009e248900f0fa61f3c3e087c3020202aa010c5b50099006e20d803b006a1b7c32280dd0946006c00c84ed006e0c5418f831d0042033432a8027015a18ac21084670f7a17944038612804f00c401d803506860e64425831b083e)) (q (ReplayFast.packedGroup 3 0xb40598003007600c4005907b20960024197801308da0152000c0350006007400384cd0006007c11b802301360004002800d082e09ac008802b001e1f3c3e881210e66009441684eb0a1a00240fa8054801f212402a400d80b606b42898ff5077a1562002c003001a001c2668001006200140d680550c3a18342be84ab0052009414683ff06060aac03b86bd0d7e22c487040058006000400240078006000400a86f30526003400e861b000b00ac164804a8003000c0188005027e016c00f819d00020c0415a823700460b9404d80350076001c004800f02460a6c39887330e1600943e187d1059a003427d80190d0d) (ReplayFast.packedGroup 0 0x180530002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26662 : (runProg 6 (evenMask 217) (s26662,get4 s26662 0) p26662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h40 h48 h54 h68 h70 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s26662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1072 u86 86),(R Z5371 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z2034 40),(R Z6590 u116 116),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u113 Z2955 113),Z7193,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4797 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1401,(R (R Z5543 u26 26) u90 90),Z1401,Z1401⟩,⟨Z2229,(R Z6810 u68 68),Z2229,Z2229⟩,⟨(R u127 Z3162 127),Z7440,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4950 u76 76) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u88 Z1647 88),(R Z5737 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u48 Z2361 48),(R Z6912 u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3321,Z7758,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z746 79),(R Z5086 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1846,(R Z6030 u70 70),Z1846,Z1846⟩,⟨(R u113 Z2633 113),Z7043,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4038,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1154 u24 24),(R Z5395 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2084,(R (R Z6718 u68 68) u70 70),Z2084,Z2084⟩,⟨(R (R Z3016 u90 90) u106 106),Z7242,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4824 u26 26) u90 90),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1480,(R (R Z5565 u26 26) u90 90),Z1480,Z1480⟩,⟨(R u48 Z2253 48),(R Z6838 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3216,Z7596,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1754,(R Z5772 u106 106),Z1754,Z1754⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6941 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3380,(R Z7816 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z764 15),Z5138,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1912,(R Z6160 u116 116),Z1912,Z1912⟩,⟨(R u54 (R u49 Z2707 49) 54),Z7072,(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4593 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5457 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2138,(R Z6738 u68 68),Z2138,Z2138⟩,⟨(R u127 Z3063 127),(R Z7280 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4870,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1510,Z5599,Z1510,Z1510⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6869 u68 68),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3251 127),Z7655,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z676,(R Z5018 u76 76),Z676,Z676⟩,⟨Z1789,(R Z5817 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2527 113),(R Z6983 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5173 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u54 Z1934 54),(R Z6282 u116 116),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 Z2778 54),Z7127,(R u54 Z2778 54),(R u54 Z2778 54)⟩,Z3719⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4749 u76 76),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1286 u90 90),(R (R Z5519 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2154,(R Z6758 u68 68),Z2154,Z2154⟩,⟨Z3113,(R Z7350 u116 116),Z3113,Z3113⟩⟩,⟨⟨Z463,(R Z4911 u76 76),Z463,Z463⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5679,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2342,(R Z6892 u70 70),Z2342,Z2342⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7694 u116 116),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z710,(R (R Z5041 u76 76) u106 106),Z710,Z710⟩,⟨Z1821,(R (R Z5954 u68 68) u70 70),Z1821,Z1821⟩,⟨(R u54 (R u49 Z2547 49) 54),(R (R Z7013 u70 70) u116 116),(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,Z3540⟩,⟨⟨(R u84 Z951 84),(R (R (R Z5335 u26 26) u86 86) u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z1975 u70 70) u118 118),Z6446,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u40 Z2865 40),Z7163,(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1082,(R (R Z5375 u86 86) u106 106),Z1082,Z1082⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z6620 u116 116),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2965,Z7201,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),(R Z4806 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5549 u26 26) u90 90),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2238,(R Z6819 u68 68),Z2238,Z2238⟩,⟨(R u127 Z3166 127),Z7452,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4954 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5754 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2366,(R Z6917 u70 70),Z2366,Z2366⟩,⟨Z3326,(R Z7763 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5104 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,(R Z6054 u70 70),Z1871,Z1871⟩,⟨(R Z2645 u116 116),Z7048,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3633⟩⟩,⟨⟨⟨Z35,(R (R (R Z4259 u26 26) u86 86) u90 90),Z35,Z35⟩,⟨(R u88 Z1161 88),(R (R Z5400 u86 86) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2105,(R (R Z6722 u68 68) u70 70),Z2105,Z2105⟩,⟨(R u63 Z3023 63),Z7247,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4849,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1491,(R (R (R Z5570 u26 26) u90 90) u106 106),Z1491,Z1491⟩,⟨Z2257,(R Z6843 u68 68),Z2257,Z2257⟩,⟨(R Z3225 u118 118),Z7626,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4982 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1761,Z5787,Z1761,Z1761⟩,⟨(R u48 (R u40 Z2468 40) 48),(R (R Z6968 u70 70) u116 116),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3420,Z7839,Z3420,Z3420⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5148,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1919,Z6182,Z1919,Z1919⟩,⟨(R u113 Z2739 113),Z7108,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4638,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1235,Z5478,Z1235,Z1235⟩,⟨Z2142,(R Z6743 u68 68),Z2142,Z2142⟩,⟨Z3085,Z7286,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z426 1),Z4875,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1520,Z5609,Z1520,Z1520⟩,⟨Z2312,(R Z6874 u68 68),Z2312,Z2312⟩,⟨(R u127 Z3256 127),Z7666,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z689,(R Z5023 u76 76),Z689,Z689⟩,⟨Z1799,Z5835,Z1799,Z1799⟩,⟨(R u113 Z2531 113),(R Z6993 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3491⟩,⟨⟨(R Z887 u20 20),Z5186,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u54 (R u40 Z1938 40) 54),Z6310,(R u54 (R u40 Z1938 40) 54),(R u54 (R u40 Z1938 40) 54)⟩,⟨(R u63 Z2826 63),(R Z7134 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3739⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4762,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1364,(R (R Z5530 u26 26) u90 90),Z1364,Z1364⟩,⟨Z2162,(R Z6763 u68 68),Z2162,Z2162⟩,⟨Z3120,Z7361,Z3120,Z3120⟩⟩,⟨⟨(R Z480 u26 26),(R Z4918 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5715,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2347,(R Z6897 u70 70),Z2347,Z2347⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7723,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R Z719 u70 70),(R Z5054 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1827,(R Z5966 u68 68),Z1827,Z1827⟩,⟨(R u49 Z2551 49),(R Z7026 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3561⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z5341 u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 Z1980 40),(R Z6484 u116 116),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2912,(R Z7171 u116 116),Z2912,Z2912⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u54 Z1094 54),(R Z5380 u86 86),(R u54 Z1094 54),(R u54 Z1094 54)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z6680 u116 116),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R Z2989 u26 26),Z7228,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z269,(R (R Z4815 u26 26) u90 90),Z269,Z269⟩,⟨(R u84 Z1429 84),(R (R Z5553 u26 26) u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u48 Z2243 48),(R (R Z6826 u68 68) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u54 Z3194 54),Z7482,(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4967 u26 26) u76 76) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5760,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2384,(R Z6926 u70 70),Z2384,Z2384⟩,⟨Z3353,(R Z7784 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5108 u26 26) u90 90) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1894,(R Z6070 u70 70),Z1894,Z1894⟩,⟨(R Z2670 u20 20),Z7056,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4384 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1168,(R Z5411 u86 86),Z1168,Z1168⟩,⟨Z2121,(R (R Z6727 u68 68) u70 70),Z2121,Z2121⟩,⟨(R u127 Z3045 127),(R Z7254 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4857,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1497,(R (R Z5578 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u48 Z2261 48),(R Z6850 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 Z3232 63),(R Z7640 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5003 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1774,Z5794,Z1774,Z1774⟩,⟨(R u49 Z2514 49),(R Z6973 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3451,(R Z7847 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5154,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1924,Z6202,Z1924,Z1924⟩,⟨(R Z2750 u118 118),Z7114,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1260 u26 26),(R Z5491 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2146,(R Z6748 u68 68),Z2146,Z2146⟩,⟨Z3092,Z7295,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z441 65),Z4880,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1542,Z5623,Z1542,Z1542⟩,⟨(R Z2318 u47 47),(R Z6880 u68 68),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3260 127),(R Z7679 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z694,(R (R Z5029 u76 76) u106 106),Z694,Z694⟩,⟨Z1812,(R Z5841 u106 106),Z1812,Z1812⟩,⟨(R u113 Z2538 113),(R (R Z6998 u70 70) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3498⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5327 u26 26) u86 86) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1942,(R Z6340 u116 116),Z1942,Z1942⟩,⟨(R u127 Z2841 127),(R Z7142 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3759⟩⟩,⟨⟨⟨Z194,(R Z4786 u86 86),Z194,Z194⟩,⟨Z1382,(R (R Z5534 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2203,(R Z6781 u68 68),Z2203,Z2203⟩,⟨(R u63 Z3127 63),(R Z7396 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4939 u76 76) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1627 u24 24),Z5723,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u48 Z2351 48),(R Z6902 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3295 127),(R Z7731 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5077 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z1831 40),(R Z5990 u68 68),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2593 u116 116) u118 118),(R (R Z7031 u70 70) u116 116),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,Z3589⟩,⟨⟨Z1025,(R Z5351 u86 86),Z1025,Z1025⟩,⟨Z2015,Z6534,Z2015,Z2015⟩,⟨(R u49 Z2930 49),Z7180,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R Z5388 u86 86),Z1129,Z1129⟩,⟨(R u40 Z2049 40),(R (R Z6713 u68 68) u70 70),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z3012 u106 106),(R Z7235 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z273,(R (R (R Z4819 u26 26) u90 90) u106 106),Z273,Z273⟩,⟨Z1452,(R (R Z5558 u26 26) u90 90),Z1452,Z1452⟩,⟨(R u48 Z2248 48),(R Z6833 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3209,Z7577,Z3209,Z3209⟩⟩,⟨⟨Z588,(R (R (R Z4971 u26 26) u76 76) u90 90),Z588,Z588⟩,⟨Z1736,Z5767,Z1736,Z1736⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6934 u70 70),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3373,Z7808,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5114 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1901,Z6130,Z1901,Z1901⟩,⟨Z2700,Z7064,Z2700,Z2700⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4522,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5429 u26 26) u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2133 u106 106),(R Z6733 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),Z7264,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4865,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1503,(R (R Z5585 u26 26) u90 90),Z1503,Z1503⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6857 u68 68),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7647,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5012 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1785,(R Z5800 u106 106),Z1785,Z1785⟩,⟨(R u49 Z2520 49),(R Z6978 u70 70),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5162,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u54 Z1930 54),Z6234,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u54 Z2773 54),Z7119,(R u54 Z2773 54),(R u54 Z2773 54)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4742 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1280,(R (R Z5511 u26 26) u90 90),Z1280,Z1280⟩,⟨Z2150,(R Z6753 u68 68),Z2150,Z2150⟩,⟨Z3101,Z7333,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4905 u76 76) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5631,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2329,(R Z6886 u70 70),Z2329,Z2329⟩,⟨(R u63 Z3265 63),Z7689,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z703,(R Z5035 u76 76),Z703,Z703⟩,⟨Z1817,(R Z5850 u106 106),Z1817,Z1817⟩,⟨(R u49 Z2543 49),(R (R Z7006 u70 70) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3521⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5331 u26 26) u86 86) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6418,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2850 127),Z7158,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4791 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1392,(R (R Z5539 u26 26) u90 90),Z1392,Z1392⟩,⟨(R Z2214 u47 47),(R Z6789 u68 68),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3151 127),Z7429,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z4944 u76 76) u86 86),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R Z1631 u24 24),Z5730,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2357,(R Z6907 u70 70),Z2357,Z2357⟩,⟨Z3317,Z7744,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5081 u86 86) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1835 40),(R Z6013 u68 68),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2598 49),Z7038,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3613⟩,⟨⟨Z1064,(R Z5364 u86 86),Z1064,Z1064⟩,⟨(R Z2027 u104 104),(R Z6560 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2946 113),Z7187,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1074 u86 86),(R Z5372 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z6592 u116 116),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u113 Z2956 113),Z7197,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4798 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1404,(R (R (R Z5544 u26 26) u90 90) u106 106),Z1404,Z1404⟩,⟨Z2230,(R (R Z6815 u68 68) u116 116),Z2230,Z2230⟩,⟨(R u127 Z3163 127),(R Z7441 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4951 u76 76) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1655,Z5750,Z1655,Z1655⟩,⟨(R u48 Z2362 48),(R Z6913 u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3322,Z7759,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z747 79),(R Z5087 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6034 u70 70),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2634 113),Z7044,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4126 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1156 88),(R Z5396 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2090,(R (R Z6719 u68 68) u70 70),Z2090,Z2090⟩,⟨(R (R Z3017 u90 90) u106 106),Z7243,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4825 u26 26) u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1481,(R (R (R Z5566 u26 26) u90 90) u106 106),Z1481,Z1481⟩,⟨(R u48 Z2254 48),(R Z6839 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3219,Z7604,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1757,(R Z5773 u106 106),Z1757,Z1757⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6942 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3412,Z7833,Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5140,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1913,Z6166,Z1913,Z1913⟩,⟨(R u49 Z2713 49),(R Z7079 u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4611,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5466 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2139,(R Z6739 u68 68),Z2139,Z2139⟩,⟨Z3068,Z7282,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),Z4871,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1514,Z5600,Z1514,Z1514⟩,⟨Z2295,(R Z6870 u68 68),Z2295,Z2295⟩,⟨(R u127 Z3252 127),Z7656,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z682,(R Z5019 u76 76),Z682,Z682⟩,⟨Z1796,(R Z5818 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2528 113),(R Z6987 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3467⟩,⟨⟨Z864,(R Z5177 u106 106),Z864,Z864⟩,⟨(R u40 Z1935 40),(R Z6284 u116 116),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u54 Z2779 54),Z7131,(R u54 Z2779 54),(R u54 Z2779 54)⟩,Z3733⟩⟩,⟨⟨⟨Z146,(R Z4752 u86 86),Z146,Z146⟩,⟨Z1287,(R (R Z5521 u26 26) u90 90),Z1287,Z1287⟩,⟨Z2155,(R Z6759 u68 68),Z2155,Z2155⟩,⟨Z3116,Z7352,Z3116,Z3116⟩⟩,⟨⟨Z466,(R Z4913 u76 76),Z466,Z466⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5708,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2343,(R Z6893 u70 70),Z2343,Z2343⟩,⟨(R u63 Z3271 63),Z7696,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z713,(R Z5044 u76 76),Z713,Z713⟩,⟨Z1822,(R Z5958 u68 68),Z1822,Z1822⟩,⟨(R u54 (R u49 Z2548 49) 54),(R Z7015 u70 70),(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,Z3553⟩,⟨⟨(R u84 Z952 84),(R (R (R Z5337 u26 26) u86 86) u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z6454,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u54 Z2870 54),(R Z7164 u116 116),(R u54 Z2870 54),(R u54 Z2870 54)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u54 Z1083 54),(R Z5376 u86 86),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u40 Z2040 40),(R Z6662 u116 116),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2966,(R Z7224 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R Z244 u70 70),Z4808,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5550 u26 26) u90 90),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2240,(R Z6821 u68 68),Z2240,Z2240⟩,⟨Z3177,(R Z7465 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4959 u76 76) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5756,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2367,(R Z6920 u70 70),Z2367,Z2367⟩,⟨Z3327,Z7765,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5105 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1880,(R Z6062 u70 70),Z1880,Z1880⟩,⟨Z2652,Z7049,Z2652,Z2652⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4263 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1162 88),(R (R Z5401 u86 86) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2107,(R (R Z6723 u68 68) u70 70),Z2107,Z2107⟩,⟨(R u63 Z3024 63),Z7251,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4850,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1494,(R (R (R Z5571 u26 26) u90 90) u106 106),Z1494,Z1494⟩,⟨Z2258,(R Z6844 u68 68),Z2258,Z2258⟩,⟨(R Z3227 u118 118),(R Z7631 u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4983 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1762 u106 106),(R Z5789 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6970 u70 70),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3432,(R Z7841 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z786 79),Z5149,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1920,Z6194,Z1920,Z1920⟩,⟨(R u113 Z2743 113),Z7110,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4653 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1247,(R Z5481 u106 106),Z1247,Z1247⟩,⟨Z2143,(R Z6744 u68 68),Z2143,Z2143⟩,⟨Z3086,(R Z7287 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z434 65),(R Z4876 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1529,Z5614,Z1529,Z1529⟩,⟨Z2313,(R (R Z6875 u68 68) u116 116),Z2313,Z2313⟩,⟨(R u127 Z3257 127),Z7673,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z690,(R Z5026 u76 76),Z690,Z690⟩,⟨Z1800,Z5836,Z1800,Z1800⟩,⟨(R u113 Z2534 113),(R Z6995 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3493⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z5192,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u40 Z1939 40),Z6314,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u127 Z2834 127),Z7136,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3741⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4763,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1366,(R (R Z5531 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2189,(R Z6767 u68 68),Z2189,Z2189⟩,⟨(R Z3121 u116 116),Z7362,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4919 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5717,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2348,(R (R Z6898 u70 70) u116 116),Z2348,Z2348⟩,⟨(R u127 Z3291 127),(R Z7724 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z721 u70 70),(R Z5055 u76 76),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1828,(R Z5970 u68 68),Z1828,Z1828⟩,⟨(R u113 Z2575 113),(R Z7027 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3575⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R Z5342 u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u40 Z1981 40),Z6494,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u49 Z2920 49),Z7173,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u54 Z1095 54),(R Z5382 u86 86),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z6692 u116 116),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R Z2990 u26 26),Z7229,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z270,(R (R Z4816 u26 26) u90 90),Z270,Z270⟩,⟨(R u84 Z1438 84),(R (R Z5554 u26 26) u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2244,(R Z6828 u68 68),Z2244,Z2244⟩,⟨(R u54 Z3195 54),(R Z7483 u116 116),(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨Z579,(R (R (R Z4968 u26 26) u76 76) u90 90),Z579,Z579⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5761 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2394,(R Z6927 u70 70),Z2394,Z2394⟩,⟨Z3357,(R Z7788 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5110 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1896,(R (R Z6090 u70 70) u116 116),Z1896,Z1896⟩,⟨(R Z2671 u20 20),Z7057,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4410 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1171,(R (R Z5420 u26 26) u90 90),Z1171,Z1171⟩,⟨Z2125,(R (R (R Z6728 u68 68) u70 70) u116 116),Z2125,Z2125⟩,⟨(R u127 Z3049 127),Z7256,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4859,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1499,(R (R Z5579 u26 26) u90 90),Z1499,Z1499⟩,⟨Z2262,(R Z6851 u68 68),Z2262,Z2262⟩,⟨(R u63 Z3233 63),Z7642,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5004 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1775,(R Z5796 u106 106),Z1775,Z1775⟩,⟨(R u49 Z2515 49),(R Z6974 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,(R Z7850 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5156,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1925 40),(R Z6222 u116 116),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u54 Z2767 54),(R Z7115 u116 116),(R u54 Z2767 54),(R u54 Z2767 54)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4738 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1273,(R Z5492 u106 106),Z1273,Z1273⟩,⟨Z2147,(R Z6749 u68 68),Z2147,Z2147⟩,⟨Z3094,(R Z7304 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z446 65),Z4881,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5625 u106 106),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2319 u47 47),(R (R Z6882 u68 68) u116 116),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3261 127),Z7681,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z695,(R Z5030 u76 76),Z695,Z695⟩,⟨Z1813,(R Z5844 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2540 113),(R Z7000 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3503⟩,⟨⟨Z917,(R (R (R Z5328 u26 26) u86 86) u90 90),Z917,Z917⟩,⟨(R u54 Z1943 54),Z6346,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u127 Z2846 127),Z7144,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4788 u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1388,(R (R (R Z5535 u26 26) u90 90) u106 106),Z1388,Z1388⟩,⟨(R Z2210 u47 47),(R Z6782 u68 68),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3128 63),Z7422,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z4941 u76 76) u86 86),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R Z1628 u24 24),Z5724,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u48 Z2352 48),(R Z6904 u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3297 127),Z7736,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5078 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1832,(R Z5994 u68 68),Z1832,Z1832⟩,⟨Z2594,(R Z7033 u70 70),Z2594,Z2594⟩,Z3591⟩,⟨⟨Z1046,(R Z5353 u86 86),Z1046,Z1046⟩,⟨Z2016,Z6538,Z2016,Z2016⟩,⟨(R u49 Z2932 49),Z7182,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3994 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1150 u24 24),(R Z5389 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R Z6714 u68 68) u70 70),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R Z3013 u90 90),Z7237,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4820 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1471,(R (R (R Z5559 u26 26) u90 90) u106 106),Z1471,Z1471⟩,⟨(R u48 Z2249 48),(R Z6834 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3210,(R Z7585 u116 116),Z3210,Z3210⟩⟩,⟨⟨Z590,(R (R (R (R Z4972 u26 26) u76 76) u90 90) u106 106),Z590,Z590⟩,⟨Z1737,(R Z5768 u106 106),Z1737,Z1737⟩,⟨(R Z2398 u112 112),(R Z6935 u70 70),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3375,(R Z7809 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z761 15),Z5124,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1905,Z6138,Z1905,Z1905⟩,⟨(R u54 (R u49 Z2701 49) 54),Z7067,(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4553,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5431,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2134 u106 106),(R Z6735 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),(R Z7269 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u40 Z371 40),Z4867,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1504,(R (R Z5586 u26 26) u90 90),Z1504,Z1504⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6858 u68 68),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3248 127),Z7648,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5013 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1786,(R Z5801 u106 106),Z1786,Z1786⟩,⟨(R u49 Z2524 49),(R (R Z6979 u70 70) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5164,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1931,Z6242,Z1931,Z1931⟩,⟨(R u54 Z2774 54),Z7120,(R u54 Z2774 54),(R u54 Z2774 54)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4744 u76 76) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1282 u90 90),(R (R Z5512 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2151,(R Z6754 u68 68),Z2151,Z2151⟩,⟨Z3107,Z7338,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5650,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2330,(R Z6889 u70 70),Z2330,Z2330⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7691,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z704,(R (R Z5036 u76 76) u106 106),Z704,Z704⟩,⟨Z1818,(R Z5851 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2544 49),(R Z7008 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3524⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5332 u26 26) u86 86) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1972 u70 70) u104 104),Z6426,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2852 127),Z7159,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4792 u86 86) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1393,(R (R Z5540 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2217,(R (R Z6790 u68 68) u116 116),Z2217,Z2217⟩,⟨(R u127 Z3152 127),(R Z7431 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,(R (R (R Z4945 u76 76) u86 86) u106 106),Z512,Z512⟩,⟨(R u88 Z1643 88),Z5731,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2358,(R Z6908 u70 70),Z2358,Z2358⟩,⟨Z3318,Z7754,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),(R Z5082 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1836 40),(R (R Z6018 u68 68) u116 116),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2606 49),Z7040,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3614⟩,⟨⟨Z1069,(R Z5365 u86 86),Z1069,Z1069⟩,⟨(R Z2028 u104 104),Z6566,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2947 113),Z7190,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1075,(R Z5373 u86 86),Z1075,Z1075⟩,⟨(R u40 Z2036 40),Z6598,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u113 Z2958 113),Z7198,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4804,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1413,(R (R Z5546 u26 26) u90 90),Z1413,Z1413⟩,⟨Z2236,(R Z6817 u68 68),Z2236,Z2236⟩,⟨(R u127 Z3164 127),Z7447,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5751,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2363 48),(R (R Z6914 u70 70) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3324,(R Z7760 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5102 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6042 u70 70),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2635 113),Z7045,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4158,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1158 88),(R (R Z5397 u86 86) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2095,(R (R Z6720 u68 68) u70 70),Z2095,Z2095⟩,⟨Z3018,Z7244,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),Z4827,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1482,(R (R (R Z5567 u26 26) u90 90) u106 106),Z1482,Z1482⟩,⟨(R u48 Z2255 48),(R Z6840 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3222,(R Z7609 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1759 u106 106),Z5776,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6943 u70 70) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3417,Z7836,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z766 15),(R Z5141 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1917,Z6170,Z1917,Z1917⟩,⟨(R u49 Z2719 49),Z7081,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4619,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R u88 Z1228 88),Z5473,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2140,(R Z6740 u68 68),Z2140,Z2140⟩,⟨Z3071,Z7283,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),Z4873,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1515,Z5605,Z1515,Z1515⟩,⟨Z2300,(R (R Z6871 u68 68) u116 116),Z2300,Z2300⟩,⟨(R u127 Z3253 127),Z7662,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z686,(R Z5021 u76 76),Z686,Z686⟩,⟨Z1797,(R Z5820 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2529 113),(R (R Z6989 u70 70) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3488⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5184,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u54 (R u40 Z1936 40) 54),Z6290,(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨Z2806,Z7132,Z2806,Z2806⟩,Z3735⟩⟩,⟨⟨⟨Z159,(R (R Z4754 u26 26) u90 90),Z159,Z159⟩,⟨Z1341,(R (R (R Z5525 u26 26) u90 90) u106 106),Z1341,Z1341⟩,⟨Z2156,(R Z6760 u68 68),Z2156,Z2156⟩,⟨(R Z3118 u116 116),Z7356,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z472,(R (R Z4914 u76 76) u106 106),Z472,Z472⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5709,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2344,(R Z6895 u70 70),Z2344,Z2344⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7709 u116 116),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z716,(R Z5045 u76 76),Z716,Z716⟩,⟨(R u40 Z1824 40),(R Z5962 u68 68),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2549 49),(R Z7023 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3557⟩,⟨⟨Z969,(R (R (R Z5338 u26 26) u86 86) u90 90),Z969,Z969⟩,⟨Z1977,Z6458,Z1977,Z1977⟩,⟨(R u54 (R u40 Z2871 40) 54),Z7166,(R u54 (R u40 Z2871 40) 54),(R u54 (R u40 Z2871 40) 54)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u54 Z1085 54),(R Z5377 u86 86),(R u54 Z1085 54),(R u54 Z1085 54)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z6664 u116 116),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z2977,Z7226,Z2977,Z2977⟩⟩,⟨⟨Z261,(R (R Z4813 u26 26) u90 90),Z261,Z261⟩,⟨(R u84 Z1425 84),(R (R Z5551 u26 26) u90 90),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2241,(R Z6824 u68 68),Z2241,Z2241⟩,⟨(R u54 Z3182 54),(R Z7476 u116 116),(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4964 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5758,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2382,(R Z6921 u70 70),Z2382,Z2382⟩,⟨Z3351,(R Z7767 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5106 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1886,(R Z6065 u70 70),Z1886,Z1886⟩,⟨Z2664,(R Z7050 u116 116),Z2664,Z2664⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4282 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1165 88),(R (R Z5402 u86 86) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2108,(R (R Z6725 u68 68) u70 70),Z2108,Z2108⟩,⟨(R u63 Z3025 63),Z7252,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4851,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1495,(R (R Z5574 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u48 Z2259 48),(R (R Z6845 u68 68) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3228 u118 118),Z7633,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4988 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1763 u106 106),Z5791,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2509 49),(R Z6971 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3434,(R Z7843 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z787 79),(R Z5150 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1922,Z6197,Z1922,Z1922⟩,⟨(R u113 Z2744 113),Z7112,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4733 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,(R Z5488 u106 106),Z1254,Z1254⟩,⟨Z2144,(R (R Z6745 u68 68) u116 116),Z2144,Z2144⟩,⟨Z3087,Z7289,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z437 65),Z4877,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1530,Z5615,Z1530,Z1530⟩,⟨(R Z2316 u47 47),(R Z6877 u68 68),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3258 127),Z7677,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z691,(R Z5027 u76 76),Z691,Z691⟩,⟨Z1808,(R Z5838 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2536 113),(R Z6996 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3495⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5313 u26 26) u86 86) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u54 (R u40 Z1940 40) 54),Z6318,(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨(R u127 Z2837 127),Z7140,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3756⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4784 u86 86),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1370,(R (R Z5532 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2191,(R Z6768 u68 68),Z2191,Z2191⟩,⟨(R Z3122 u116 116),Z7387,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4920 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5718 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 Z2349 48),(R Z6900 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3292 127),Z7726,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z722 u70 70),(R (R (R Z5074 u26 26) u86 86) u90 90),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u40 Z1829 40),(R Z5978 u68 68),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2576 113),(R (R Z7028 u70 70) u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3582⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5349 u86 86),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u40 Z1983 40),(R Z6521 u116 116),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u49 Z2921 49),Z7177,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u54 Z1096 54),(R (R Z5383 u86 86) u106 106),(R u54 Z1096 54),(R u54 Z1096 54)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z6706 u116 116),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z2992,Z7232,Z2992,Z2992⟩⟩,⟨⟨Z271,(R (R Z4817 u26 26) u90 90),Z271,Z271⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5556 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2246,(R Z6829 u68 68),Z2246,Z2246⟩,⟨(R u54 Z3197 54),(R Z7487 u116 116),(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨Z580,(R (R (R Z4969 u26 26) u76 76) u90 90),Z580,Z580⟩,⟨Z1712,Z5763,Z1712,Z1712⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6929 u70 70) u116 116),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3359,(R Z7795 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5112 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1899,(R (R Z6092 u70 70) u116 116),Z1899,Z1899⟩,⟨(R Z2672 u20 20),Z7058,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4423,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,(R (R (R Z5424 u26 26) u90 90) u106 106),Z1181,Z1181⟩,⟨(R Z2130 u106 106),(R (R Z6730 u68 68) u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),Z7257,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z349,Z4860,Z349,Z349⟩,⟨Z1500,(R (R Z5580 u26 26) u90 90),Z1500,Z1500⟩,⟨Z2276,(R (R Z6853 u68 68) u116 116),Z2276,Z2276⟩,⟨(R u63 Z3237 63),Z7644,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5009 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1782,(R Z5797 u106 106),Z1782,Z1782⟩,⟨(R u49 Z2517 49),(R Z6976 u70 70),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5158 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u54 (R u40 Z1927 40) 54),(R Z6224 u116 116),(R u54 (R u40 Z1927 40) 54),(R u54 (R u40 Z1927 40) 54)⟩,⟨(R u54 Z2768 54),Z7117,(R u54 Z2768 54),(R u54 Z2768 54)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4740 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1274,(R Z5493 u106 106),Z1274,Z1274⟩,⟨Z2148,(R Z6751 u68 68),Z2148,Z2148⟩,⟨Z3096,Z7331,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z447 65),(R Z4884 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5629,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2326,(R Z6884 u70 70),Z2326,Z2326⟩,⟨(R u127 Z3263 127),Z7684,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z696,(R Z5033 u76 76),Z696,Z696⟩,⟨Z1814,(R Z5845 u106 106),Z1814,Z1814⟩,⟨Z2541,(R Z7001 u70 70),Z2541,Z2541⟩,Z3505⟩,⟨⟨Z934,(R (R (R Z5329 u26 26) u86 86) u90 90),Z934,Z934⟩,⟨(R u54 Z1944 54),Z6410,(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u127 Z2847 127),(R Z7149 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4789 u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1389,(R (R Z5536 u26 26) u90 90),Z1389,Z1389⟩,⟨(R Z2211 u47 47),(R Z6783 u68 68),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 Z3138 63),Z7423,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4942 u76 76) u86 86),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1629,(R Z5725 u106 106),Z1629,Z1629⟩,⟨Z2353,(R Z6905 u70 70),Z2353,Z2353⟩,⟨(R u127 Z3299 127),(R Z7738 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5079 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1833,(R Z5998 u68 68),Z1833,Z1833⟩,⟨(R u49 Z2595 49),(R (R Z7035 u70 70) u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3595⟩,⟨⟨Z1048,(R Z5354 u86 86),Z1048,Z1048⟩,⟨(R Z2024 u104 104),Z6546,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2940 113),Z7183,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4006,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1151 u24 24),(R (R Z5390 u86 86) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z2053 40),(R (R Z6715 u68 68) u70 70),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7239,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4821 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1478,(R (R Z5563 u26 26) u90 90),Z1478,Z1478⟩,⟨Z2251,(R Z6835 u68 68),Z2251,Z2251⟩,⟨Z3213,Z7592,Z3213,Z3213⟩⟩,⟨⟨Z618,(R (R (R Z4973 u26 26) u76 76) u90 90),Z618,Z618⟩,⟨Z1750,(R Z5769 u106 106),Z1750,Z1750⟩,⟨(R Z2399 u106 106),(R Z6936 u70 70),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3376,Z7811,Z3376,Z3376⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5125,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1906,Z6146,Z1906,Z1906⟩,⟨(R u54 (R u49 Z2705 49) 54),Z7070,(R u54 (R u49 Z2705 49) 54),(R u54 (R u49 Z2705 49) 54)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4561 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1216 88),Z5432,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2135,(R Z6736 u68 68),Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z7278,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z4868,(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z1508,Z5596,Z1508,Z1508⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6860 u68 68) u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3249 127),(R Z7649 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z669,(R (R Z5014 u76 76) u106 106),Z669,Z669⟩,⟨Z1787,Z5810,Z1787,Z1787⟩,⟨(R u113 Z2525 113),(R Z6981 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5165 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u54 Z1932 54),Z6246,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u54 Z2776 54),Z7123,(R u54 Z2776 54),(R u54 Z2776 54)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4745 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1283 u90 90),(R (R (R Z5514 u26 26) u90 90) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2152,(R Z6755 u68 68),Z2152,Z2152⟩,⟨Z3109,(R Z7340 u116 116),Z3109,Z3109⟩⟩,⟨⟨Z455,(R Z4908 u76 76),Z455,Z455⟩,⟨Z1553,Z5653,Z1553,Z1553⟩,⟨Z2338,(R Z6890 u70 70),Z2338,Z2338⟩,⟨(R u63 Z3268 63),Z7692,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z707,(R (R Z5039 u76 76) u106 106),Z707,Z707⟩,⟨(R u40 Z1819 40),Z5868,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2545 49),(R Z7011 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3528⟩,⟨⟨(R u84 Z948 84),(R (R (R (R Z5333 u26 26) u86 86) u90 90) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6438 u116 116),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨Z2855,(R Z7160 u116 116),Z2855,Z2855⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4794 u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1394,(R (R Z5541 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2223,(R Z6807 u68 68),Z2223,Z2223⟩,⟨(R u127 Z3153 127),Z7433,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4946 u76 76) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1645,(R Z5733 u106 106),Z1645,Z1645⟩,⟨(R u48 Z2359 48),(R Z6909 u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3319,Z7755,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z744 79),(R Z5083 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1837 40),(R (R Z6020 u68 68) u116 116),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2610 49),Z7041,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3615⟩,⟨⟨(R Z1070 u86 86),(R (R Z5366 u86 86) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2029,Z6570,Z2029,Z2029⟩,⟨(R u113 Z2952 113),Z7191,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1081,(R Z5374 u86 86),Z1081,Z1081⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z6618 u116 116),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2961,(R Z7199 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z238 65),Z4805,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5548 u26 26) u90 90),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2237,(R Z6818 u68 68),Z2237,Z2237⟩,⟨(R u127 Z3165 127),(R Z7450 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4953 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5753,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2364 48),(R Z6916 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3325,Z7762,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5103 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6050 u70 70),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2636 113),Z7047,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4258 u26 26) u86 86) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1159 88),(R (R Z5398 u86 86) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2104,(R (R Z6721 u68 68) u70 70),Z2104,Z2104⟩,⟨(R u63 Z3019 63),(R Z7245 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4836,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1490,(R (R (R Z5569 u26 26) u90 90) u106 106),Z1490,Z1490⟩,⟨Z2256,(R Z6842 u68 68),Z2256,Z2256⟩,⟨(R Z3224 u118 118),Z7611,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4981 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1760 u106 106),Z5777,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6945 u70 70),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3418,(R Z7837 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5145,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1918,Z6174,Z1918,Z1918⟩,⟨(R u113 Z2738 113),Z7107,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3670⟩⟩,⟨⟨⟨Z88,(R Z4621 u106 106),Z88,Z88⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5474 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2141,(R Z6742 u68 68),Z2141,Z2141⟩,⟨Z3073,(R Z7284 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z424 1),Z4874,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1516,Z5608,Z1516,Z1516⟩,⟨Z2301,(R Z6873 u68 68),Z2301,Z2301⟩,⟨(R u127 Z3254 127),Z7663,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z688,(R (R Z5022 u76 76) u106 106),Z688,Z688⟩,⟨Z1798,(R Z5821 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2530 113),(R Z6991 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3489⟩,⟨⟨(R (R Z886 u20 20) u26 26),Z5185,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u40 Z1937 40),Z6298,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 Z2815 63),Z7133,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3737⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4761 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1343,(R (R Z5529 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2157,(R (R Z6761 u68 68) u116 116),Z2157,Z2157⟩,⟨(R Z3119 u116 116),Z7357,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z474,(R Z4916 u76 76),Z474,Z474⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5714,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2345,(R Z6896 u70 70),Z2345,Z2345⟩,⟨(R u63 Z3273 63),(R Z7720 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z718 u70 70),(R Z5050 u76 76),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u40 Z1825 40),(R Z5964 u68 68),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2550 49),(R (R Z7024 u70 70) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3559⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z5339 u26 26) u86 86) u90 90),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u40 Z1978 40),(R Z6482 u116 116),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z7167 u116 116),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u54 Z1086 54),(R Z5379 u86 86),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u40 Z2042 40),Z6670,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2986,Z7227,Z2986,Z2986⟩⟩,⟨⟨Z267,(R (R Z4814 u26 26) u90 90),Z267,Z267⟩,⟨Z1427,(R (R (R Z5552 u26 26) u90 90) u106 106),Z1427,Z1427⟩,⟨Z2242,(R Z6825 u68 68),Z2242,Z2242⟩,⟨(R u54 Z3188 54),Z7479,(R u54 Z3188 54),(R u54 Z3188 54)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5759,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2383,(R Z6923 u70 70),Z2383,Z2383⟩,⟨Z3352,Z7775,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5107 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1892,(R Z6066 u70 70),Z1892,Z1892⟩,⟨(R Z2669 u20 20),Z7052,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4314 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,(R Z5406 u86 86),Z1167,Z1167⟩,⟨Z2109,(R (R Z6726 u68 68) u70 70),Z2109,Z2109⟩,⟨(R u63 Z3037 63),Z7253,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4856,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1496,(R (R Z5575 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u48 Z2260 48),(R Z6847 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3229 u118 118),Z7638,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5002 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,Z5793,Z1765,Z1765⟩,⟨(R u49 Z2510 49),(R Z6972 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3437,Z7845,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z792 79),Z5152,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1923,Z6198,Z1923,Z1923⟩,⟨(R u113 Z2745 113),Z7113,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4735 u76 76) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1259 u26 26),(R Z5489 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2145,(R Z6747 u68 68),Z2145,Z2145⟩,⟨Z3091,(R Z7291 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z440 65),Z4878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1536,Z5617,Z1536,Z1536⟩,⟨(R Z2317 u47 47),(R (R Z6878 u68 68) u116 116),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3259 127),Z7678,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z693,(R Z5028 u76 76),Z693,Z693⟩,⟨Z1809,(R Z5840 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2537 113),(R Z6997 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3496⟩,⟨⟨(R u84 Z906 84),(R Z5314 u86 86),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u54 Z1941 54),(R Z6338 u116 116),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u127 Z2840 127),Z7141,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3758⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R (R Z4785 u26 26) u86 86) u90 90),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1371,(R (R Z5533 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2193,(R (R Z6776 u68 68) u116 116),Z2193,Z2193⟩,⟨(R Z3123 u116 116),Z7391,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R (R Z4938 u26 26) u76 76) u86 86) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1606,Z5722,Z1606,Z1606⟩,⟨(R u48 Z2350 48),(R Z6901 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3294 127),(R Z7727 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z723 u70 70),(R Z5075 u86 86),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u40 Z1830 40),(R Z5982 u68 68),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2577 113),(R Z7030 u70 70),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3585⟩,⟨⟨Z1023,(R Z5350 u86 86),Z1023,Z1023⟩,⟨Z1993,(R Z6524 u116 116),Z1993,Z1993⟩,⟨(R u49 Z2929 49),Z7179,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1097 u24 24),(R Z5387 u86 86),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z6708 u116 116),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z3002,Z7233,Z3002,Z3002⟩⟩,⟨⟨Z272,(R (R Z4818 u26 26) u90 90),Z272,Z272⟩,⟨Z1447,(R (R Z5557 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u48 Z2247 48),(R Z6831 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3200,Z7573,Z3200,Z3200⟩⟩,⟨⟨Z585,(R (R (R Z4970 u26 26) u76 76) u90 90),Z585,Z585⟩,⟨Z1735,Z5765,Z1735,Z1735⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6931 u70 70),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3372,(R Z7805 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5113 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1900,Z6106,Z1900,Z1900⟩,⟨(R Z2673 u20 20),Z7062,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4482,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5428 u26 26) u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2131 u106 106),(R Z6731 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),(R Z7262 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z353,Z4862,Z353,Z353⟩,⟨Z1502,(R (R Z5584 u26 26) u90 90),Z1502,Z1502⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6855 u68 68),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3238 63),Z7646,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5011 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1783,(R Z5799 u106 106),Z1783,Z1783⟩,⟨(R u49 Z2518 49),(R Z6977 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5160,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1928 40),Z6230,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u54 Z2769 54),Z7118,(R u54 Z2769 54),(R u54 Z2769 54)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4741 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1277,(R (R Z5510 u26 26) u90 90),Z1277,Z1277⟩,⟨Z2149,(R Z6752 u68 68),Z2149,Z2149⟩,⟨Z3100,Z7332,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z449 65),(R Z4886 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1550 u86 86),Z5630,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2327,(R Z6885 u70 70),Z2327,Z2327⟩,⟨Z3264,(R Z7686 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z697,(R Z5034 u76 76),Z697,Z697⟩,⟨Z1815,(R Z5846 u106 106),Z1815,Z1815⟩,⟨(R u54 (R u49 Z2542 49) 54),(R Z7005 u70 70),(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,Z3517⟩,⟨⟨Z937,(R (R (R Z5330 u26 26) u86 86) u90 90),Z937,Z937⟩,⟨Z1955,Z6414,Z1955,Z1955⟩,⟨(R u127 Z2849 127),Z7151,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4790 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1390,(R (R Z5537 u26 26) u90 90),Z1390,Z1390⟩,⟨(R Z2212 u47 47),(R Z6788 u68 68),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3140 63),Z7424,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4943 u76 76) u86 86),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1630 u24 24),Z5729,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2355,(R Z6906 u70 70),Z2355,Z2355⟩,⟨(R Z3316 u112 112),Z7743,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5080 u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1834,(R Z6009 u68 68),Z1834,Z1834⟩,⟨(R u49 Z2597 49),Z7037,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3596⟩,⟨⟨Z1063,(R Z5363 u86 86),Z1063,Z1063⟩,⟨(R Z2025 u104 104),(R Z6558 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2943 113),(R Z7185 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4018,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1153 u24 24),(R Z5394 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,(R (R Z6716 u68 68) u70 70),Z2083,Z2083⟩,⟨(R (R Z3015 u90 90) u106 106),Z7240,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4823 u26 26) u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1479,(R (R Z5564 u26 26) u90 90),Z1479,Z1479⟩,⟨Z2252,(R (R Z6836 u68 68) u116 116),Z2252,Z2252⟩,⟨Z3215,(R Z7594 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1751,(R Z5771 u106 106),Z1751,Z1751⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6937 u70 70),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3378,(R Z7812 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z763 15),Z5128,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,(R Z6158 u116 116),Z1911,Z1911⟩,⟨(R u54 (R u49 Z2706 49) 54),Z7071,(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4590,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5443,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2137,(R Z6737 u68 68),Z2137,Z2137⟩,⟨(R u127 Z3062 127),Z7279,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,(R Z4869 u106 106),Z406,Z406⟩,⟨Z1509,Z5598,Z1509,Z1509⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6862 u68 68),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3250 127),Z7651,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z671,(R Z5015 u76 76),Z671,Z671⟩,⟨Z1788,Z5814,Z1788,Z1788⟩,⟨(R u113 Z2526 113),(R Z6982 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5172 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1933,Z6250,Z1933,Z1933⟩,⟨(R u54 Z2777 54),(R Z7125 u116 116),(R u54 Z2777 54),(R u54 Z2777 54)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4746 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1285 u90 90),(R (R Z5518 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2153,(R Z6756 u68 68),Z2153,Z2153⟩,⟨Z3110,Z7348,Z3110,Z3110⟩⟩,⟨⟨Z459,(R Z4910 u76 76),Z459,Z459⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5654,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2341,(R Z6891 u70 70),Z2341,Z2341⟩,⟨(R u63 Z3269 63),Z7693,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z709,(R (R Z5040 u76 76) u106 106),Z709,Z709⟩,⟨Z1820,(R Z5942 u116 116),Z1820,Z1820⟩,⟨(R u54 (R u49 Z2546 49) 54),(R Z7012 u70 70),(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,Z3536⟩,⟨⟨(R u84 Z950 84),(R (R (R Z5334 u26 26) u86 86) u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6440 u116 116),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z2859,Z7162,Z2859,Z2859⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4796 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1400,(R (R Z5542 u26 26) u90 90),Z1400,Z1400⟩,⟨Z2224,(R Z6808 u68 68),Z2224,Z2224⟩,⟨(R u127 Z3154 127),Z7439,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4949 u76 76) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u88 Z1646 88),(R Z5735 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u48 Z2360 48),(R Z6911 u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3320,(R Z7756 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),(R Z5085 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1838,(R Z6026 u68 68),Z1838,Z1838⟩,⟨(R u113 Z2632 113),Z7042,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3616⟩,⟨⟨(R Z1071 u86 86),(R Z5370 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6578,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u113 Z2953 113),Z7192,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3848⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26662 ok26662)
