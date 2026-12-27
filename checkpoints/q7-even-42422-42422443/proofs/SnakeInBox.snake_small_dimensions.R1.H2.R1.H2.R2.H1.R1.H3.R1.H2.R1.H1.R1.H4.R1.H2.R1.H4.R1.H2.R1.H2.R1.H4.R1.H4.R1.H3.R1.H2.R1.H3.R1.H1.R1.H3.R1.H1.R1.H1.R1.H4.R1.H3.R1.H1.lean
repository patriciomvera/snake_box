import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s24678 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195253) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 8855247889082935050268) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028745) (lf 860280996711710732) (lf 7047028745) (lf 7047028745)) (node (lf 62129722695761) (lf 765703201487142950) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1006739467) (lf 1080953531236483100) (lf 1006739467) (lf 1006739467)) (node (lf 63225878470707) (lf 102266661453876) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995624981) (lf 101161445752888) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315707) (lf 990893079265771576) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 819734300642705424) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 8043681241621995257920) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 6789068426640514777096) (lf 68725987057693) (lf 68725987057693)) (node (lf 17248952545) (lf 120953259130960) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127663781805736280084) (lf 1008905279020367896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 131955757547606) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676933) (lf 6789149493632830849036) (lf 15906676933) (lf 15906676933)) (lf 3195205))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 1333122668064718856) (lf 864776898415689756) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 981897982089117834) (lf 860280997248581652) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662547) (lf 882796790993616934) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944059559947) (lf 1080963977066709046) (lf 15944059559947) (lf 15944059559947)) (node (lf 3825639475) (lf 9298059832039456702516) (lf 3825639475) (lf 3825639475)) (node (lf 135804116164807) (lf 945863686705791044) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852565098911132447113276) (lf 909828286778523704) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 83417800140907063963435012) (lf 7379508356586416799760) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105565532897460) (lf 105561170018368) (lf 105565532897460) (lf 105565532897460)) (node (lf 778331) (lf 9002758780282980319240) (lf 778331) (lf 778331)) (lf 3375377)) (node (node (lf 778273) (lf 963875879145439256) (lf 778273) (lf 778273)) (node (lf 11953868501719538221060) (lf 8265123242996786741326) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7584161865) (lf 76972793921548) (lf 7584161865) (lf 7584161865)) (lf 3490127))) (node (node (node (lf 13221601413) (lf 1080953530431176720) (lf 13221601413) (lf 13221601413)) (node (lf 15906201741) (lf 927827290783072284) (lf 15906201741) (lf 15906201741)) (node (lf 53331750412361) (lf 882796792805621798) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664576181) (lf 1098969576328986662) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1140973575) (lf 981894680869027912) (lf 1140973575) (lf 1140973575)) (node (lf 134702591025331) (lf 864791192066850870) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120885273) (lf 111057654505546) (lf 8120885273) (lf 8120885273)) (node (lf 1056879) (lf 107759119401020) (lf 1056879) (lf 1056879))) (node (node (lf 14429642899) (lf 131951059927056) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 138551887888456) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 8117396129536604045320) (lf 942181) (lf 942181)) (lf 3195173)) (node (node (lf 1564823) (lf 16107044888) (lf 1564823) (lf 1564823)) (node (lf 118211393167559) (lf 131949449314388) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772246187) (lf 801722104512135188) (lf 15772246187) (lf 15772246187)) (lf 3293529))) (node (node (node (lf 1122313) (lf 119857706909720) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 6863008546213539004462) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 93465468461098) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 828760193340211250) (lf 16577650871) (lf 16577650871))) (node (node (lf 44531361882121) (lf 123156241842260) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107859607) (lf 12482936890) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 120953259155548) (lf 121510733439131) (lf 121510733439131)) (node (lf 1958111) (lf 107759119499332) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 85767544340504) (lf 10537361547) (lf 10537361547)) (node (lf 68723570810909) (lf 1080973869785677896) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925283) (lf 9002893888271801679880) (lf 1925283) (lf 1925283)) (lf 3424567)) (node (node (lf 15100813469) (lf 117655797940248) (lf 15100813469) (lf 15100813469)) (node (lf 40136939708425) (lf 630578720997998600) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211023) (lf 882786896194338836) (lf 7584211023) (lf 7584211023)) (lf 3228009)))) (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 1035923583015338118) (lf 7379535384781250838556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514207752328) (lf 882782499154460684) (lf 110514207752328) (lf 110514207752328)) (node (lf 13577380161132323242064) (lf 801732000116785190) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5033517067) (lf 95668451344430) (lf 5033517067) (lf 5033517067)) (node (lf 102816619602099) (lf 9297996781644673400884) (lf 102816619602099) (lf 102816619602099)) (node (lf 6241820741) (lf 1062950674377728056) (lf 6241820741) (lf 6241820741)) (node (lf 9298289549712696230074) (lf 7305793459875714990136) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161191059) (lf 1080943082922508304) (lf 14161191059) (lf 14161191059)) (node (lf 4362543157) (lf 113262583201856) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861148) (lf 7748299118475156291592) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3162371) (lf 9003002015344788996178) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230797) (lf 837769590141796376) (lf 121506572230797) (lf 121506572230797)) (node (lf 17248559289) (lf 131956025983066) (lf 17248559289) (lf 17248559289)) (node (lf 7047274567) (lf 747674510937079820) (lf 7047274567) (lf 7047274567)) (lf 3342661))) (node (node (node (lf 73733) (lf 3539327) (lf 73733) (lf 73733)) (node (lf 1342104577880973322) (lf 900805693018800156) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1695823) (lf 882786897200971796) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 1062940778772791334) (lf 16846315731) (lf 16846315731))) (node (node (lf 1206980094170578948) (lf 12483584058) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3557187605) (lf 131953475846196) (lf 3557187605) (lf 3557187605)) (node (lf 1108007568553951382) (lf 107759119622212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067180253) (lf 1098979471933440056) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 99516339626131) (lf 9297969740255699828752) (lf 99516339626131) (lf 99516339626131)) (node (lf 12886417588) (lf 8265123235300205346880) (lf 12886417588) (lf 12886417588)) (node (lf 1827035) (lf 765686708812726280) (lf 1827035) (lf 1827035)) (lf 3178773)) (node (node (lf 778263) (lf 13422362648) (lf 778263) (lf 778263)) (node (lf 125907571875973) (lf 9298167932724164952142) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449976939) (lf 747678906030800916) (lf 7449976939) (lf 7449976939)) (lf 3293521))) (node (node (node (lf 4764803079) (lf 95668450738200) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810471) (lf 927827293198991388) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750412305) (lf 1062940778773078054) (lf 53331750412305) (lf 53331750412305)) (node (lf 138554908754100) (lf 828755795293700138) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 5301985295) (lf 13825761358) (lf 5301985295) (lf 5301985295)) (node (lf 134152768102578) (lf 8855401025763917086774) (lf 134152768102578) (lf 134152768102578)) (node (lf 8120868937) (lf 115455096930384) (lf 8120868937) (lf 8120868937)) (node (lf 974943) (lf 111057654333500) (lf 974943) (lf 974943))) (node (node (lf 13745439023113) (lf 981863889644453904) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998078618) (lf 981894675970031688) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13060808272824844976194) (lf 882780298319200264) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3326245)) (node (node (lf 2214830105) (lf 981897974504865816) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 981902374564741206) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314408036) (lf 7231952420594004721684) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293533))) (node (node (node (lf 4899086345) (lf 10939727896) (lf 4899086345) (lf 4899086345)) (node (lf 1581231) (lf 837765196256067630) (lf 1581231) (lf 1581231)) (node (lf 120410953375891) (lf 860288695843356722) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121131065) (lf 97861904072754) (lf 8121131065) (lf 8121131065))) (node (node (lf 10035389081661512728584) (lf 1080981569252753494) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 135801968418983) (lf 927843785873408058) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 129749620686943) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067569) (lf 945863680867319876) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 819750793317302296) (lf 14698111123) (lf 14698111123)) (node (lf 11658900736126696718364) (lf 123159127523406) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1876069) (lf 990866690986868744) (lf 1876069) (lf 1876069)) (lf 3359035)) (node (node (lf 1008911880453062800) (lf 123153356161048) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7047028807) (lf 860288693024784392) (lf 7047028807) (lf 7047028807)) (node (lf 16175194347) (lf 9002893894868871446548) (lf 16175194347) (lf 16175194347)) (lf 3195245)))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (node (lf 319497) (lf 8855274910680699322396) (lf 319497) (lf 319497)) (node (lf 12175328519692063694914) (lf 945860934504169484) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 17248952557) (lf 7305739406784581795878) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624254603) (lf 963869287243235380) (lf 13624254603) (lf 13624254603)) (node (lf 133603213615283) (lf 8265006135112823734324) (lf 133603213615283) (lf 133603213615283)) (node (lf 5704818709) (lf 6375997500) (lf 5704818709) (lf 5704818709)) (node (lf 68727329366109) (lf 8117450199120411656248) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161240211) (lf 6862891436130552741904) (lf 14161240211) (lf 14161240211)) (node (lf 8120639541) (lf 131954281152576) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 6567788562548890320904) (lf 139103322218653) (lf 139103322218653)) (lf 3285391)) (node (node (lf 121506572181645) (lf 1080963973643681816) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 138553498501216) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 828739302619283468) (lf 16040911015) (lf 16040911015)) (lf 3260743))) (node (node (node (lf 4630618117) (lf 734172510832263184) (lf 4630618117) (lf 4630618117)) (node (lf 12550791339) (lf 113260167282716) (lf 12550791339) (lf 12550791339)) (node (lf 131405532717255) (lf 81370840555540) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867093) (lf 882796793409601574) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537246859) (lf 1080966176089964602) (lf 10537246859) (lf 10537246859)) (node (lf 3825639445) (lf 8265105214304626065460) (lf 3825639445) (lf 3825639445)) (node (lf 5839167561) (lf 1098986069003329604) (lf 5839167561) (lf 5839167561)) (node (lf 139104664527069) (lf 990893080071340088) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 98966516703378) (lf 9297996761853464100880) (lf 98966516703378) (lf 98966516703378)) (node (lf 33539064422427) (lf 9298239982621621616704) (lf 33539064422427) (lf 33539064422427)) (node (lf 106390194929471084095471648) (lf 801715507442368520) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3424537)) (node (node (lf 1319063) (lf 1008916274136809496) (lf 1319063) (lf 1319063)) (node (lf 1026930679425286276) (lf 981902372551442516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7181262891) (lf 9002758786880050085908) (lf 7181262891) (lf 7181262891)) (lf 3227987))) (node (node (node (lf 11208302727) (lf 105564055535640) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 8265123215508996046876) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843385361) (lf 882810541734133802) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023543) (lf 93465468174378) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 14631067738) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 7379562422871689527354) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510157849) (lf 129749620613200) (lf 6510157849) (lf 6510157849)) (node (lf 2105591) (lf 120953259130940) (lf 2105591) (lf 2105591))) (node (node (lf 1677893641) (lf 9298140877041540218896) (lf 1677893641) (lf 1677893641)) (node (lf 35738222026781) (lf 8265105225299742343240) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 990866690986704904) (lf 1876163) (lf 1876163)) (lf 3309867)) (node (node (lf 2214797329) (lf 117653516222488) (lf 2214797329) (lf 2214797329)) (node (lf 7896134315035445444742) (lf 1135024762164019286) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1639378441600868452) (lf 828743702276407316) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3408225))) (node (node (node (lf 110510650499205) (lf 819744752848519196) (lf 110510650499205) (lf 110510650499205)) (node (lf 1974465) (lf 11677630510) (lf 1974465) (lf 1974465)) (node (lf 1089990970752647314) (lf 97862910869554) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615707) (lf 882803390479368242) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731940489) (lf 1080983768276009050) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 981886981401952314) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 5460866824533992112136) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034785) (lf 1062957271447568452) (lf 8658034785) (lf 8658034785))) (node (node (lf 8043618171440365453450) (lf 1008901980485435416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 14362001492) (lf 516143) (lf 516143)) (node (lf 860261) (lf 9002956938666584981512) (lf 860261) (lf 860261)) (lf 3375425)) (node (node (lf 434181) (lf 7084333436405832597532) (lf 434181) (lf 434181)) (node (lf 57729796874309) (lf 945860934235734024) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943823) (lf 8117513229723985657876) (lf 16040943823) (lf 16040943823)) (lf 3342701)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 466953) (lf 105563585773596) (lf 466953) (lf 466953)) (node (lf 99740291233317385788735498) (lf 1062954524816015372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679219) (lf 8117396146029278461990) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 864791194952532022) (lf 13624369291) (lf 13624369291)) (node (lf 8929043885775664726162) (lf 109963242962996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045589) (lf 129749620613180) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672658419804) (lf 7453376419664914595896) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 29139004497941) (lf 8855139796094808195088) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023577) (lf 8855365002464456196160) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553297944732) (lf 747672310303211528) (lf 138553297944732) (lf 138553297944732)) (lf 3178765)) (node (node (lf 990879889489084556) (lf 1135009369000722456) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663171) (lf 981897974504915022) (lf 1663171) (lf 1663171)) (node (lf 1108016365720617126) (lf 76972793757708) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3244363))) (node (node (node (lf 9463472261) (lf 10939924496) (lf 9463472261) (lf 9463472261)) (node (lf 15772115115) (lf 123155772080156) (lf 15772115115) (lf 15772115115)) (node (lf 999912930287337614) (lf 1098959680724262932) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434676557187077582258228) (lf 1062940778772955174) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10537246853) (lf 1008911880586788928) (lf 10537246853) (lf 10537246853)) (node (lf 7852236853) (lf 9298239976024551850036) (lf 7852236853) (lf 7852236853)) (node (lf 8120967255) (lf 1062958370959122502) (lf 8120967255) (lf 8120967255)) (node (lf 1153060609606910172) (lf 891820483057057852) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1237015) (lf 113259361976336) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 119860189937736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564941984) (lf 7305739390291907379208) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3440927)) (node (node (lf 1269903) (lf 688152) (lf 1269903) (lf 1269903)) (node (lf 98530627489893313900199942) (lf 1008926169741606996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726059) (lf 9002776801278559600660) (lf 15906726059) (lf 15906726059)) (lf 3178841))) (node (node (node (lf 11208417415) (lf 1597464) (lf 11208417415) (lf 11208417415)) (node (lf 16040452267) (lf 9298239962830412316700) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540187664) (lf 93464864358442) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577880279) (lf 990885382684540970) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 16912769148) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 864793391090106426) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691792315561036808216) (lf 1062964973599031378) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 2056431) (lf 891820483728162884) (lf 2056431) (lf 2056431))) (node (node (lf 3959660571) (lf 864776894657298456) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 981894677983346760) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 7305793433487435923464) (lf 1892547) (lf 1892547)) (lf 3522863)) (node (node (lf 6509830161) (lf 138546787287064) (lf 6509830161) (lf 6509830161)) (node (lf 1646665) (lf 1080983765390327898) (lf 1646665) (lf 1646665)) (node (lf 16980517101) (lf 81369229656084) (lf 16980517101) (lf 16980517101)) (lf 3162467))) (node (node (node (lf 109960357789828) (lf 89620667334684) (lf 109960357789828) (lf 109960357789828)) (node (lf 32439284441139) (lf 7084369478396991160372) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852433491) (lf 105015708975160) (lf 7852433491) (lf 7852433491)) (node (lf 16980599019) (lf 1098976173398753330) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 131952335061104) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 1135009369001230394) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398294557) (lf 7231754255613330292744) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657838145) (lf 990902974870585418) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129237020685) (lf 900818886352863256) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 983124) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 6567707499954620760076) (lf 7852564549) (lf 7852564549)) (lf 3506497)) (node (node (lf 3691372583) (lf 7084360458003596869660) (lf 3691372583) (lf 3691372583)) (node (lf 57729259970569) (lf 1062924286098661384) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040714415) (lf 1098959680724336660) (lf 16040714415) (lf 16040714415)) (lf 3482023))))) (node (node (node (node (node (lf 90117) (lf 3277173) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 9297969746852769595420) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 860285394758287372) (lf 110514274869385) (lf 110514274869385)) (node (lf 70926084186193) (lf 765703203097755686) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1812045835) (lf 89620667629596) (lf 1812045835) (lf 1812045835)) (node (lf 11289668611578937106450) (lf 837768492375031860) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 64327135158341) (lf 945860937456959544) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250203) (lf 101162049568824) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659219) (lf 9663873040) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 8265042170506912530496) (lf 3825655833) (lf 3825655833)) (node (lf 68725718556701) (lf 666607515668217864) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248952513) (lf 1098999263142838352) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736280076) (lf 1080962874132037656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601568) (lf 14362280022) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443547845) (lf 747674507984289804) (lf 16443547845) (lf 16443547845)) (lf 3227973))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 9298023790048298139676) (lf 1400875) (lf 1400875)) (node (lf 1053955576127045770) (lf 860285395295158292) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662515) (lf 945847186716327974) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887580933094851559428) (lf 100066497855542) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339638579221) (lf 113261777895476) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 945863680263340100) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792886373586534460) (lf 8707773031077955321912) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 83418980732527781374738436) (lf 98965710602256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105565532897460) (lf 1135012667535818816) (lf 105565532897460) (lf 105565532897460)) (node (lf 778327) (lf 6789167505832317108232) (lf 778327) (lf 778327)) (lf 3457297)) (node (node (lf 221199) (lf 1008911876090232856) (lf 221199) (lf 221199)) (node (lf 11953940559313576148996) (lf 981897976518230094) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121032777) (lf 1098955282677825548) (lf 8121032777) (lf 8121032777)) (lf 3178833))) (node (node (node (lf 13221666949) (lf 89619862323216) (lf 13221666949) (lf 13221666949)) (node (lf 1941645) (lf 8043708243428550230044) (lf 1941645) (lf 1941645)) (node (lf 62127843434569) (lf 91265841102886) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104664461493) (lf 828755793951522858) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3154255887) (lf 1008916278633300040) (lf 3154255887) (lf 3154255887)) (node (lf 134702322573461) (lf 9298023804341949300790) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510256201) (lf 1062960569982378058) (lf 6510256201) (lf 6510256201)) (node (lf 1056863) (lf 1098986069003108412) (lf 1056863) (lf 1056863))) (node (node (lf 12282159239) (lf 9664659472) (lf 12282159239) (lf 12282159239)) (node (lf 138001260044443) (lf 927851480038883400) (lf 138001260044443) (lf 138001260044443)) (node (lf 876647) (lf 828737105206640648) (lf 876647) (lf 876647)) (lf 3227941)) (node (node (lf 1564815) (lf 983064) (lf 1564815) (lf 1564815)) (node (lf 113812943986823) (lf 138546787582036) (lf 113812943986823) (lf 113812943986823)) (node (lf 9224444023324234301610) (lf 8707664924895688933396) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490139))) (node (node (node (lf 1140924423) (lf 123156241842200) (lf 1140924423) (lf 1140924423)) (node (lf 131403384971431) (lf 7084387489496965791790) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 1062954526829281322) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1112522164304265398) (lf 828760194950823986) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10035172900632860393480) (lf 10939727956) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669479) (lf 131953878499386) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 1062970465587028060) (lf 138003542139083) (lf 138003542139083)) (node (lf 1958079) (lf 1062957271447371844) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 1008892084880637976) (lf 12550643867) (lf 12550643867)) (node (lf 11658630518499585720348) (lf 9298239987019668127816) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1990851) (lf 891787498379329544) (lf 1990851) (lf 1990851)) (lf 3473719)) (node (node (lf 12953329809) (lf 1135024762163740696) (lf 12953329809) (lf 12953329809)) (node (lf 5436416071) (lf 860268901815189512) (lf 5436416071) (lf 5436416071)) (node (lf 7584210991) (lf 7748515297854340235284) (lf 7584210991) (lf 7584210991)) (lf 3309929)))) (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 102265050841116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514207752328) (lf 891789698409218060) (lf 110514207752328) (lf 110514207752328)) (node (lf 13577380161132323209296) (lf 9002812839971183280166) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9597722763) (lf 837768497676632116) (lf 9597722763) (lf 9597722763)) (node (lf 100617462112403) (lf 7379562419573154644020) (lf 100617462112403) (lf 100617462112403)) (node (lf 7852499029) (lf 1098983324787834936) (lf 7852499029) (lf 7852499029)) (node (lf 2072701) (lf 7453367412465659838520) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 79172890460176) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 12885590080) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103322218715) (lf 666607518621007880) (lf 139103322218715) (lf 139103322218715)) (node (lf 3187075) (lf 1098993765584797778) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 864791188308672536) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231119008) (lf 138553095848026) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274535) (lf 828739301277106188) (lf 7047274535) (lf 7047274535)) (lf 3162439))) (node (node (node (lf 4630585349) (lf 105564055560256) (lf 4630585349) (lf 4630585349)) (node (lf 1342130966965370923) (lf 8265042150715703230492) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 44535523139655) (lf 81370236452884) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315699) (lf 1098969576328626214) (lf 16846315699) (lf 16846315699))) (node (node (lf 1206980094371930116) (lf 102265520816186) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7852171315) (lf 12080578612) (lf 7852171315) (lf 7852171315)) (node (lf 1108007568553853078) (lf 1062957277017636932) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224719085) (lf 8117513249515194957880) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99516339626117) (lf 819734305072136208) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 8855446067257749012544) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 765686710423339016) (lf 1827031) (lf 1827031)) (lf 3277077)) (node (node (lf 778255) (lf 109956800512024) (lf 778255) (lf 778255)) (node (lf 125357748953282) (lf 1080977168320561230) (lf 125357748953282) (lf 125357748953282)) (node (lf 8255283307) (lf 7231871355800711905300) (lf 8255283307) (lf 8255283307)) (lf 3342673))) (node (node (node (lf 4765048839) (lf 98966985670680) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810447) (lf 963856087936303132) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843434513) (lf 1098969576328912934) (lf 62127843434513) (lf 62127843434513)) (node (lf 134706416615604) (lf 828755796904312874) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731956875) (lf 1335380) (lf 9731956875) (lf 9731956875)) (node (lf 134152566751380) (lf 8265123229802647207990) (lf 134152566751380) (lf 134152566751380)) (node (lf 5704851481) (lf 120952655151184) (lf 5704851481) (lf 5704851481)) (node (lf 909407) (lf 6979977276) (lf 909407) (lf 909407))) (node (node (lf 1677910037) (lf 1008885487811330064) (lf 1677910037) (lf 1677910037)) (node (lf 1126004372998013082) (lf 1008916274136907848) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892581) (lf 891787497708158984) (lf 1892581) (lf 1892581)) (lf 3424553)) (node (node (lf 2214830097) (lf 1008919572671741976) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 8855446079352376918102) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639371844329750628) (lf 7453313349478921994260) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342685))) (node (node (node (lf 4899151881) (lf 13087211544) (lf 4899151881) (lf 4899151881)) (node (lf 1433745) (lf 864786791604420654) (lf 1433745) (lf 1433745)) (node (lf 1089990970954113218) (lf 882810542271004722) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121032761) (lf 97863514685490) (lf 8121032761) (lf 8121032761))) (node (node (lf 10035389081661512712200) (lf 117660831383638) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 7010591510958326464662) (lf 102262635135034) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 134148204068959) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067553) (lf 9002956971651933814852) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627467) (lf 837765192095219736) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 131955220676686) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 74773770665992) (lf 7315726437) (lf 7315726437)) (lf 3244349)) (node (node (lf 1368227) (lf 131949449314328) (lf 1368227) (lf 1368227)) (node (lf 4899528713) (lf 882810539452432392) (lf 4899528713) (lf 4899528713)) (node (lf 16175194343) (lf 990873288056635412) (lf 16175194343) (lf 16175194343)) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 860199) (lf 837755300651417628) (lf 860199) (lf 860199)) (node (lf 12175256455500754599946) (lf 990896930777956364) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140753663541484) (lf 7453313359374526644262) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476787339) (lf 1008905283517022260) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 8855301945472603127860) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852433429) (lf 6979838012) (lf 7852433429) (lf 7852433429)) (node (lf 68727329366077) (lf 882806689014251576) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161436819) (lf 7084252365015470014480) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119897) (lf 12885884992) (lf 66524279119897) (lf 66524279119897)) (node (lf 138553499295962) (lf 6789149491433807593480) (lf 138553499295962) (lf 138553499295962)) (lf 3293443)) (node (node (lf 720662262378037388) (lf 100063611633688) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 680003) (lf 16107110512) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 7748461250260765179916) (lf 16577781959) (lf 16577781959)) (lf 3342663))) (node (node (node (lf 172037) (lf 810737552788455440) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 10469670940) (lf 11745452171) (lf 11745452171)) (node (lf 113813078204559) (lf 1062954525352886292) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867061) (lf 8707745999584586399782) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86321394720901) (lf 102265521111098) (lf 86321394720901) (lf 86321394720901)) (node (lf 7852204085) (lf 9298122882434240004148) (lf 7852204085) (lf 7852204085)) (node (lf 8120885333) (lf 108858027147334) (lf 8120885333) (lf 8120885333)) (node (lf 9445872513900345131228) (lf 9003002001051137835064) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 98966046916740) (lf 105562780467216) (lf 98966046916740) (lf 98966046916740)) (node (lf 67624059232299) (lf 1135012667536113728) (lf 67624059232299) (lf 67624059232299)) (node (lf 141302345474209) (lf 9002812823478508863496) (lf 141302345474209) (lf 141302345474209)) (lf 3490077)) (node (node (lf 1319055) (lf 1080973869248479256) (lf 1319055) (lf 1319055)) (node (lf 125357547602052) (lf 1008923970718318676) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040960235) (lf 6567806583544469602324) (lf 16040960235) (lf 16040960235)) (lf 3277139))) (node (node (node (lf 13355786375) (lf 109964249595928) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 8855446047466539712540) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192721) (lf 882798991828877354) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147479) (lf 882798990822244394) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 15033720928) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258007) (lf 864793388674187322) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120967193) (lf 134148203995216) (lf 8120967193) (lf 8120967193)) (node (lf 2105583) (lf 1098999263142838332) (lf 2105583) (lf 2105583))) (node (node (lf 3825410069) (lf 1008885489422041104) (lf 3825410069) (lf 3825410069)) (node (lf 68723839311931) (lf 963880279473832008) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 74773770502152) (lf 1876131) (lf 1876131)) (lf 3359023)) (node (node (lf 4362346521) (lf 123151745450008) (lf 4362346521) (lf 4362346521)) (node (lf 8486430125394151096454) (lf 8855446081551400173658) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177963) (lf 8707691946493453205524) (lf 16175177963) (lf 16175177963)) (lf 3473761))) (node (node (node (lf 79174032212100) (lf 837759151358033948) (lf 79174032212100) (lf 79174032212100)) (node (lf 1974417) (lf 95665565368366) (lf 1974417) (lf 1974417)) (node (lf 8929206034056095482002) (lf 105015306682418) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 9002893911361545863218) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805715085) (lf 1080987066810892384) (lf 10805715085) (lf 10805715085)) (node (lf 9076653868811560468630) (lf 9298167921729048674362) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 6124949611188743929864) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034753) (lf 1098986069003403332) (lf 8658034753) (lf 8658034753))) (node (node (lf 1286173) (lf 95665565057048) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 14630469716) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 990866691792273416) (lf 7852630117) (lf 7852630117)) (lf 3408193)) (node (node (lf 827445) (lf 783712102706954268) (lf 827445) (lf 827445)) (node (lf 44535120437257) (lf 945830694914506760) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943791) (lf 945837292588253204) (lf 16040943791) (lf 16040943791)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 860217) (lf 864776895999770652) (lf 860217) (lf 860217)) (node (lf 129207314800843) (lf 1062926485121916940) (lf 129207314800843) (lf 129207314800843)) (node (lf 7718199347) (lf 828753597881057318) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624500363) (lf 12215148598) (lf 13624500363) (lf 13624500363)) (node (lf 8929061900174174208146) (lf 900818887158333492) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327135043605) (lf 891820484734795844) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672658419772) (lf 891813886658396216) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 46731190542357) (lf 702640714760290320) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 927847084408291392) (lf 8120639513) (lf 8120639513)) (node (lf 138553499295900) (lf 8117315064743311228936) (lf 138553499295900) (lf 138553499295900)) (lf 3244301)) (node (node (lf 990878240020267148) (lf 900825483422728216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1728707) (lf 1008919572671791182) (lf 1728707) (lf 1728707)) (node (lf 8121032807) (lf 882782498147827724) (lf 8121032807) (lf 8121032807)) (lf 3293515))) (node (node (node (lf 10000343173) (lf 963859940119330832) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 131951865233436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998050958) (lf 801731999512805414) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434528969722038816768052) (lf 1098969576328790054) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 702640716170477700) (lf 1080969474624847936) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325524299797) (lf 7084387493895012302902) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510272537) (lf 1098987168514957382) (lf 6510272537) (lf 6510272537)) (node (lf 1139548161054703836) (lf 909834881834975292) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3691192343) (lf 9664364560) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 123158724870216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140752589668512) (lf 7453313342881852227592) (lf 140752589668512) (lf 140752589668512)) (lf 3473695)) (node (node (lf 1564827) (lf 14362001432) (lf 1564827) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 1080983764853276756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 801722101559345172) (lf 16040943819) (lf 16040943819)) (lf 3211609))) (node (node (node (lf 13355901063) (lf 13086916632) (lf 13355901063) (lf 13355901063)) (node (lf 11745419407) (lf 1134992876326813724) (lf 11745419407) (lf 11745419407)) (node (lf 12396716473473078722576) (lf 945860936517435434) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16577880247) (lf 93465468338218) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 117658683621460) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957927) (lf 9298023806540972556346) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 1062964968028889170) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056383) (lf 891820485338775620) (lf 2056383) (lf 2056383))) (node (node (lf 6107144219) (lf 900805692213133336) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977629) (lf 9298140907827865796680) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892515) (lf 882780299124572168) (lf 1892515) (lf 1892515)) (lf 3162419)) (node (node (lf 6510092321) (lf 981902372551442456) (lf 6510092321) (lf 6510092321)) (node (lf 44535120453701) (lf 9298239996915272777818) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980484325) (lf 81370840268820) (lf 16980484325) (lf 16980484325)) (lf 3342691))) (node (node (node (lf 109960827576454) (lf 963859940924637212) (lf 109960827576454) (lf 109960827576454)) (node (lf 32439150206995) (lf 819754096281436212) (lf 32439150206995) (lf 32439150206995)) (node (lf 5704933397) (lf 882810542673657912) (lf 5704933397) (lf 5704933397)) (node (lf 16980599003) (lf 882806686598266936) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422724115) (lf 1135039058432458864) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 109964048269376) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 630578719991365640) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050865) (lf 111057654382666) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569877) (lf 12080021528) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581121) (lf 16912449620) (lf 1581121) (lf 1581121)) (node (lf 958565) (lf 6789068428839538032652) (lf 958565) (lf 958565)) (lf 3522881)) (node (node (lf 3154436103) (lf 7379508363183486566428) (lf 3154436103) (lf 3154436103)) (node (lf 7047094345) (lf 1098983321566609416) (lf 7047094345) (lf 7047094345)) (node (lf 8855513644349823500462) (lf 9003074038853966594068) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506545))))) (node (node (node (node (node (lf 155653) (lf 3309941) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 7084369465202851627036) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490503876) (lf 860288693293219852) (lf 13490503876) (lf 13490503876)) (node (lf 13577380161132323242088) (lf 6789203551122010554406) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885787659) (lf 1134996726765027356) (lf 2885787659) (lf 2885787659)) (node (lf 11289920813158069854226) (lf 8264979113515059462196) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 46734814781461) (lf 105015709335608) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250171) (lf 1062950674377441336) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403094675) (lf 927820693310210064) (lf 10403094675) (lf 10403094675)) (node (lf 8120639543) (lf 8855337980866691924032) (lf 8120639543) (lf 8120639543)) (node (lf 12839492374438441861204) (lf 7231790284410349322248) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17248821441) (lf 129749620686928) (lf 17248821441) (lf 17248821441))) (node (node (lf 86322065875085) (lf 98964099989528) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705568800) (lf 138552827412566) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 134156258156740) (lf 7231871351402665394188) (lf 134156258156740) (lf 134156258156740)) (lf 3260741))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747488267) (lf 109961632350236) (lf 32438747488267) (lf 32438747488267)) (node (lf 1053962173196812426) (lf 860288693830090772) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880275) (lf 990883183661121574) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206973497100812292) (lf 1135007172595253302) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 64325255864371) (lf 12080283700) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553951430) (lf 990899676537126980) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067245805) (lf 9002920936257845018680) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 83418980840614172431630340) (lf 810727103401459728) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416630964) (lf 8043744292016778559552) (lf 12416630964) (lf 12416630964)) (node (lf 778319) (lf 765686707470549000) (lf 778319) (lf 778319)) (lf 3490065)) (node (node (lf 778267) (lf 105561169854488) (lf 778267) (lf 778267)) (node (lf 97926681115941660810297348) (lf 9298140911126400680014) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205487820872) (lf 6567788569145960087572) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211601))) (node (node (node (lf 882786900221427845) (lf 1134996725959720976) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15839084684) (lf 8265069172313467502620) (lf 15839084684) (lf 15839084684)) (node (lf 44535523123217) (lf 105014501376038) (lf 44535523123217) (lf 44535523123217)) (node (lf 138554908754148) (lf 7231952432688632627242) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301739535) (lf 1008916280780783688) (lf 5301739535) (lf 5301739535)) (node (lf 134702591025301) (lf 12214501430) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120967253) (lf 1098989372571549770) (lf 8120967253) (lf 8120967253)) (node (lf 1007711) (lf 108857020432444) (lf 1007711) (lf 1007711))) (node (node (lf 14429642887) (lf 138548129792016) (lf 14429642887) (lf 14429642887)) (node (lf 855786745484361882) (lf 9298086864632337252424) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942183) (lf 8707691939896383438856) (lf 942183) (lf 942183)) (lf 3260709)) (node (node (lf 8191210140627507527822) (lf 16912449560) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023060679) (lf 8265123247394833252438) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 9002812830075578630164) (lf 1941613) (lf 1941613)) (lf 3244381))) (node (node (node (lf 1140924421) (lf 123158389325848) (lf 1140924421) (lf 1140924421)) (node (lf 131403384938639) (lf 837765193840148526) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438020456222074355730) (lf 1098983323848310826) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121131113) (lf 9002839868166017318962) (lf 8121131113) (lf 8121131113))) (node (node (lf 10035389073414974177288) (lf 13087211604) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802102669463) (lf 12483231802) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733373595) (lf 1098999268176199772) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445859000902036996286) (lf 1098986069003206724) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698127515) (lf 1080949679992307736) (lf 14698127515) (lf 14698127515)) (node (lf 11658900736126696767540) (lf 13825114190) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1990819) (lf 891787499989942280) (lf 1990819) (lf 1990819)) (lf 3506487)) (node (node (lf 15100813457) (lf 1008926169741606936) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874311) (lf 747672311309844488) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927727) (lf 8117450179329202356244) (lf 7449927727) (lf 7449927727)) (lf 3342697)))) (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 837755298235498524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490503816) (lf 909832137485139980) (lf 13490503816) (lf 13490503816)) (node (lf 13577380161132188991568) (lf 828753594928267302) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10403029131) (lf 864790095440904244) (lf 10403029131) (lf 10403029131)) (node (lf 133602945179827) (lf 105565196386356) (lf 133602945179827) (lf 133602945179827)) (node (lf 6241820693) (lf 107764957872188) (lf 6241820693) (lf 6241820693)) (node (lf 68727732084797) (lf 882806687403638840) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14161207443) (lf 1134986279256260624) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023605) (lf 117660629778496) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709890977949) (lf 9002677715489687502856) (lf 123709890977949) (lf 123709890977949)) (node (lf 3219847) (lf 1098999263142936668) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682645) (lf 12214255640) (lf 121506840682645) (lf 121506840682645)) (node (lf 565315) (lf 131956428636256) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 7231952416195958210572) (lf 6912794663) (lf 6912794663)) (lf 3211591))) (node (node (node (lf 1409392645) (lf 1335363) (lf 1409392645) (lf 1409392645)) (node (lf 1342130966160039946) (lf 8855337961075482624028) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 100949364644900102929465358) (lf 945837291984273428) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 882796791798988838) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720907) (lf 963872585778118714) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987412501) (lf 138550545711156) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 1062957271447494724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719069) (lf 945857083797553208) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 810733704834072708) (lf 7084387473004291375120) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064487979) (lf 1008911877701107776) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 801715504489578504) (lf 1827023) (lf 1827023)) (lf 3293461)) (node (node (lf 86441664369572614215221262) (lf 963880277192015896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 109964384813188) (lf 9298239990318203011150) (lf 109964384813188) (lf 109964384813188)) (node (lf 7315742795) (lf 747678907372978196) (lf 7315742795) (lf 7315742795)) (lf 3162451))) (node (node (node (lf 9597689991) (lf 100066497314840) (lf 9597689991) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 85769960718364) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62128917192777) (lf 828755794152849450) (lf 62128917192777) (lf 62128917192777)) (node (lf 1135041812513980596) (lf 8707691958588081111082) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731956871) (lf 1597524) (lf 9731956871) (lf 9731956871)) (node (lf 134152768102548) (lf 1008906380142968886) (lf 134152768102548) (lf 134152768102548)) (node (lf 8120868889) (lf 6979977279) (lf 8120868889) (lf 8120868889)) (node (lf 115457138689183988937637950) (lf 134148203872316) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 18143619751945) (lf 8265123208911926280208) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227823600260169882) (lf 1080973869248577608) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 909801896486076424) (lf 1925349) (lf 1925349)) (lf 3162411)) (node (node (lf 4362346525) (lf 1080977167783411736) (lf 4362346525) (lf 4362346525)) (node (lf 127008023044231) (lf 1008923972329013334) (lf 127008023044231) (lf 127008023044231)) (node (lf 1639378441600868458) (lf 828743700665794580) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 138549404860440) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1974447) (lf 9298023799943902789678) (lf 1974447) (lf 1974447)) (node (lf 981902380672499858) (lf 882803389875388466) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445950943288) (lf 1098976173398392882) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731956877) (lf 1135024764781297750) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925158) (lf 1135009369000935482) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 1099008064269221996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067521) (lf 990899677141106756) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111115) (lf 11677319192) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 13825409102) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 1062924286098538504) (lf 7852597349) (lf 7852597349)) (lf 3277117)) (node (node (lf 1400995) (lf 1135039055815114776) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 882780300131205128) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194319) (lf 81370840432660) (lf 16175194319) (lf 16175194319)) (lf 3260781)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 7046897703) (lf 9297996768450533867548) (lf 7046897703) (lf 7046897703)) (node (lf 12175328513094792527882) (lf 105012756545548) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1990771) (lf 828753596270444582) (lf 1990771) (lf 1990771))) (node (node (lf 13624270987) (lf 1080962877555081268) (lf 13624270987) (lf 13624270987)) (node (lf 6863008549520194945170) (lf 864790092555223092) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327672045637) (lf 12818645052) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329235005) (lf 8707746009480191049784) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7748434236364146507923) (lf 7600761199080276983824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543129) (lf 138551351017536) (lf 4362543129) (lf 4362543129)) (node (lf 123160135155868) (lf 747672308961034248) (lf 123160135155868) (lf 123160135155868)) (lf 3318163)) (node (node (lf 8117288054694580748428) (lf 864793387331960856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 138554572243056) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 828739304229896204) (lf 16577781927) (lf 16577781927)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 819744752043212816) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 117658213859356) (lf 15772016811) (lf 15772016811)) (node (lf 131405532684431) (lf 1062930883168428052) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528305913909) (lf 9002893904764476096550) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731940485) (lf 1135009371618508858) (lf 9731940485) (lf 9731940485)) (node (lf 64325255864341) (lf 8265123228703135580212) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167513) (lf 108864469794886) (lf 5839167513) (lf 5839167513)) (node (lf 1153060609606975724) (lf 1062950674377801784) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 810733704834072708) (lf 9298023783451228373008) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 32439015923739) (lf 113263120072776) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752589668572) (lf 828737102253850632) (lf 140752589668572) (lf 140752589668572)) (lf 3522845)) (node (node (lf 1564833) (lf 109959216431128) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 117655797940308) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 6789167512429386874900) (lf 16846266603) (lf 16846266603)) (lf 3293523))) (node (node (node (lf 11208351879) (lf 1335320) (lf 11208351879) (lf 11208351879)) (node (lf 11745452199) (lf 9298167905236374257692) (lf 11745452199) (lf 11745452199)) (node (lf 12396716473473078771784) (lf 909832139498405930) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8121147447) (lf 882798992432857130) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 16107462768) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855654) (lf 8265006138411358617658) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120770585) (lf 990907379560972370) (lf 8120770585) (lf 8120770585)) (node (lf 2105535) (lf 129749620686908) (lf 2105535) (lf 2105535))) (node (node (lf 84626873552489231146975240) (lf 1080943083460100112) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064504349) (lf 8265123239698251857992) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925351) (lf 1062924286098374664) (lf 1925351) (lf 1925351)) (lf 3457327)) (node (node (lf 6509830169) (lf 131948912214040) (lf 6509830169) (lf 6509830169)) (node (lf 8486466154191170060422) (lf 1008926171352268890) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484331) (lf 9002839851673342902292) (lf 16980484331) (lf 16980484331)) (lf 3490145))) (node (node (node (lf 900799099506311300) (lf 864780749122306076) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131954281660560) (lf 1008901982096457774) (lf 131954281660560) (lf 131954281660560)) (node (lf 6241820755) (lf 97863514972210) (lf 6241820755) (lf 6241820755)) (node (lf 8255135803) (lf 97863514849330) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805715081) (lf 123156242038880) (lf 10805715081) (lf 10805715081)) (node (lf 1515577) (lf 1080966173204283450) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 6789032397843495747592) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657969249) (lf 9003074065242245660740) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537051025421) (lf 819754091852234776) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564859) (lf 15033172052) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 1062924286098735112) (lf 7315693637) (lf 7315693637)) (lf 3440961)) (node (node (lf 160535408967684) (lf 6715425576528734748700) (lf 160535408967684) (lf 160535408967684)) (node (lf 7047028805) (lf 105012488110088) (lf 7047028805) (lf 7047028805)) (node (lf 16040911055) (lf 9002956945263654748180) (lf 16040911055) (lf 16040911055)) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 860169) (lf 8265006121918684200988) (lf 860169) (lf 860169)) (node (lf 120410416439435) (lf 1098983321835044876) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896691) (lf 8707691956389057855526) (lf 16577896691) (lf 16577896691))) (node (node (lf 7453250302387237781643) (lf 981884785264377910) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 8265042163909842763828) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 909834883244310596) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 891813888269008952) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46732801155093) (lf 9297861653864642740240) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719541) (lf 963875879145603136) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 747672311913824264) (lf 1826911) (lf 1826911)) (lf 3293453)) (node (node (lf 990879889489035404) (lf 12885426200) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613893) (lf 113257751412814) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 882782499758440460) (lf 66528037642313) (lf 66528037642313)) (lf 3342667))) (node (node (node (lf 13221568645) (lf 981874338628845584) (lf 13221568645) (lf 13221568645)) (node (lf 1400973) (lf 10469965852) (lf 1400973) (lf 1400973)) (node (lf 1071978770998018190) (lf 860288695038050342) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 112434676543674628493180980) (lf 990883184466690086) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1171471) (lf 1135012670153392192) (lf 1171471) (lf 1171471)) (node (lf 7852171285) (lf 8855274924974350483510) (lf 7852171285) (lf 7852171285)) (node (lf 8120885321) (lf 111057050402890) (lf 8120885321) (lf 8120885321)) (node (lf 1153060609204256988) (lf 107757508788284) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 5838675991) (lf 119856431841296) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 131954818023496) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 828737103596027912) (lf 843877) (lf 843877)) (lf 3490079)) (node (node (lf 1826971) (lf 14630469656) (lf 1826971) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 1080987063388209236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 7231925398996240449556) (lf 16040943787) (lf 16040943787)) (lf 3227993))) (node (node (node (lf 13356032135) (lf 117658683621400) (lf 13356032135) (lf 13356032135)) (node (lf 16040452263) (lf 6862999539014284247086) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020456222141603906) (lf 990896932791222314) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 828760191998033970) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 117660831105108) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107957911) (lf 109963645616186) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 1098993770618060882) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023663) (lf 909834883848290372) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 10469212184) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311925) (lf 1008916275747618888) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990891) (lf 7748515291257270468616) (lf 1990891) (lf 1990891)) (lf 3227955)) (node (node (lf 10805813393) (lf 1008923970718318616) (lf 10805813393) (lf 10805813393)) (node (lf 4899528773) (lf 1080987063925211232) (lf 4899528773) (lf 4899528773)) (node (lf 1135039063399416036) (lf 1062930883168141332) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178857))) (node (node (node (lf 109960827576452) (lf 981874339434151964) (lf 109960827576452) (lf 109960827576452)) (node (lf 63225878454323) (lf 7084387492795500675124) (lf 63225878454323) (lf 63225878454323)) (node (lf 51132995625029) (lf 882806688410271800) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980598971) (lf 909828284765143096) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570207763) (lf 702640708586242064) (lf 5570207763) (lf 5570207763)) (node (lf 4362543159) (lf 7600959383852160712768) (lf 4362543159) (lf 4362543159)) (node (lf 68725987057749) (lf 630578721601978376) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050849) (lf 990907372917112912) (lf 17249050849) (lf 17249050849))) (node (node (lf 51131384569869) (lf 98961684070424) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806208975238779568160) (lf 119861129461846) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 827461) (lf 666609714691473420) (lf 827461) (lf 827461)) (lf 3547567)) (node (node (lf 30239724199943) (lf 98966515908636) (lf 30239724199943) (lf 30239724199943)) (node (lf 5436416009) (lf 1098953083654496264) (lf 5436416009) (lf 5436416009)) (node (lf 1974385) (lf 6789167522324991524902) (lf 1974385) (lf 1974385)) (lf 3539313))))) (node (node (node (node (node (lf 548869) (lf 3342709) (lf 548869) (lf 548869)) (node (lf 1035927981531652258) (lf 7084387479601361141788) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 110514207752328) (lf 882810539720867852) (lf 110514207752328) (lf 110514207752328)) (node (lf 13577312605488510992464) (lf 801731997163995174) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5033271307) (lf 95668451049518) (lf 5033271307) (lf 5033271307)) (node (lf 11289920815357093109778) (lf 8855274923874838855732) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 64327135158293) (lf 1062954527768805432) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846119099) (lf 1098979471933276216) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013707411) (lf 1008885487810838544) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 9298059838636526469184) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839366271999406669852) (lf 666607517010395144) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1157563658807279808) (lf 134148204068944) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 121506572230805) (lf 1135006070465789976) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526433) (lf 123159932829786) (lf 12953526433) (lf 12953526433)) (node (lf 1892455) (lf 747674509326467084) (lf 1892455) (lf 1892455)) (lf 3293509))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 7600959364060951412764) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478159274122) (lf 882810540257738772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 91266444918822) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206980094371930122) (lf 864793393975787578) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 4094074931) (lf 123157382692916) (lf 4094074931) (lf 4094074931)) (node (lf 999917328870719638) (lf 107764958167108) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105067245789) (lf 101162049732664) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 83418980840616371454885892) (lf 8264952072126085890064) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12886417590) (lf 963875881427320896) (lf 12886417590) (lf 12886417590)) (node (lf 1843423) (lf 7453250292487068925960) (lf 1843423) (lf 1843423)) (lf 3522833)) (node (node (lf 188431) (lf 1135012667535654936) (lf 188431) (lf 188431)) (node (lf 11953940565910645915652) (lf 1008919574282502222) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 6789149498030877360148) (lf 1925227) (lf 1925227)) (lf 3244369))) (node (node (node (lf 1105927) (lf 89620666875928) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 8855364982673246896156) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 91266445205542) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135041812513980596) (lf 7453313361573549899818) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3154239495) (lf 109964249989192) (lf 3154239495) (lf 3154239495)) (node (lf 101167217918100) (lf 12214796342) (lf 101167217918100) (lf 101167217918100)) (node (lf 6510256153) (lf 1098989367538212938) (lf 6510256153) (lf 6510256153)) (node (lf 974959) (lf 108858631045180) (lf 974959) (lf 974959))) (node (node (lf 14429905047) (lf 927820696129224720) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998078634) (lf 963880277192114248) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942187) (lf 9002839845076273135624) (lf 942187) (lf 942187)) (lf 3309861)) (node (node (lf 1318945) (lf 113255335444504) (lf 1318945) (lf 1318945)) (node (lf 118210990497927) (lf 8855419057754612645974) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930667) (lf 828743699323617300) (lf 68727060930667) (lf 68727060930667)) (lf 3277149))) (node (node (node (lf 1677860873) (lf 131952334995480) (lf 1677860873) (lf 1677860873)) (node (lf 8781505959233624260750) (lf 8855274920576303972398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 1098971775352168490) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077753) (lf 882803388063383602) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035389081661512728588) (lf 1008923975214694486) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 100617327796375) (lf 138550948364346) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 129755190755432) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105473) (lf 8117513256112264724548) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 1134992876326060056) (lf 12550627475) (lf 12550627475)) (node (lf 11658900734477227950108) (lf 119860592590926) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 8929278100447367282850) (lf 945830694042075144) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522871)) (node (node (lf 15101075617) (lf 1080987063388209176) (lf 15101075617) (lf 15101075617)) (node (lf 44535120453641) (lf 860285394489851912) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449731119) (lf 882786897804951572) (lf 7449731119) (lf 7449731119)) (lf 3178861)))) (node (node (node (node (lf 9518817189505810874372) (lf 3449251) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 466983) (lf 8264979100320919928860) (lf 466983) (lf 466983)) (node (lf 13490487432) (lf 76972189941772) (lf 13490487432) (lf 13490487432)) (node (lf 16175194349) (lf 7231952430489609371686) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476770955) (lf 12080930868) (lf 11476770955) (lf 11476770955)) (node (lf 102816485367955) (lf 7600923348458071916596) (lf 102816485367955) (lf 102816485367955)) (node (lf 7852433477) (lf 107758515421244) (lf 7852433477) (lf 7852433477)) (node (lf 68727732019293) (lf 7748515317645549535288) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12013756563) (lf 6641530507245635469328) (lf 12013756563) (lf 12013756563)) (node (lf 3825639449) (lf 123158187999296) (lf 3825639449) (lf 3825639449)) (node (lf 139103053766813) (lf 6272640657369000624136) (lf 139103053766813) (lf 139103053766813)) (node (lf 3227907) (lf 1099008059235991656) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682637) (lf 1008906378532012056) (lf 121506840682637) (lf 121506840682637)) (node (lf 581699) (lf 15033368672) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 7453313345080875483148) (lf 16040911047) (lf 16040911047)) (lf 3227975))) (node (node (node (lf 106501) (lf 89619861536784) (lf 106501) (lf 106501)) (node (lf 1342130966965346314) (lf 9298059818845317169180) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 100949364644899552838074382) (lf 990873288258060308) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007157) (lf 8117450189224807006246) (lf 2007157) (lf 2007157))) (node (node (lf 9731940491) (lf 1008908582051905594) (lf 9731940491) (lf 9731940491)) (node (lf 4094107701) (lf 963869282075836468) (lf 4094107701) (lf 4094107701)) (node (lf 6510272597) (lf 1098986074036666436) (lf 6510272597) (lf 6510272597)) (node (lf 141304224653533) (lf 9002956965054864048184) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85771907383428) (lf 837748703581650960) (lf 85771907383428) (lf 85771907383428)) (node (lf 67624059232307) (lf 9298167925027583557696) (lf 67624059232307) (lf 67624059232307)) (node (lf 1843297) (lf 801715505831755784) (lf 1843297) (lf 1843297)) (lf 3326229)) (node (node (lf 1319067) (lf 981894675969933336) (lf 1319067) (lf 1319067)) (node (lf 1026930679425286276) (lf 1135020364117508174) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742763) (lf 747678908983590932) (lf 7315742763) (lf 7315742763)) (lf 3195219))) (node (node (node (lf 10134560903) (lf 102265520603160) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 1134992876326518812) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53331750363153) (lf 860288695306485802) (lf 53331750363153) (lf 53331750363153)) (node (lf 138554908639412) (lf 882798990016872490) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 11745239183) (lf 14362632278) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 1080963974181027894) (lf 1499191) (lf 1499191)) (node (lf 8120967241) (lf 6980100176) (lf 8120967241) (lf 8120967241)) (node (lf 2105595) (lf 115455700910140) (lf 2105595) (lf 2105595))) (node (node (lf 2214797333) (lf 981863891657768976) (lf 2214797333) (lf 2214797333)) (node (lf 35738222026805) (lf 109959216529480) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990885) (lf 74772159889416) (lf 1990885) (lf 1990885)) (lf 3244331)) (node (node (lf 6509830173) (lf 1135020364117164056) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489772093634) (lf 1080981566367072342) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639378441399517284) (lf 7748461254658811691028) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3375457))) (node (node (node (lf 110510650499207) (lf 810737553593761820) (lf 110510650499207) (lf 110510650499207)) (node (lf 1581201) (lf 109962840309806) (lf 1581201) (lf 1581201)) (node (lf 1089988771729391762) (lf 105015306485810) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2056315) (lf 882803388868755506) (lf 2056315) (lf 2056315))) (node (node (lf 9731956873) (lf 1008926174237950042) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 8265123232001670463546) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 1099008059235991647) (lf 1810525) (lf 1810525)) (node (lf 8658034801) (lf 9003002007648207601732) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698373275) (lf 95663149137944) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 138552290541646) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 1098953083654373384) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 1466531) (lf 138546787581976) (lf 1466531) (lf 1466531)) (node (lf 5436416069) (lf 74773166686216) (lf 5436416069) (lf 5436416069)) (node (lf 16175194287) (lf 1098959680724140052) (lf 16175194287) (lf 16175194287)) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 7046750217) (lf 7379562406379015110684) (lf 7046750217) (lf 7046750217)) (node (lf 12175328519691862294538) (lf 76972794044428) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679251) (lf 7748461264554416341030) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 837769597188259894) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273753084066) (lf 9298023803242437673012) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51132995510293) (lf 6980100156) (lf 51132995510293) (lf 51132995510293)) (node (lf 68726792364093) (lf 9002893914660080746552) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1220629) (lf 8264843985735028801552) (lf 1220629) (lf 1220629)) (node (lf 8120705081) (lf 8265069192104676802624) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232520860) (lf 7231871349203642138632) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3211529)) (node (node (lf 990879889489084564) (lf 12482723864) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630403) (lf 16912449656) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 9002839847275296391180) (lf 15503777959) (lf 15503777959)) (lf 3195211))) (node (node (node (lf 565253) (lf 837759150552727568) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 119857237147676) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770998051014) (lf 1098983322371915796) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676557187077582389300) (lf 91266445082662) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10537279629) (lf 12886237248) (lf 10537279629) (lf 10537279629)) (node (lf 4094074901) (lf 9298167918430513791028) (lf 4094074901) (lf 4094074901)) (node (lf 6510272585) (lf 108858631249990) (lf 6510272585) (lf 6510272585)) (node (lf 1153060609606975708) (lf 1098979471933636664) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 98966516703364) (lf 109960827043856) (lf 98966516703364) (lf 98966516703364)) (node (lf 67623924949035) (lf 13422461000) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709958095008) (lf 7231952413996934955016) (lf 123709958095008) (lf 123709958095008)) (lf 3359007)) (node (node (lf 1269911) (lf 13825064984) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768226848834) (lf 1135024762163740756) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906726091) (lf 765693304540315668) (lf 15906726091) (lf 15906726091)) (lf 3342675))) (node (node (node (lf 13355835527) (lf 548888) (lf 13355835527) (lf 13355835527)) (node (lf 11745452175) (lf 1080949680529866780) (lf 11745452175) (lf 11745452175)) (node (lf 12396644407632502259728) (lf 105014769614890) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986798647) (lf 909820590197129258) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745222791) (lf 1335416) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 8855301948771138011194) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900407449786155080) (lf 115455701016658) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 2056439) (lf 134148204068924) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 837755296490422296) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 8855419050058031251528) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990887) (lf 1098953083654209544) (lf 1990887) (lf 1990887)) (lf 3506479)) (node (node (lf 4362346513) (lf 8053751832) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 9298167939321234718810) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177957) (lf 882786895388966932) (lf 16175177957) (lf 16175177957)) (lf 3514795))) (node (node (node (lf 900799099506311300) (lf 10940022812) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 6863008549512073887796) (lf 1466419) (lf 1466419)) (node (lf 5704933445) (lf 1062947375842844722) (lf 5704933445) (lf 5704933445)) (node (lf 16980599027) (lf 1098976173398556722) (lf 16980599027) (lf 16980599027))) (node (node (lf 720655664502898824) (lf 123158389522528) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558581) (lf 9298239979323086733370) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605909) (lf 630578718649188360) (lf 68725718605909) (lf 68725718605909)) (node (lf 8657969217) (lf 108858631127110) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537050976269) (lf 864790088797028376) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 16107044948) (lf 1564855) (lf 1564855)) (node (lf 893029) (lf 1098953083654569992) (lf 893029) (lf 893029)) (lf 3473729)) (node (node (lf 1368103) (lf 6862999529118679597084) (lf 1368103) (lf 1368103)) (node (lf 4899512329) (lf 74773770788872) (lf 4899512329) (lf 4899512329)) (node (lf 16040911023) (lf 9003001981259928535060) (lf 16040911023) (lf 16040911023)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 7046897673) (lf 8855301932278463594524) (lf 7046897673) (lf 7046897673)) (node (lf 1053962173398212802) (lf 1098955282677751820) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846332147) (lf 9002839861568947552294) (lf 16846332147) (lf 16846332147))) (node (node (lf 1155085) (lf 1008906383028650038) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 8855337974269622157364) (lf 1482805) (lf 1482805)) (node (lf 5839151175) (lf 107758515519556) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792889672121417788) (lf 9002902921859335503928) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 46732801187861) (lf 7084360451406527102992) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565532897460) (lf 1008911876090396736) (lf 105565532897460) (lf 105565532897460)) (node (lf 794719) (lf 8707610875103090622472) (lf 794719) (lf 794719)) (lf 3326221)) (node (node (lf 270351) (lf 105558753935384) (lf 270351) (lf 270351)) (node (lf 11953940565910847266882) (lf 9298122896727891165262) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8121098345) (lf 891789697402585100) (lf 8121098345) (lf 8121098345)) (lf 3457359))) (node (node (node (lf 10000375941) (lf 1008895936393117712) (lf 10000375941) (lf 10000375941)) (node (lf 1941675) (lf 138548935098396) (lf 1941675) (lf 1941675)) (node (lf 8781650092016033906830) (lf 91263693455398) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187076642734132) (lf 1062940778773151782) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1140973579) (lf 13423108168) (lf 1140973579) (lf 1140973579)) (node (lf 101716973740181) (lf 837769594302578742) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839069209) (lf 111063493050442) (lf 5839069209) (lf 5839069209)) (node (lf 1056891) (lf 990899676335603772) (lf 1056891) (lf 1056891))) (node (node (lf 12282159251) (lf 123154966773776) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 13422755912) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 7748461248061741924360) (lf 876645) (lf 876645)) (lf 3178789)) (node (node (lf 1237135) (lf 15033171992) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768159698950) (lf 123153356161108) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250155) (lf 801722102901522452) (lf 16846250155) (lf 16846250155)) (lf 3277145))) (node (node (node (lf 7305658333200028598407) (lf 117660831105048) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040452239) (lf 7084360467899201519662) (lf 16040452239) (lf 16040452239)) (node (lf 102157552558725185994768402) (lf 105014769811498) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 7231952437086679138354) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 119857706909780) (lf 1187857) (lf 1187857)) (node (lf 135802102669491) (lf 9298059835337991585850) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 1098993765584724050) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023615) (lf 945863679390908484) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 927827290380009496) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 9298167929425630068808) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 882780300735184904) (lf 1925315) (lf 1925315)) (lf 3359031)) (node (node (lf 12953329821) (lf 1080981565829988376) (lf 12953329821) (lf 12953329821)) (node (lf 57729259987013) (lf 9298240000213807661152) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 1098959680723976212) (lf 1957999) (lf 1957999)) (lf 3211625))) (node (node (node (lf 1138699) (lf 1008895937198424092) (lf 1138699) (lf 1138699)) (node (lf 32439284424723) (lf 7379535397975390371892) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045651) (lf 909832140437930040) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315739) (lf 101160438956088) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422740499) (lf 810727101253746704) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558553) (lf 900825484228100160) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555767837) (lf 6124985639985762959368) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050817) (lf 115455700910160) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127537679366701088780) (lf 963869282075574296) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705601592) (lf 123159664394326) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443613413) (lf 7231790286609372577804) (lf 16443613413) (lf 16443613413)) (lf 3178821)) (node (node (lf 56628540203047) (lf 8264952078723155656732) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874249) (lf 860268902083624972) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856946257) (lf 765703200144965670) (lf 62129856946257) (lf 62129856946257)) (lf 3178869))))))
set_option maxRecDepth 524288 in
private def p24678 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11b61cd846c840b07ac10243d5872e0f52256c52b095912ae29584aa895314ac25442eb86ee0baa177c37705dd0a760f7829c852f07bc14b429b83de0a6a11dc1ed04750f5e1cb83d687a70e5c1e943cf872e0f3a1e8c39707a1108e1cc8422884b0e642124471873611c2252c52b0949129e29584a689db14a427644e98a5213a2275c52909d53ca61cc8f288a6f149c29b45358a4e14d229cc5270a713d862958f608fb307bc3ec4f6d86ee3db2407c0431e7904b601d8ff702591cc640787308817192420542098b2e082280bd0171b62124471a5027806a0e92812c5570c8d1d2e407874a8ec3203c3b0502384620d12810c1630325407e0c981650a2540762c083b2a037014402e840a84cb1b9413281c481af07bc33e86770539034e06b80d300490e961c683a4a03311e4249848f1bc511be1cd846ea02f124c2478daaa02b07341a881590301404e2438ee6a023126c2438ee8a01f05b406581c48e6b1df439a500d8cfa0d1a1d8c03d0761402e26684c5096627722f5c5eb0bd2159a4c5c31b060a0c5c4c5500980a2401e01d8072a00b37a423d8eea9ffb37dc77784851e1111be316846e95832b047fe500382c202c40c950018df6176435a446f822611ba1a4c37506913ffe028807295830c541818ac09ffb264c17e89a49ff704242384ff9807604bc7fbc01b00e53fd6028820a9fe716542c886e495d72934575835116413fc61cd810908dd3fbe33e834895cb2c4c51e835115c90e2e37f838a9e9b0e6c23747539e9a1d4a7f6c0c304a50d2e1ba834a9fd70dd433e834a9fd3058c0cc4fe785fe2a527f2c5f70be6159a1d0c38d07412a56042822e8a771c0429d4a7b89aa2d424c2c4c1097612fc5ae497787f215bc1d242ff9e921c6217bc2f712ee0bfc53c831914f50bfe17f8307152925de17b898512ea0c044bb4715872216c438a8fe09fc70dd430f8623068d3f86044822e9fbf15d41d347878f9a1e1a7eec0fd00660af42438f630e560492396c7cd0e591cbe3b7872e9fb715542ab86889fb315342a786888c93165c3244fd7823e060236dc6db0db21b5c10182f3037e099a21dc52701a210ea7eac3730e0a079c1c54fd38e0a14e27e8c6ff0d713f3e2f18371018609427e6c6ed07013f2e28f86f508a614c235ec0b701621af402a80249f930e342ba83a29f8f15cc0148f7a9f0f02147c34fc58ae61a4c2e74fc38aee16bc0428f81045a3f067a4873e9f7b1c147de4fbf811208b23adc8170eb53ef629381e70a753eee06880f69deb15ec2bb8ef49f73044c23942d786de0b5a7c7c36b1f1d3ede01583a29f6b0e5c02b80db07ad08260f5805d04ba08227d9c2db0c91108604884209f6305940b084209f5f11a45cc4fad8a563cdc012815f03893eae229844712713ea63b88fa790461d4a7d2c1b5038603da0d3c655034d3e8e33c86770acd3e860f582088c9307ac3244f9f86e60e2a7cec67b0a1e1ae27cdc5e30c153e662f181f904a53c6629680db1e313e5e04884249f2b143c35d4f938a3e076c7c785311f231de43eac7d70fa93e3e0ed8384834f0dbc0fc85e304a6069c16c4f8d8cea057419c43af80860eba3ecc62d02260a620cec61d0c95066e0cd81af03391d062a487d90b9d0ef62c6804b07791c5e3a088190e2d3e2e2a185ca9f131fac3a14f87804e03840524f858e161dfa7c1c5490fb31f9c40b87d89f0300bc0fa4f7f8c023df62d685ca9ef70ae40fa4f798b5e172a7bbc6930b993dd61d185cf1ee71e0c3f5c8090fd53dc615c8f6f8d2618f27b6c661028e0bba3cac795102e1dfa7b5c019002601da7b4c191025d3d9e2b1854f07653d9624380fd024d3d8e2bd82bd03e93d86330814709513d7e093872b8e8a1fcc395413780820eba098c67b09d101f609b8015026101ee03e801100f53d66293853a8ba30e647ac45cd8ba214fc2e64f5d9ea604b27adc5ad0b9d3d662e0809b08453d5e34283469eab00147a84f53820a040c0e24f198bf210ea21fc52d0bf210fa1d6c39507591af60c2818b016207140818f188d771aec36786bc9e3307ac05d8025030a062c78c4f2f83de0b0c7974f518c320a1279fc52d08751d3679f874c9e9f1b3430588211e9b208c3fa4f4b902e1e523c5c39507651c2e385878a9e7b0e5479e4f49902e1d327a3c78d0f2d1f7e00187b38b5e08b2388c7110f651c3638687de8f1b1c343c64f45872a0ec238ac4150e2a1d427a1c5cf1e831e5479fc8170fcd3cf62c183b28f37041c09a47158e2a1e6a3aec75d0e9f20243a74f3b821204d279cc7d30e471fe43914f37828205140124f35828604fc012464f8cf60594274464980ba082a1c1c36b07050bee049825704750be6327854f0c910bde17b82f906260bec4c542f985ee2b0417c89a485ef0c3417b830b13253cce26384c5095e2782798c47509123a3a797c1070c460a62796c1b1036e0662795c9c3171e12ec5c14f2982c205942124f27836606e40cc4f2585b60c8a790c3fb1d813c7e7908f251e3d398673082af054239a2792c2b3054239b2790c2af1e413c8e36a86cf02c60d2278fcf1f1e430ae41538e649e3f39741558e869d0b3a0c3008e849e3b2cec22989369e3711342218b689cc339841538e7e9e3301640e24f1780820eca78ac03f02693c4e1c68491074133c60148033005e33c2788c1db0701) (q (ReplayFast.packedGroup 6 0x291a516c447145929ee183813b0caa0b624d8c4c1099a2eca4c2c98513d226c425e89dc930b261453d8bcc89872eac4eb84c3136943b687684b789a212da877c147095943b68768b5309a626b2876c4b9097626d225bc4cf096e2782875c15f032543a62698f2aa1cf044408681c4a1cb2714280895ca1c713442638b4e9757133c26289aa92ab0dd40b181c492a7058c1a54947928e2f744aa84491755251e4a3845308962e9a4a3c953088e251a870c5f901b610f286fc29f21963c7a86ec043026509467d48250a063076c81850d9a1b2250a86dc1631fdd43665c784531725435e311864aa1071ba40ec845309fa420a86ac1cb08a61bd427f9082a12b058c84a50d384620d2a868c57f0c8d433e01d8074827f04fc17550cd8f3e1f4a865c107052943260a384aaa18f1d9c3ed47358e6a1a72862c0310746430e05287518e3e1e22007c00f0ea141a60f09068a18300ec09950bf83c214da342c68504720d2a85ec03b1ef6009285dcf7b00e542e66a882111c4942de01e83aca16b1bf429a50b38e0214d2858c2111c5142be01d90ad9ea604ca855c1650a1a0662854c54d0aba192a853c3c1080942966b582131a31428e10e87f70c0d42860e8806701d1427e2a68f9683070e0c0c1909d8e661de284dc0c501cd42661188244a12f418c1d250338dfa40ca84ac2311fd5424e0af8161004942460b2819885cf07141738266a11f16840348fbea11b058c7f5508b8b06192a844c6d10dae1ae2843c71f0fe1421611d8244a107085c7e550818dfa19f435c507f8cb21b9283ec5e7085941ee31386e4a0f3179c128507783be3fa283ac05300e941ce2df823aa0e31a141a5506f8cf6142c35c506d8e7e07d27bac0c30bc63dd2824c35f209141ae10082f10f9f1b7413347238a021bac1db42178fa61fdc39187cf1f4e030c2f18f9b1036085c074505b86be416a834c7010a71419e37683830d3f1a7c3b9c8030ee5408e0ed9022a0cb01041d650638e921e22830cfa70e41417e11a85c2a0bb3cd4178505b839a140482950598bae159a82bc0b5015e009282ac51b09d5414e2299022a0a3030c40f504f807e02ea40fc383206a039a39ac735103d41360288fa0a09716041d550498dda0e0a823c16509d541162cb83d4a08706e407b44db8ce2136a820c57720563e242e7503f82de1a1c275503d878210e281dc11b03011b061e0843d0c1b1b7425546078c1a1b043035039839a40de37b8382a06b1c943bc50338a223fb2818c6f90705408e37c83831f233e441db500f8fee182a3fec77b0ff940160f285389fdb078429c4fdf876e1f563ea87fa9fa709bc03d4fcd8bce094a7dfc0e90e4e182a7dbc7110f093e4e0f08f589ef7013402781c48e7b06b439e4f7581ce1824393c7270ff93dc62f6843c9ec717b43094f13878212aa788c0c501d12b06089862d0535262e008801b02691af601f86bc84cb0de41324977871a3dd20d3c305034d20a680c9004904f15ec7b8482586d63e4a411c37520452086294900e903b00ac4bb471581121c521d9c3990765206e1b88fec9033262c56048178a4e3f4a404c36b1f991fe61c68fde8faf0e347db47cd8b623efa298c0331ec510662bd8f7a870b0dac1c2425186e209421c8c39108310ede28f853086df0e3c1db42d986de0b62129c37104a509361b8824c882b0e4420a42d586de0b52127c371049d1f0e1b58f1087030dac1c0437f86d60dfa1bec36b06f90e8e1c683a28efb00d4789439f871a0e7a1d3c38d074d11861c9846087730e3c1dc43bb871e0eea1dfc38f077d11761c9845c88cb0e4c232445f8726117a26dc52109b510b6292842c8ef71df43bd47678efa1d9a3acc77d0eb11c9e3be8726835b1f5c0d647338fae1cca3d0c7d70f411dbe3eb87c28e4b1f5c39247498ede1d2238fc76f0e3d003e3e6800e8f931f343e447c18f9a1f023d4c7cd0f511c763e6871c8f6b1f343da47f78ff21fda3cfc7f90f3d1d563fc87549007207440d473b90461cea389c8230e251da641187688ebf208c3af47f38fe6200a3e3c7f30f8d1efe3f987be8edb1fcc3b647c590121f123d3c8090f4d1e6640487988ed720243b5471b90121c6a3ddc8190f751e9640c87a48e13205c38447ad902e1eb2366c8250d991f6e41486cc8e7b209c366473b90421b322a4c7db0a9106b639e81ac8e731cec0d647378e7206b2389c7370359003e389800e8e1f1c3c00747098e12003a817c5731ef540b6021878a86730db419c433b86da0cea217c525085d104e1c88412882f0e4420b441187221042231c39308c540761ca901ca01b0dd480643b1872a0ec2098c529026114ee293853a87170dcc1c54ff583d63fd278bc3951e2d3fbe1ba8fee9ff70e6c7fd4fb38b2e3eca7e5c1d91f953e3e37c8f8e9fc316c47f04fb187323ec2210c39908413ee63168fb89f2f0e647cb502b8aee3e027c6c36d1f190ef61c783bc9ecf01047b343af872a0eba09bc395026d3d5e1ba8f568c9f143c327426786f2099a814c3991e2d0eae1ca83aa884f0e64213441f8732107a21cc52d087110de2968436887b14b421e42ed86ee0bb2178c37705e10bce1bb82f288d70e6c235434d86ea0d321a3c375068d0d161ba8344841707ac105420783d6081a106c1eb04190bee0f682fa852b07bc14a429983de0a62239c39b08e5) (ReplayFast.packedGroup 6 0xd641a88c131eb630643588ac314da07fe14082a106ea0de40ff42d1854227d4168910d180907fe0ff81fd0a921c242d3807f0475023e190808f184e00cc63582a7048632ac2bb81f50e7e3d243ad8c51045303ec150832d0b5e2a0c141408f806e15f4047829f03ea1d1c3c3822918e60e8c1f88c6e845300dc2be829f03ea1cfc3ad8f4914ba08a411e8c2084530cb45f5822b0452151c5f8c00d050d2fae1968243186616bc5f5822f001a0a0a52ec0370afa0a7c0fa873f0eb63d2415080fb14ba0cb414182870a8e2a0e0fc822a94bb00dc2be829f03ea1d1c3c3823d0afa00dc62f8c570745280e2be80372295023e1ba808f1406308c1538a83065a2fc2501c2b71549023e1bb8373011e45841918c688b7316bc2e7408f854e29745f884850936125c2dc857d006e30dc04781f50e861fac5fd45b98b72319462d8c5d0afe280a047cced19b2318c3108c1d011d2fee2d68bfa986f30dc8b2808f2152331261bcc6518b6317462a86211f2e30762a6864a97f7173c345823d05f231925f8c57d006e30842dc808f1866169c2a6855d03ea1d0c3f58fc50b9e449c61b4a5d854e0a841ba837706f2297253bc77b102929761968a5d03f229da5f5c1f905412f8e379838494f315342ae864493eb0dd41bb837314ee29e41a889f495a70d64569432184ee0a84190857d0af631ea190c2a1187a2fac1908be317f630745f88c7897f72fac61e832117c62ffc01b82bd22722fec6084be399062f8a650c20f1909321e3a48530990744e41508c87090a126c66e8bf1041e320a643d13b190d323600a801f0175321e01b82a106f20dcc107824304ea321c11e85fd189e16bc612c3a71ee6172a5f1d16122763092190d16117d630f4150821106422ffc0788be2864300dc89c8321182230145f88c1d057a2fee657853097e30dd41bb8be886430a841088321057a2fc2190c0f106412fa631182c1052d0c861bb837317d22fec160832097e30a841088037227207d40788caf17e12fae61e82770542301c6138ca1191a08445f54caf8c2e121c07e873f0e8e1d143d6872d0fe6118409284c10c7531ee8968caf058231ea5f5c0f117d5328614f82bd225932361218cab191a00cc89c8ca106ea0ddc0fa87470e8a1cb43f98cd5195e188c14e8015003e33940b980ba98a308f46284ce581fa11ec0934cd5890e185c7b74c3da1d20a841ba837721960afc61e8c7b841e31ea61ec37706ea432c14f803722260ddc1ba90cb057e0a8461e8c79841e301261ec37706ea432c15f9179020e3cbc89c827719aa30f41bb837319ca206463c4ce58c2a209c1218ce6987b0a841078c3c811f0dd41bc808e99ab00fc672803f090612547b48cd499cb337423e8f6919c943a610982a098af0fc462b4fe1807203c403a45b986ea0de42dc808e9e8f0de41b98274997f3e242e5475d865a1d72606cc0122ca303265acf470829329e1b98fa504e9322e3108f4c987b0ddc6458f2f18d12fd62ae823a854343a415085710afa329a150d0e9187a0a848be910b17e91cde3b0873697eb455465a8ca717ea0f84024803706ee0de4102820722de00642aa858718e60dd41bc823b18be07d464a873f065a3d243858fe1077632fc2148422a2ff15542ee517d987a0ddc1b9821b043a442c1938be8a2f715fc322855d0bb945e61ba837722ef041c14e51758afe1ac4322517389ba11aa8b8c55d0c8d45b63848be78e32028a150c29f17ce0a9c150910d18f12f9e8b68c73043a442c5f3516f86ea0ddc1bc820500360a742ab8206a2db0dd41bb837922d70a5c14a855700360832896c37506ee32bc8968c6a811f023c11d5169810a02928b3c70b0efe1f5a8b2c37506f2455e2e0809b047543a661e837706f2455c2a582069e573cac5bf90e91375458e0088f44a2c30ddc1b98818a2bf00543c54f2b893a3cac25c84c1137d457610680110f15455e8ab8c3ca27f15b4156913ea2b71c443c8513f8c3244fa8acc7b50e8d455e1bb83790f160044102515586ee0de48a9c59700ba08328a8c0190419453e20183b0a29b006405d514b874e44443c451498e7e1d1c3a18f4b0e3a1fac20a80a50896172a8a3d09d030145162c4836e9f2f13747cb514380a60f528a0c08701512bb61a8835f15d944fe33284930c7531162c18f16987b44ec61e46378e8a1fcc31b4c3d988a086c61e513d8c42191289dc37706e60c9a89cc37506ee44de089862d053944d62db85dc8b931fac2e4475d80060014117875d050d44ce3a3871d014944c626e8518a25f195453d86ef218d44b6311829695130d44544512ba10e02a2894c0850151449e345864ca24b0cb454ac5af1529448e38d8742a243064478a511f8d620be2501c6210d6219324fbc9f913ee0d4c501511d8b060ec288dc61b0202118288cc03b222f042409951158fe61d12889c80722231d240fa510f8c423fea886c37706e60c7a885c37706f244260288204a20f178c304510586ba2022881c36d0ce61cea880d10115160d4c53f510186ae0d7456850ff8dee207e0eb881ea0f718ac83d50fd9b9a0af475450fb8b0604da87cc6d1095543de2f184510c1543d60f2853aa0fb06dc2765035819241f2065c0cb019a009240bd03507090ce6339833883cf079c40b50f38dd613cc1db50f183ca3d6284dc1d90892426a5d5c44d0882))) (q (q (ReplayFast.packedGroup 6 0xbba8e0c147234a0bca8dfc01f025d2c7e26984cd163d444e0ad81ac85230a4488946158c2a10128dec1f91a3946ee5d58514a373155c2ae85fa86170c2c5555103a2061dc20a1c2ef05da050c7d051b78abe17ea7ebc15906aa3f5a8dac16305120d228d9c1eb03de0bb28d8c6e30dc2061c09580cb03893f762fa8fdca35f0a441a451ad8dc61b847a9812ea35746943b551a9807e04ba8d3c39b072e12928d2c1ef073618b42b351a39e6e12aa8d0c16508e1464e25591930949467e59d84d5171d25f6318863312f946767538e9b07be3a32863c68d218d466e2879046a333051c1795197a1920c9a5e0c28905952d868cb8b6109962f028cbc4d5099a2d328cac1dd0a59464e0a08470a3230a247f7518f85123fbc8c6c1b705e53e4609d82d68c9f1be47c8864ea317142c2754b1788862c5a8c4c3c10bf5461e08781c4a30b16341df518382de059c2385181828e0bc22e4c5c90e8545f60d884aa93e306c47ac4809839a0d7c40447318db21b4c4f841558e6204ec0aa4bdd857a126c5014bcf97ba27ac25d8bcea2f326a457d8319167d45d602c820aa2c312f426489d0a2ab2b04179514b809e12b24eac9d513d62f042638bdc965b269459684c7164144b60b7834c965701747d04b19963211045954bbd80b244b24eacbbd13ce13144ea4bbd89a613345de504985e60c92261d04909854526009801900f144ee028804f05e515263198548a25b0b8410540ab9e921f32053c0ab0006029a889c1630691442e319830d1d0d438e13185faa15707740c9502780a60f4a7a8c0fb1ea11af60f586bc92ef15d44bb4d658cb2442a1bec1d706f933568138d6485770aec66a4c07805e301a402c57310092b0e0138ac2a0a3075c828500b891e444a6b1d0271ac53cce8058f329ed315bc7b4505380620e9a7bfc56b1efd412626990e29f33076482948bd86e23e6245ac57d11690c8601b8320903b073482447c383c242aa391c1cf0e450e361c6881c8c9f1be43e145298a52193a45ac0370745221645e912d116a0d44442512d86a60d7c43948bd914e22f41ac8874a24f02143d951138af20fdc1d2510d89ba1092885c5650ac63cdc01283c70955432633090c8a1df188c160864a85af195416b50e984622eaa86bc16509d1434602d83d0a197163c1e950a980ae071283cd079127e11145b45079889e110449c5045a08a113c2268940a08b24fc2288b8c86fb0df47d4881aa087077406681c49ab33564821902707da3592821cd591ac6356c1f28d5e9ab3356481390431ac935666b18d58a087409c1ff8ed89acb3594770502787e60fe41f08ef69acb0ffc1f38eda9ac735946b583df1ac535961f883db1ac9328615082131941217e83d829a8a5b14b406881c490bb217442f85668f631f143d84bcd8a3e148c5e649ff869e0d444ff4f339e6627a479984b51799403e2e0809b0a1e10927eec5f10acd209637c88249f83188c3224fb9813213942124f9783be3e7a7b7c46d0a9e457a7b4c3df204d3d9627989c49ebf127c88d4f5b85820a62676c03919d9000600083a49e8714c47e087cc824f0d440934f2f87b23d1267cc583050d18ee243863a99db01446724ce7857e041c01f813299cb03c40394ab199ca2ac44c04ce58972134c4bf4cdd85b60a5a66cc581026d1f763ee85a4998b0b6c1024caf8f121c7c8b44cab813e091264ac2b918d1318e2158c62990f0e9c3a8c7510151320e21587e71e96105263dc03b1fee04ca0bdc623058605ea63cc751074531ce01d8c6f80a201e2635c107053531a62b88f8098cb188c08382c30535318e025858d0775317e020901c9363134c4d84c5d8b0240b262dc09b0b82109a62bc6230535315622389c098a31dcc34d4c3d819241e261bc7bb0f0130ce37b85e103ae112c611cc230709309e052871b0e1d309637b837e9847403c3bb4c218ee61a72558c4c115613076084846c98330e6c7dc4c158b6e107a609c05307a12eae343816f069526561af8359132928b62ba8c24944f01748224807975628b451347b5835e410a092c72d0f6a0492394c0870b5a4522231c463024d11862bd82bd090e185c07e8c870f6e201c230863b09823f72231c4630f5a1ca2092c12509821182608c6dd0c25303633284d6980f0adc0bb8f5f03e9300e2db8422980326e45ffc4d316e92fee2e0842497d709547d04ac381c202aa541c087014929b628981650a3529a60b284ec882b021c2d68414900b0aec66a8177100a1cb47b24a5d8cfa1ad2502c1511fb927d636b86d113e3190c35a476b8cc243ba30ac3cf07ae014c2074549810e16b47a1841486cf1dac3a14321805e00a467c42d1846e05ac1a242878586435a141c621045313747fd41ff806e15f41d341fd8afa00dc0fa4183839a060a047c08f0542084c64a417b8d624342047c321036a06ec0478c0718062ffc0c980370afa0a9c07d81f50e7e1d1c3a287430e921d6c39687870eda1fac16882cb03fe0a1c30a81fd183215fc8ba864518261a2c0bd836683fb1d6c07d82870c2a151c1418f49071a0a841ba8379045230046068f5b0746172c34586450a9a08ec60a807f0b3a1c240fe8a6883ff03ec1c6837706f20dcc1968c01181a15240938485092e3044609862122ea30647ad835313e207fc5024549865a303460080fb071a0ddc1bc837302f6) (ReplayFast.packedGroup 6 0x406680c8326a45f0f048645019819a01c436990f10b66406491783c11e55406636990f1203248e68648f2aa45f407420250198b1e48ba414c8292032124423b8df4a46f122c2448ee4a46b074c4df51d79e362e328dbc03d203946b601d91aca24f16041d84f0b80a2487a535c7c50f0528c65188a2494cb35c40bb8daa93e72994535835113e53aee78584851bf1393e7278ebb1e86375a715ced7042638aa71ace2104263b02717cef3042638d26d5cdab0426379a6c2ce2d04263b826b8cd8504263672596ce2f04263bb2067c0f1019b09cc0678d7123ae079413580f7019a487c68940cf9ae2475c0f2826b1c7a46dc13786d90da61b748c487b5019e03dc066921f224e0eac8658d59165a08fc1a59217144a2b741a88afaa24f35c48eb81e504d603dc066921f231209bc36c86d30dba449c5964e3d83ca3eea68dcd1b043a084471e51d7a3ae130a919c4cd137d475e8eb86d90da61ad41378d710dba4624135840d0b1e2cac8718d12a4631644103522f84d617ea916d22d13a5475e1358a1f224e344c0f5859123da476c1034fdf8dea3f7c30451279ae216cc2ed826b081e287c137878b0022487c89385b304d6475c2fd51d9a3b2274a90ac2892019475e2c7840ca24f462436e85f5064e0bcc14681ef0acd438e16092149aeb16448714d1f8b5a16bc7234b2d864e1ad416082f285ff3e1c17f91268b7716ec71f82111ae916ee10e82131a3d033e0ee91890f6a03dc7dd90ab0332033c2dd91d7165948b63fe8604a06f476481b5203a4062cf2909c99f1e66209447151d98ffa4762682c4931a0935ce00b92129a37346c1098d729b1308446c4522b864e344a0f1c1e30715387e10c82111c3d33ce679821319f9425e0fe857d006e425a914c201064d1c5e38b83269b9f37246ea84831b9d35c66b880b50f16103c906506383fa418c45a5227859a2ed41645225859a1c5e16d82ca80db00a4036871703e9488e62286b49e1f15c47874d13a446344c10d820f1a39344e6898d42a447086410e82111c3548862b885770afa3bc290fc5911f413abe2c8825d1f41344e1098d129ae3176c3984d5d9aba126c2428eae9abb3a5c2438e8e9a1335746828d09090634326aecd5d093612146b84d5d9ac2121c6ae521d807e2f3a90dcd2b0426343a90cc6170c79485e90b8d530426345290bc211043a389a5a8c4b316a148561798326a427008c0f7812f0595483690684c2a42322fc907c8d3089a235268cd20f04323462907ce15042234f2852c9a3214934661078d18a41b1b4c878520b9d1a34f41fc8ea6a413008c0f7900d02e116862d185a1172547a610e82111c05268e10e82111c6d236e79988da91c7268c5df48db91c6238425c88daa00307bc800462d8c5a47a2903c0331a09481659b84bf9352133459f44b1896212fa866c6d90da61ad439890cca3631b6436986b8a19b19047ee4a319476110c5185035a19a40d26f8c4f516e52cb609491b0963f46741f883e51d112c667428e7e962f2ddc27f8a3a935b26b45c7499f965a2c7c4cf49ad937e13345ba44bf897e26b45a784b516a52c160ed81d310c52c0e6f884831bc92bf658b8b0315fa2c1258bcb19089a2c5a261c4c321d9274e37b8384934726c44e9499f933e268a901c447166948062558984a3b31bdc30447d58faa181a5dac107025d2bf62238afc933f13144cf46058dee18124ebcbb50976275a4e8c9d113a546260d881bf01ed16762ce860494ab29541a9835f141d2956579835114a92be614e82ca94b705a482a4a1394b60d4c1af8a1294b7296c1a88af8926b163c8c446e3925a24d2370c6e30dc216f411d91d9012607128ffc93506c2247a81dc503207547d6329873c925b47d44898359125947f61e084aca3f719041654a2386aa0d5c511491186b60d3c48851f98a1a411a3b1c7550ec547de01c80baa3eb0d4c1af8910a3e70adc6f751f19d4e199475451ef8b66177272ecdc7055239728f6c5b323d7176c2b3469990061a62800d187004917ae36c90010bb21cc42f551ab8be20f048d551e9822611c2359c50b0d65470e83c8936a30b0a248e18348a2fb45f47ac492980964612487c92906ba0d7c4874929923a0d6c49451e7835e14e28f2c6d90da61ad28f1c017004202ea8a6c011229947860d882f0a3bf04a40c951dd86aa2b428edc641051a0b228c3c6e30dc2042c8c34237846e02728ecc09723a1475e2ad85610bf547563798380943f0e5c50f51d3943a2b541ac8b2e9cef0a9c73b51619cd20aac7664bcf821204ba5e5c3531411277e5e78bcb13be279a5e5c4d309822f2a4efc4b913bd2b5e2c783d69593188c14c4a1f873216ec0688438940328045498ad706aa287a4f0c6530caa2b224dac9b507ea10046a449b59d820fdc6a949ad899a13045a344bf935626b425989b4896312c425f84d509962ed2258d16113ae12c44f051d18b7a08ea8e7d0c9130947362c783cea36f152c8db4b319662287c1ac8ad6a33f3a1c6e382ad1cb943b68cf89be930b43b44c250018c8240028d1d1a7234528561a7835b06ba28528dbc54d0bf52bc60ad815915e1442e1ae910a940346dc5008351150d46de1ad834f142116ee2ac91b6811b16ec211408b811a022c0e251cb8022004c06e51c980ae0f4a4e8c4b913a1471e2b28470a38b09dc7c651c3836e)) (q (ReplayFast.packedGroup 6 0x311c3858fa10e62011c66f4695857e01f2120c69504820ecc2c28c1f191e32a4636854f192a1cfc3a38f4b0f82104c64e85230a3e199426b849308f230a41148ca28f7b004c0394695848232a412083b3194a31b429085230a3e199424584d70f7a1f142828695191d307e1218c08979f148c5b84241876631b41208569073f148c28f848f0cca0e7c61b84d69763148428f850f20662e1a209c5250a42307a120c3b3179e31b42b48bf70482338424a87d719621e1407087c7182e1efc1218ce8848315a4636802b198e335c2a782411ff630c424d8bb08483149429084dd19821f5c3bf8f4b0822104c67480870112305c1208c60979f0ecc6368bce97631494290852316922e648538bb08f7f148428f87be979f22d43bf870b0f121d2429285230a6230c45e7804700a6337e1dc8cb6979f15a401b8cc719ae00ec45a87850f8e1dfc7a585210a3e337c67084950a0e05cc5e74cdf8aa615442a785250a4200ec0848ffb004a137403f84131981331e24183a51f6e32ee29085230c2e1172658c5250a3e115c3d3839e98db0fbc1fd8ca88f631484291861708fe31b43d8845c98db148428f869108fe1412633cc6d1f6631025fec09100491efe348850489b3148c28f815108f613645f587ad0f711df63df879087670ecc5fe821d19d5104629285210b5a10421d9cceb249e1df43d1870b24920ecc658803d187232ec20180789873149429191448efb33ac927851f0a4a11541d98cb1007a180480e8cee8767493c1d98c390a4a148c28f84910efa1e143c087bf0f4a135c22a859f19d5312e3df84d8983f021c2094beb8a42148c07e845e876733ac66f8cb10766331c63387a30a4a147c60f8cef0c022fac6258454983f337c65883b3198e319c3d185250a42148c28f858118be312c60f8457010e03842098bfd0f2e453c3c691451975319e29285211e96104420985ad010e33bc62f8c1e9897337c65880431e5d2fae1d98cc719be32c429285210b0233bc2d684111e961f9c7bf43b399be32c402185250a3e317467783b32002152c2b483d9249633ac3f4860108aa1e8c385821d1ef2084c5fe8c67189649245f5524f87f633aa926cb3d166a2cec3808f62a4970f64292851f0f4a11543008ceaa2cf01241dc4cdf8a4a148c2be924b17fa0ff466f8cbb0092459c1dc4cdfa4962ff41088c4b00ba0e5c0f583fd0a4a148428f88b50efe1e047a587ad0f4a115c0708c1f007e337c012807f0122104c6634cdf8a42148c07c810919be11dc22f524b87de00ec292851f116a1dfc3c0870b0f4a115c06f807324931494291804700a60ee465d523b8a4a147c91d52478c361192142c61b0509105e2d68416a48b1bd41db464f83b6193a8e1d1c31676112459a50598ba641625fdc09b17f50f4e02e83d2a4870af41558dbc924325e4033892087a7165c1e9524180d601a447f523f8cba12aa312c6290c4a1b9291ec6590dca18a4256523b916a1e9c22a521d8392072c48152139352019c49b47a78f4e1e0a30fc61f0c3a1b927e6c1290256034a064c0c91f99179e2f381f9103547ae2ea91eaa41b17842258608902f075c40b51ed87823c4c8e9c1bf087946b60eb8067102f205c074519d878210328cdc3c121c11d4e2cf86ef01863e6c3a988bca3170084212518186ee0c9c65051558b261b92395d1010e55452e2c08f44a1ff07ac13350e38f9e0bca1e8c05707a143360eb83828e572c1c1a78ade82431cac0904ebb9d763bca847c44b21fd402e0d981b9016e42ac8ef812b0195400602183ac9f231b6436786129d63051c8648f610e624552757c3291ed938662c085dc93a30e5c4e84a5986a6296252aca5523a5098e1318f0a9aeb126c84b4b1f9d1a0fd475343dba33a2c7c74983db1d390aee2b982ba900b00b440245bd8b7a35d2657c19124392d4e33d918a968f0c1c7c84b2b8056402a148c68105212c4633d919a943f19848c047318b2e2caa092c0fd024917ee228908e85cf0de417340cd819a4832257c0532295033e5888b4716ba12bc5a940cd819a01c42fd80cf0e621e2a067c6d90da617ec35a86410e62033c139824504d607b42de8a1f080a27462c7856691c7238c4e88b1291c70c5c18d899c8bf7033403886d30b6617642ed85fb0c821e2c878826b080a287c49a858f11b647b22fdc5d9019a238c2d9807100de1b6436986b701e203bc07a826b047e0b241668a1f20023174202858f0bf610c404e818723592d4675382131c292d2e65783a293af38641098eb093a30c544e148e384e6238a4e3c015003601e24d8c9b113ae2efa4d8c9b113a1238e36c86d3138e1ad4160826f11c6033436e9149064e44ec03c8eaf016a463c13591d104892d1e58884c516a12c465a58b4f09722d1a471c9c711c617e450f80cd219a03c40f6824491c7033403789c7236213bc17a86d90da61b74878826f1d5e1ad48718327028e238c9094ae384421d2c3ba4a3b96222b8c1a88a3aa03338a41098ed4938f033480c85f91e161b4c87885f50bb6271c13786dd0b660c9c4c291c1a3823d828ebd0330985406636990f120313b668eb8ed907d23b828ebc3f507ba3bda80cc9c7019a406413791cf064d3c6e8eb8f1b08822daa865c017003a01e280cc0532195277e1ee83f507de3bda4e3c26f2031238e4ef8f3311c6111c5ce84d3138d) (ReplayFast.packedGroup 6 0x2eee4e48bb29763148c28f840d175f0f045d9458787b21494291840321c232dc66b8cbb0f5e1e341b783bd0b0e41346234ba7876600241208ba3a05a124c61847ab8f16010c24587ab09ba124c23c8c2c82d305a40124ba1891e122c23c8ca509ba328a5ccc5250a3e2e6c4e58b7d899a2e9a5b3cfdd086e10f420d81bf247e159a5aec3e307de326a3d4c3fd07de2fb23d1c6d9086241f425444ed8a3e43b2219c1b9086613b2236c51f0f5214842368523178a14945d089c90a42147c3d18bb09393129c25281bf0dba10f24a8c1dd1f751a7e34f8380929342741c047e3a316159a3d4c0090766230c3d48bd907820eac3418bba88db14842918b7d0a42149423683b3175e1ea41e08b668f53149429087a9036206cc25586dd087a2e645d184cd13911ea67ac86d10da61bf425591d30f511a0e12087e288db2ebc4a883b30a4211b43418f931292146429a49498a420ecc5d7895108da25243418f59036a00245ae8bd98a4a14845b34b5d8736148428e85ed0c4a10f423584a1079223445ae4bbb8a422d244a7cb59099a26ba4a4cb39127a11445c4446d8a3a43c40f286d30daa1bf429b90e70f5214642368471087610f42ae84a31e5207123f1c3ef19511a0e38086fd0fc625243418451129d1a0e3418b4892a30ecc29081b31eb21c0437e87e30f5203444a484511776253e5ec863117b51ea629285210f522e624a4c949129e18c44a84be1891e32a25d8cb5513ca132c5dc4baf8a3e14845c34ba5837e12b25cec72920552d4e37e8b528f53149429087a896a7142c8f38b5296bb3e8c3724683929211445dd467f8cfe1a0c2b34b5b8bda3cfa58dc0d10879230e290852316f92006291851f16fd1fb65b88b850c622e0a183c3071eda2b2a3f1cb4916b618c45ac47dd802e008c09747c9802646fa3e0d20f11851ee628f8b748f532e8c3188ba48f270954398456d84d61cc2120c3b3048218042b685250a3e0fec33284550f4a1ea43f487e31f1616921cfc7c70a0d0906120839f0012115e01e878a873f09041cf8c5d04820e7c22b87930f72412a3ddc66517391ee61d986c50a420684291851f0f722dfc5b88b7d1f7a1eac586850d0a1628d45c2835f20cd1ee629285210a3e0f045b48b6516ce1eac28587b196de18c45b647ab892630ba3c9c3b30a4a148c825848b16e246745b246338b6e159a22bc009081a0eaa1cfc24107f600241d985230a3e40b461a86650926135c3dc870b187232e422b83aa84830fec12083b30ada0e7a20fc03108261e541d143a98f4e0e8a120c3fb195a09041218c0907660ea464d8c390f261d246478419805e10621d4c24318120ecc11f8c8f18a618cc64a8c290e7e1d1c7a587c107220ea464e848b08f216dc6528ca30212137423683c1083d0e462928521011216c41c847a38a4a1484291851f178a0f045d047978dfa43c2120c241043a2fb2120c3b307f618cc1208c288c67124c1d487b90f761c2c4008c39043644fc64d8c7d0426319a120c21318e63102004c24100120fec1fe8bf707b242da282c5250a3e104422a80478f4a1e5a004c2410b020ecc00486330cca011c282809f0a4a069436187a30e023ef430985351f261b642f684ef0d6a2ebc5248b1b0d26060a3d1c3b30012199428f8bcd16ba0ecc12080090c6619942c085250a3e1e8c2018ba70bda3dc430981bf21f11e8e292851f081a0f045b4463380120ecc33282410a0a18045c945058b02011c02086330f721c2c61c8cb9043a2fe407885048d23006c09746338752122c23c849319c6336c6578c348753148c28f8c0c808f16042a785690752011c30086330a42147c3488b3b0a1a2ce2348cc1b02e6338c34885210a3e1d1c3e487a28d23086c7c08c89053e0af41558c3518ee041c14c82db04263122319c0470c02160460d8633197230e43c987490d211e8e24585068c671604023860108ad011e2c085690a4a147c31984550f461c2c61c80471972115e201821d17f1011e02384568d23325464c46338b021516292851f24990ea62c08569075218cc01e85448c67306c30083ad08af115c2a2c21d17c1115e2018c0b0b1230e4332870b0fb90ea62c08569008e149428f83a90e7e1d1c38587a91872115c65c80df01c22fe4284c03d0a0b100c83a43a98ad2011c2c085691f020a7c15e82ab186a151463b40478a4a147c30084550f561e943d487490fd21f8c81585cb0b9a150c31985a4801309041d98047182e14246708581001233a42828043075230c424c8b368a0b1ec466b86910a42147c3f687470f92122c28247eda05614c414f8f3b186114262c0800919d214248158531053e0aac6188c750a8b010c3cd4509805e160467485690a4a147c39f87470e861ca438587ad0f521fac660845701c22fdc01e83ad0b0233a42b485250a42148c2018cb706de0ee42a185450016173c232868b2262335a004c02f19d2149429181730a121cfc3a3870b0e3a02a4561800917ee0ee401e8cb70f8b100c1d64509805e40bc64b40478482160467485690766011c0b987c50a1233823e2c5210a3e2ec464b8693171614345c845098a42147c34885090f8e1fb411e85cf0b5e3182023c24100821604674854b07661494290804700fe024466085ad07223d2c3f38fc5192d011e67485250a4602ec13580f1192e2fdc7e382110e7e)))) (q (q (ReplayFast.packedGroup 6 0x1d416b88e10a3e2cea0d4c0750da20b5c8d388e104ee06a425f86d30a3e1eac18387c10ace106c79f80d10c650c1e03a84bf00121bec32242d7900209de0d480750e0a1bf438080090c5e1b140d086c30a4609dc16b8b81161a2e1418384ef0a1a28d41af83170d390c1e004862f0d8a06843618523217e26ec51a831906be1a0c62891d485af10cc13bc009097e01d437e81a90c8a1e8c47087050c5e1b140d281a10d860b5c85f827685af1e8c004862f0d8a06940d086c30a1a09de5128afb168226a42188b36835301d413b86fd097e0024322807504ee1c140d483990a42148c3d184a10e0a23844d78319160109de28f8521073206a413b8317165109de28f852100ea0e640d482770b3a2d5213bc5210a3e148c5e282f50da61b441e087b113ca18b418341a980ea1484291851f08da2f140d488e116a906a6236839900ea148428f82d703522f5c37f86fb16521a0c5e941a98732161c40a877b10161d7c23680750d9e14840d081a90a3e1674594827723a9167603a85210a3e1c0c5e9845104de253216bc3990b0e20443fb846d00ea002431786cb0d8a14840d081a90d86147c16b859d17a50b5e37d870317ae0b5c5944587801218bc36486c307f619b216bc6cf1016203440a875f10061dec34d8277a20a0d7c1a98ab514a22bbc79191b504ee0b5c565446d8732148c03a87010a4211b45e38705164a1a0c00488bf0afe167c674446d80ea1c04290858708da23845ab458780ea1c141cc84bf00121484470846d160222fc2c1857f0d06161c5a44683801218bc36481a10d86180434148bf80ea1bf425f8645001111b603a86fd097e22fc0044399873211b425f80750012148437e88e116b222fe3d186448f73079429b44bf8f7212fc461469d8d3a1dcc8ea47b9917e01d436780090c421ee427481b70da2148c28f84a916fd22fe03a86cf001218843dc84e90fdb06bc29b47b9897e200403a80090d5a1c1425f850d179e148c3f68b84897f01d400486210da61b443d883c10c3a31b459b80090c3a31b425f47b1974a10f23d1c0090b0631b203ac7a300ea1ee23d4c57f0bb91e8e3d18f59036206cc36087a900ea2cda3d4c00907b2187463647a380ea2f3a250cb250632276a03ac4a100ea148c28e473585ea3f522b4c31d1fa9147626689ba89db05bc3438348894301d4219c523170510c61af8430873314842918bc880eb01d40d9839908663d64236c5210a3e2f52219c3990a42147c21984cd13c9115e2028457081910ce03a83c983663d621ccc07503663d6403a81c30a3a00242b4861f0a3e0f24219843707321284469846d16cd128603a856907921284219843708361974004851f09da160c2024683870a139e53b866c894315a403a83c9139210ce36b84a108650f2606881c3037e147437284e7072e0f241e080090a3e234c33f857f0c2618ce8228b3a89cf12b427384368ad31b7403a81bf086a12aa282c5530aca1912218c5030e6a40ea120c187025d01d600485210a3e090431986dd00ea18844e484a9078206c47ac8b550996279203ac6dd234e17c4004919307820f2c21880750b063d1400b89d080eb17b4004852100ea3f742bf858718da15a42828b568c670904004843d078218746368521129d01d6290851f002e230447787a921e201d230ec5830755161e656849108ee30d47fd8cda87670e642bf863284830ecc79f843d078211b41d5843d07960f241e08f3f08360e64004851d0a3e13b4120856713ba18740e084a88483147c00b824111a622fc87a80750f5113b61cc862109ba159c29a88d288db00242c1857f0c2611b42768ca907f618042a2cb61136513b600485830afe11b428f83ef0a8a2cec300853509ba11dc66b446d995a11dc2448cdb09ba338a1d9c0090a3e11b41d9858309da1374218853516ba101459d45058c0232a21d9c00908da188436e91a70be217d41d9856689db00242c184ed0ad2327465483fb0c0214122b4c3ef0ad210446608601247515a67a5877f116913b6004857f0b0615a46618cad19d20fc42488489083e30d46718caf183511b636e87a313910ece28f83b303623d6446943b38bda1b7428f8f130483234c46a88bf21e2114441c400987660024120846d17462f82236c7b109da1a0c7ac81b5036606c423685870012147446688cb0f56277436e8fdd08ce12a24eec67f0dca3cfc32c841b0acd1ec62928b6509da1a0c23685350a161ec2341c6830a4a2d9427686830dfa1ec61d985250f611a0e2c3800911c20eac2c3868311c31b4c36891ec8f57155c2ad83c916cd1a0e004846d076609042c386d30f561a0c59b47ab8f5610dc1e083ab17c1161e291858717051fb60d281a10a462c3451a89bb06be207484e903a8b0f13b42368009076614942918587179e18c43f685351eb2142c0d98b9f0f563cfa3f6c3b3179e18c427685230dfa2e123d5c7ab1741161e276846d0766148c36985350a161fb2276cb990a46147c2768587078227745e684cd11c1161e5cc83b308da161c4708ba109da10dc21c86dd037e3c4c40048e1973213b4291851f175e23845cc85230a3e2eea470cb9908da0024291851f073623845cc84ed0a46147c5d74587973213b423680090a46147c5d38587175e0e54291851f11c32ecc23388e116cd161e5cc84ed04822e9c1d985871761) (q (ReplayFast.packedGroup 6 0x1a8635186bf0d412e9618e8f9696b31b5c3688b5906912e8e2fc808c9743076c22385e111b92e7e0c88091209d01de01e8076973b1bb4610837e93a70d7451f48f7891e11e477344758916122423a8eea91d70d6454b48e583de07b4343834c81d705dc07548dd8dee308a1f0c3e11a920fb476043e187c20f7c6a948c78f6a064a462cdd10c02374a435c1d910cb114c7ba485d9a720f7c6a1485b83623e7a429c6d90d6d0a1e33e86fd0a22436c0f081630d6e0a1c0cb47d18dfa14e234cc1d313a5158e121819a8abf0a241634559868a0d1c0d786cf1f3d154634c87d0833f17840cf44d18b3e3d3a1cdc3fb1db50e5e1118244872b0e5442d88e4872b15441cd84d10ab20e5446284d3118d0e561cb8395080915661ca8397080a214a268c55909a2135447b455990ca133c435455191ba158c2a8855f0ab22174475485b898212cc42d485d899a2172472c8e5096a21aa4f8d14721990e6e8d386d1072e0e6c4f884a6830307340ad8180837b06f43724b99858a04ca5c2c16306892a2615781fc942b2a2450a4b8388a6085a5c0cf8507492dfe0e9831513a52df636b86b486d7111c7ef40e786d6039a5b7c6ef018a112c2f0859f1f7d2d9e171820a96c308746c44b5d9e723f2a5acc1af1f3d2d5e68d8697242d2ae60ef838a95270a24164443f81b610fa544c35f13b528564ed8a1515112a1e15c80e68c9f2a1c5498ab906a6193a5aac6af0d521b9254eca9d09aa133c4c04a9d953a134c4bc47a78f4e11625a3c289065108de0b5823682ab05543ba4b318b6616d43724af7878a296633091c094232cc452c8a1106be2bda52cc35114b12ca60c890be964b27dc089c1131ec12c36310847096132c246eb848f1bbd2c2624884931d852b6e1b08ada960319841924a5d8dfe2972577cde909163792565c03107452ad66f384931de529de1968e0894d73f041634a51806a0e8a520c0b10f91049623d8124845f0cb45f8822e940f1ac43d449cd889227324fbc6612331279626e862c8f430f0458d46258c4a11c23c8cc4b0f2119362c1864c885b188420bc4dd08e10dae15582b9057a36ea073c0e705520adc73640e79bbe0a9c6e240a1818a07341b5852513a630cc3bc91130eee1fdc3bc87a10e4a1bdc0eb920d0bc203142b5842d01ce16b405085cf1e82105a39bc13b0e6e2d1a4f1c351207127762a6917093b727dc50a8a23140d276689282a71e921cfc81549d18a5641fa4d7d07b0539118e2a785dc833f112c81b40fd84b63e82075c0fd180e0adc2a0846281cb03940cf80ea929f31544db41838dda056c27d8182929b031484748c18cb60bc4179828d06511d8e34091ae849f178c0fc8763049d22fe2a590248fab114c3ea8fca90b305942878f9d048606623b1c76305a920360fc80c30bc6206c83080e88faf15dc3eb43199aba373a186c85910aa0092110c59f04410c2e186830b13850c36186831912f50a1608082848f571b7478582f08e1316dc2124703886607847ac86d10e12147436a8527101a1eac05b87028f57469c25484ab00a61eac08891c72125203645f80b7086642fc0f08f590da21c2428e880d0daa3ef429381871ef6253425488c10aca3fea4a6c1bf028e42bc14f8079064e20641ec8d8d212e11dc2478d93221e365a460d1a70952071408480ca917f07847ac86d50a4e230414f894f129a07847ac86d10a3a1c2436a8527016e469c12290ab200607b407781b7234622fc254494f81de42ba4a6d03303c202dc2198f590da21c2428e91a70daa1b4c87a87a3129e014c4a68c15135d27269218e73055237a24d9c3f108b526be84980b701de08fc04e8fac929f12ac58d91a3036e06fc60a823f0139253628e870903c23d644708078919b15f42b88e92918310cc0f08f590da21c2428e880d21ea40cc466917b118223be2be857b0ae23bca460d03321ea23343d181e11eb21b44384851d234e1b5406f81730a4e200403f88c0919b00bc21981e11eb21b44384851d101a037c0b9922103ea1d1c461c71d014d230679b91a3095203bc45fc0532126128c0e244cb8996205626489c2901b42dc3c584030a9e464a401c0311f91200601781f52246028a22dcc79014d0ea601883a908b51f5e0178b9c8f831f0425984cd13c51f065db84c113b114763de851d170612d44e1451d896614723dec9b90f632dc42608b788f5703bc0e247a38ac2154c2ee477b83da43fa384c1e10166004c7ac86d308661c2421d842517f616dc122470983c210cc7ac86d1016601c401d87090ef60054813855708e21c0c254477b8e0612aa384c07109611c0e0db81928d9343243988a1e8d8b0de438085ef0dc91a7684981928d3700b40bb80a88d07074c0eb89068c6728cc5bd850116e917de84391288b3b0214384458780321ef225fd0c30fad12862c091348177010405d446d83be065a1d9c1e10a750e660b281e10a1a065a183c3790bee1b920d2c1dd016e066203ac4310b0614dc0d7913d07310026004807517b100261838fbd00ea002431786c50a4a06940d086c308620ecc03a8525060e10cc4af8a49099a2902219c50d217d10c637e850b0a690ece5848b6f136e10c45b2439989d21b3c29a43078a3e149403a89cb0a4a147c5be8b9a82d305b40b442d780722ff213bca6b0a0d06a633f83b309d501d60d487a304ee) (ReplayFast.packedGroup 6 0x1cdc43342818502094c13781ed175d0a0637a813d0bc62114129837b018e17147ef827f10ee05f44324253916e031c43b835109b5092e139822783da03242ec8bae8307060c125822704e2205c44c424b8306031c0f781ed01924034457887f113e22e41aa82531125089e0c180c703de07b4064900d044e092c45888a111760d5444a8253863a1c52125c183116e089c06381ef03da0324806826f0496228c269884c849700740f5801700e6092c41b83551a260c74419424b88a607ac852422783de07ac43889f7108e220c260887a830714140f680c9018e07bc80683510305031e40b889b09b6234c422851f09ee0324345813d06e207bc0f582270976381c19a828104f2031c2f185e50496094c8188779035a04ec43385d91c5215dc2e787410fe2001c8884253803a005c12988bb04de2392129c1eb01921a2c13885d91056218471440c783de07ac25d8e0709ee0cdc19a813d11a6211428f8371018e195c129875705a606b4406813b04e22142169c7570eaa06b416986cc8caf04f4061827f916e09bc41c40c783de07ac25d8e0704fe0a0427b8337027a089411388d30a3e0dc437c903110da1dc406180c70e76195c43c8e290aee0324345882d0e8121e60f582431b0600bc4168c2690db40c47d4825290c315dc3a0484583b607640e7887504de20c2406c6f10dea23e23eec78b1c411c3e3f5870e8e2b03240f787dd058d13de27b82710e291e8e33d8fd08e2b13dc0f6801d002e09bc38a88f300e61dbc47a859f1a551c5627b81ef03da0324806826f0f4622c441b84530e291e8e00e801700e607ac0f6876f1a1e349410988868edf07ac0f691e88e2b00740f581ed002e380410880731a5113de45b84db09ee0d4443b4505902e21c227bc1ed03d637fc1098e5089b707bc0f680c9201a22a225dc1f90279085e0048c9082df2c1445c81d510a1032610b88b7019212ec10b813d048e09d40f685530ac2177412280b7110a05ba25dc0c904e60c0446c835311510dfe0f590b08307205c44b416f83d607b45db87a3048a055e0789216819323640f781ed068a058c43b821701920d7c45b40c9842e04f40ab81f90191055e0f781ed068a058c1a3866f097605bc44c889d10e2073427d81830ca2419a064c217065605bc0f781ed068a058c0f58dff02ae04f4282887510fa1bb417e837f0ef21dc43b78fa7019213dc38a84da89ef13dc43c450582de141428184fb11bd14160f58e2502de07bc0f6834502c6146210bc26f042d12ee0f781eb03da0d1c1a286d72319085e09e81ef03d614144738271042e211447d81d908a621b403384bb101a23b44fb88a4842f09c428288e7042e23e42698866842f17bc28288e7042e182642184d3105d085e09e86eb03d6076422982171f961c8c87984ef0c12027c5ab8f748c1304f406185e303da09142e286090ff61c948508861108e1a360ef90908ca31714655450591b20c0444882710ca215a4282813d06e207ac3468841105e210c41a85e30dd2167c0fc865514f6390462390c68d1b04f41b881eb0186019c4338869109a178c374859f03f2195445e8e41188e1d5434686cc8ca322442b285530c8e2a1c033884b03de008c00b8650950f07bc0f6883306ae0d8441b8b851061224600e801700e609c4448813d03de07ac43388690b3e347469881f9054e21342b4884a9123007400b80731faa15940f780230aa607ac54383250c8e27dc3288aab09822242543c2710ad22a1c5b04bb78aa615840f685dd175f478c1224b618a0a35ca543c13d03de07ac0f68baf150e221c5b088a103f234441968d0e96c3167c46b488783de07b44434a87827a07ac45888b3112e167c8de48e7907e218c033827111ea007400b88f300e6218c0f5813d03de167c2608d1d11ce07e44fb889e91cb01cc42448db8b3e182a424c1eb242d205e0f781eb13ee236a180c01d03d6005c472413d909209b440b813d10920c04464c8d31192111c46a4817909209ac54340c5818a205a543c01d03d6005c03990a48ffb38741098eb48c0b18143fe8c2486d7076c1b548dd83a60c5446e48cf862e167c46e477b96c233ca373c1bf04cd19460998a868bdf007400b8072833f075c0cf434d86a6433209ec84904d620e442481eb03da04f48f1834d11aa17bc13381b30a750d3643b834d11b2212418088c9089617840e581ed04d22e9c45b88a906a240dc2e28244869b212418088c90896031413488b7103a1de439290a110a904f641c83011192078409e851111b214ec46a844b0dd2215418088c9018a09a445b8315235904f609e906911a90c0606d85f90ef504f641c81ef00460074010856103d607b400b8423119214942f080c5060227dc467813d0ef6438c36c8139036e47e41a6830d11a222a40e888d706da19d40ae86ef23e904f60f781eb13ee233c011801d004207b400b81b9037e0bcc32886d723f20d3446b830d11a222a4377813d03a20db433a815d0e790c0646485e10a4a078441c81ef03d607b444d8bb704ce06e429c903303ce1b9c36788d911ae22dc1a6865503ae0c041c2910311512ede3698fec9763084c6cc4baf83de07b45c248e580e6485a444c1ef1cd5221e695832d1a611f7655c87dc9093212444484cd110d05be0b788e4974f07bc0f6900c974317cc13346bf8de6205a351c59f1741))) (q (q (ReplayFast.packedGroup 6 0x19d62b281948cb303640124657872a08e44fa832e8c1302e405883308bdf1cc478c83d28bd7129486486590531179633d86b48b1f163c8aa4395872a47aa0d4c39503510b5e1ca82d68b9f0e5433f4169872a05a22b3c3950d3915961ca90928ac30e54805455b872a3f32282c39520b913de1ca905889b70e542f544bb872a3f72065c395019511ce1ca8fe487270e5485e437f872a415a1a6c3950d790cde1ca8fa286670e5479a4331872a3cda012c39500490cbe1ca8566861b0d7c40487730d410c065588aaa85b318a426f847285ab0fc45654285a3d2486a140c9f7064d09fe1098e4a84f336041098d94837b06ec0de42538dda0d32127c3170d45092e24588f6844f0dec50a4225a0f2470a0fdc1db0d0502ee04880ba835b149c3624009801230aa0d2c009193d06060048bee82df0024667415f8012332a0aec009188505660048c80827b002460741358012334207fc0091979034e0048cc88193002466940a3801232ca047c395048e04f406940638bea46aa011c34f144500860af91de803b008426d801d0192008c37d808f0bb23e74139827103da091404f88d10cea057428f85fd0d1604f41b88839116e20b406181d920621de43b88725035a1da40718f8d06760194031837f01fe089438785cc80470324047813502de2c4405b818101be136c00e8173027a15940f7802303d607b400b81591bfe381c6c18225005e028c38c875b034a27dc2398e231c4e0a1410d82a9055638346d48b991c5506960c0889a82b304f40fd808f026a02dc0f682450b8a03240b78b110302056406f84db003a05cc2b281ef004607ac1078213034a27dc23988891d9e39446cc839302020894017916c834b04f444c88a10bc618120c0c4db027a0604112813501be0074047817303de154c0f58017016e07e47038d8304f220042be87dc8303007409e81eb03da07e46ff415984de04d6180801d83020564047801d016e03240f682450b8a09cc13780df03de403409e88a904fe23541a785e323b204d44474181803a05bc06481ed011e09cc13781ef201a40cc45b88a9069e223c06688c902eb034479f416f872a032404785650aa615842ad8f290fc6143c0d24159811e0074064826f206605ba09ac08f019207bc0f582f505921ac440c8f2d05d5007600e88b7026a0c5418b8868826b136c41c813d00423e3c3ba87710ec23e9c09a852f102e226a09ac0c303f2093440d832d0d8e0b52010c13511a5007613884db0192023c16c8ab905ea1bfc0ef8859003a005c0108ba500e605640c08835109a05d44514181827a178c1b881f9030220f441788430a4219d48974181827a07e42f1881b0eaa235c09e85e306e21bbc32a824b03020cbc3664159803a005c039813d06e221044788867114223e4061852102ba074439b832d050100860f781eb02b2008411388a113ee23a447c84c110cd089e09e81ef003a07ac00b824e8043056409e81ef003a07ac00b8021044e20d4127c27903f2382410e80731a21089e0f781eb13ee20ec42184c1105d008646b801d002e01cc0ba8023003a008400b830c830319541138181049704f40048752844f04f4199824e83031954377813d0bc60dc43ed87670eb2069a0acc24b1065055e37a886a826b023c81980c8818f084c6ed408f8192031c3cb830103de07b4064900d011e21cc09a886f069e21d413782710bde20c4440884702ea220a09ac0c7026a1e5c0644135827a091c09a822704e904d6047883103de07b4064900d10e6031c09e81eb0ad217bc4388331108d023e06381ef03da0324806813d03d604d4047883702ae21040ac85ef10920d544198569106a210c0fc859f14ee380a0acc13d011e094c0abc227011f031c0f2826f01921bf429381ef03da40342a9802103d6060404f815702b2033412180ed01e20cd48028d1324123c5c6b986a7058a023c0e286e505ca0c9a0abc1eb02ad0606139826f018e03240f781ed201a07ac00b8245066e13bc285901d0d6222dc46a88a911a2232c4f183510ef238d471587330936060219bc1e50fa2032209ac13501be0c0219ac6fd20dd04d606f822701be04d416cc13d04a7091c13a415982b2229c1ad888a82b30d441aa888c826b0564138813506aa092e44a80df003a005c039884b155605d60338252826b03240f781ed201a05640f58135112e27dc456884f098222ca09ac0c903de07b4806888b027a008c0f5801703f222ac09a811f054e36920acc0c71faa0bd40e5813d0186037c0f781ed019240341b8801d03d6005c2b4807302b2225c459884f0caa07e4033813b05b22f943b28725035a05d4071415981be007400b80c700e615a40e5813d03de07ac0ac824b114621a4198c1f900ce0a041968d108497037c00e8017018e01cc2b4824b109a09c403388a104a7167c443424b81be092c196825285a7002462c4281827a07ac0f681f900ce343a129c01d002e01cc09e81eb03da1dbc0fc8d0e849704f40f781eb049609c40fc88670b3e3822125c13d01860dc40f787370307002463840c783de07b4064900d027a0dc40f584f7018e060c129826f049622bc43f883f06620cb40e581f9018630ec47a873710c5092e129826f04960a0422986088497211428f825304de092c0c180c709ee07bc0f680c9201a04f41b888b110820cc419680c311f2) (ReplayFast.packedGroup 6 0x28ea56dd22514e63caa54eca9d056e0a9c6e04a9d9cd60aa46ed4a878362064a23fc3f308fd1dce2b587728ecf0adc3b34567803a159a44ec1c111392a0e2bb85b894fb188c7ad48458dfe21121d0c03707411a26315868894f713742a68425003e153c238480183ee200253bc5950dc927c60e589f08143112c050436b8bc20daa539caf7219123e62b788f881d700cc0754a3786e64602511c6611d61287650e844916da134c4db4a1d9206134c4a14a159eda080c8d24a0f856e0ae46ea48a1891222824ffcb7516ca112449d448d891a2bba452cbab1831228624788a09123229487e42ef85de07ac1754481890222447754505a36614124fac3eb1d1112f608781c4870312f45df425184a20e02065c01d0195278e4f189f515220d5456a49f593fe0d6c54249e3943a27fc507469f839a1bb434f49df8de61f722f2c6bb0bca1452475c8eb14f9008e0118ada93a30d4456f41d583aa267224dcffd0936404c23e45518a5e15424d9c9fb15160d7c55046eb901a18922a8c63309fa13fc51f43b78dd615441db488f911e1b924d7d1870529266e02c8fa0932b1a4c6b74973815a02cc012489b82ca226a4b7c1cd0709259e398840892af19ec3724955825204ac012489b837606f40b1889a9293418c6a4490782da23ee10d82191aa523e601889b291db23b410d820f1c4d23de1098e1c8edf00bc3b745c98b9207d2400c2a110011dae4fb87310ed523d627185128d471a8c4fb48f391720c9a478c1e501ed23b670682131d0523a600e8199033600ec2b248e79aa2087476848e5836e0274199416b836e05ac31582f291bf0b2c237c46f10511a261a0810f053905b669a821d1d05059e1a5816710b60d1a0b5c16d02d61a2246cc377066600940e2810f05e5235e16582dd038905a60b4884c91ab0a7416347158596408414e44f98e2a2e1c5ba84f91471234e20691ce9117187c322439b9db2277c1f1839a906720cc91f832e8f8b00f43e2465d8cba222a468ce0f04263a4a465c3750389232637d86130db2488a45ed20b117a0ffc1f98e9291831b4460848bd9a6e0fc46a148bb98022de245cc2f1168e0bca45bc7e3235122ce199832691632ec46c144278a96155c3224099813205a421347a78f4e3f222d8c2c5224102262d88089085632d463144598d923caa023c42b082a011c22c48af812e0092456c9f707a64322455c207040a152c8b148a98df2259a453c61f10560b2a452c2b1056637ba177c88305dd228e44182f2914312346fb411382263db244fc6df038212aa44ec10b10b51a1e343912c913720f4344489980b208120cac1dd0329225e44186e491130de437286611111082e400820a912b0b8c372489383d20c9c17081c48bd71f642f54891892e11f224dc47d09363ff208ac11500491a062da8681065d223e4e8865d065d22362a7846a91170f142cc488986f2163c7da48878cca3652280cbbf17861404526448d8922124c2468eee910b34f475383ed1d35220e32f865b065d22067ec86e490ff21fc33586691dad21ce4408d5310e6353a440c8811d8e0f9c7654881910221ce1f283ff1a950f861f088731d7122061f68ec490ff3a1c3328e8290fb16545b342e983ee0a8441582e9107a0cba43dc20b0aca0ccc0e24879837206cc0cb4877831e06240e248758e2e0ca2439cec707f2352a438ce87057a371a42fc85f1d9921be460832690db0b6c8a9486b81e603b40e248699fce45a2433ca9d155513a60b484e890cb0cc4253477d805e2a0a26bc77d09ad218e8b4859d0e31218681591591ebd217e15e8dd890b720ac14c4441888611045ef4859888629122e7cae3070913ae2e784ea86870d0c11d4851810e1d82427c1670049213604c84248e4740d4391484b975618b2366c2890d992126047826680b3016402a81c4908f06e47d88f290be210f225fc447120d11fe01584be855b0ab47a8447d908e11f46fa84951bc511f623e847f1bd1211e5818df6908b19f435b4843812e0712420c1df20411a0e15e8d748a4f149c341483f8a4e42ea362c5270d89163e293858e8cff149c33f483d8a4e2cc2312c5270c4920ee2938b549073149c85648378a4e26ba183c527060d20d629390ae9067149c91e48318a4e217a045c5270115187e293861e905f149c7ae482d8a4e410a415c52720f5205e2938954901b149c87343938a4e0e4a173c52705cd20262938f7a84cb149c13248018a4e3fca1a6c52706991f8e2938f528dcb149c37241c58a4e07123eec1cd06a2252480a47db807233923e8cfef0c891dce3008f788edf44cc634476782ee20023b2c27304491d86815802f22651d6612a82448eaf0c5c50947538aae192a24fc49f0e1e456c88d430f861e0c244cd470f893e0ef225fc0e1097d18f631e85471f8914ae3878a2e8a4f149c2958f2a897b12f45d944d18ca61bbc268431386162c4c4ce831315191d065c484f116ed1cde7b289bc89f713d45c88b8709f628e227ac4f5147e13cc51b44f589ea14045c547158e2a13fc6f84715946e13c45194605862e167c302470f9796285a37cc99512ae0d4c4ac46cd863a2d648c282ef0d9e216a362c03921751af635e896f09a629ca35ec4c5098e25ca351c73121911a865d5829c8bd717ac0a084a68d3b19c427d8b9c8c171bd4305468380b642a233fc3930329)) (q (ReplayFast.packedGroup 6 0xa6a444ca651c69208625d84368f73407c0cd4551942222242cf848c89cb2a141a98ab6891b154456c835916650f561ea8b0706c2285a0b4c169084f0ddc19343b18552399a131c8210c8245ea12fc8a1091907265a08afb06be28920b4c32903920b04193816900f609ac078914909ca097c12283b10aaa197c213823b22761bf48c7867d04c5097e03d826b219615fc12f857f0c8a155c1d8d04d076113960b484c284bf033412f41c986520c9c0b481c9057e31cc1d8c9f70961072619482cb06520c9c0b482f505ba2f0403d826b01e245240e4803d0762452c2a69084839301ec5e0826b01e245240e4824522ae474411d81750aaa409c57141c980f603bc07a81c5178209cc13589c72292171426190f10f721e5c38186d302e213842728f61105205d45b481c9073618123d4c7a9141a2b4c591460596862d3c5a68aff0bc218121eac35d06b628ba104c20907a9235e1f78f20915f2b541ab8b2e8e5744043958aa0913715fc2ec860f0c22222a444ca110b3e284a440ce6905523762410c57f08e6191412fc5d504bd1ef615c91f282d305a48cb851c8f532bb450644db8bb2136c30946bf807606340c3883e8c2b185435f84b3098226e235fc9a5096a2c8230acb271342133458e45e99b5a084c6f645b3823e04744ae41ad835a2a34172c9fd06be2ab216cc2131c6506b60d68b1506c228620d6c35b13a505ae44d819282d305ac135807101ea03bc0788169064e014c00e82450bd21a8c28e416b82d206b4029827500e600e412282350f8a0c9c194827504aa0b9428e40c5818a2d9449d844b16ed05a60b581ad00a6090c11f82d900e209ac38190f10f721cc436886fd02d107264f98a11141a2bac4dc85e30b3e0724260922d163905a6077801d01ea0c9c46c801f065204bc00e88d90b6616dc0b487a911ad16ce00e88e51042146216cc01d047e090c0b581ad06520c9c3e2805304ea161c80382d90baa1bf42ed8481110614d4239883a8aa3284c51042d9848e0ca414f832707b215442d986bf04ce2e843698ba305b21ea47ac81470c2a06bc57b46bf9066091c194829f064e06e40df80db1f6a2bdc60189f7058218568318615147636ac7798edd1e86395230ace4f1d8516ce0f081931f2606e436982668aa345ec912450194a607d2240c28d23f505ae0b58053090203c407780f500e209ac193801d048a17a45434481835a1f140b588af06520c9c029827500e600e412282351e560b964fb848114e508267ed858e82d7082403880f501de007412181ad115e0ca419387c500a605ac2ea80cd0bb6220c53988d91696007c474825f025e237a12fc6ab0d4a225a0b5c20904d603d4077823f035a22bc19483270f8a014c383816b0b6624d4795416b906601c400e816b0d4618540ba85b7226a1ea40b482cb038a0d143f1839305ca1074440416b85ba042c16f81c5004a20f40b586e48413014c80381ad04ea007411f88af06520c9c3e283d905ea08242ea85db110629cc12f826705b317e456b425f86520c9c0df82f3058211bc4d8420984ea08fc121829f0f8a082413385f908920b62104c70704ea091c2c387c500c202f40dc81b304be036c444819318061b5c28d87bd12ea08242a892370a022c3c35f894a915f0ca4193805319da21f439882db0f26165c1359007048a07ac91287bd23f60e523dec7a90e0e20f22f4c2dd021622bc0e241ad835a1f14136873106520a7c1ec82d9a0c63612104cdeb1df239647a18f02835b273429d81b10e02014c13980730072161c19382d911823e4430981ad041217a445c908485b314ec0d887012166014c139900715be007419483270f8a183c13685d30bae1cc45398883112e0bcc16c82c110521ef24b0ca4b149a13044b049cd86520c9c13689cd05822a1e3518f2a943b06dc54349cd80a609cc80389cd0651237e46f87bc939b1f144e688df1361273613983c112eb22ec50e9233171d17c621c8b1b0be23ee232ec4bf08a627322c2c975155512f614d91b91061126e012810b821612f224cc65d066d1206160858488fb126c23e8499090125d618d8974953737441548e62882f44342ae8416949f2b2431188cb821e042c465829694532aac2d1859f153d16862d08b1093bb281c35889dc818b24ec5bb8b0b16ca1bdc06249ab93562a6c08c8a2892af1bfc4ab44498892293a5c8c44d166d2e3625d8b1a971716bc43444499f5625042248b6a90b33c6c42c4b8995462aa42238aa6970f07748104b699826450c2fa8174921327743d44265860e2ef413249058bc648b225fc909097e2412370c439086e43840d981bf0dc125d6182897496cf240c4e08453137d2d86554892308a62a9a419c54b22fd1836306883294a700dc529489786ee225a5acd0971d26199474b4b57a3263caa5aac5d511062d2e066883a968f1cc4202426390fa098c372450f8a1e066a568cbf505392b362c391a293d327a41818acc94a700bc0198d7e949f24fc5b4844b171928ae515915689db2fec2769156945713b462d4859a4062cea403c807145621645294a1b86be2b42506ca0d149e0d4c50d4a47836a064a48cca47123211245294b31897610f2588cb3f0b3e2cf2582c03116952c0e14482ee95ef0a241a48aef8dae22e20e5c1cb16dd2b8e86484b088c715742314adf802a3fda51dcae50b3e) (ReplayFast.packedGroup 6 0x10f24eacdd7057a3b0a4cfc375052920d641a819283f727540fd899e85af007464682d694ff1bf48024a3f85122bbc1a34927836614e2440caab124e134c47f41fb83f647621abc881056e0a9c6df41cb80ce072a1aac35506ad286e5518aa91246067c5464a0b95a61a42504c0b1017200924f6c6a50d56190455b499983ee0a844cc49e785b645aa4e7ca7f15160d444fd443985b6039a06cc439086e036490f44eb9fe230742ab84ea934f06e40d98192921b273c48689a7033e27b21a0c2dd05be0d040de81c493a3279c504452b8a56274450d832b06b214aa504c2b9140335dc1088e4093cf0ae44edc21d0426348238ad0971d81089e1098cfe80471c544ed82270045111e5b18b5f088e2d12475cecb043a353a38ac22711d6276a1abca3f06ae282a25fc4bf1396112c4f3435586c20d54573465980421c5206ac0d50cb1278e88a8638869f0d3c5044933a08a3c7459e491196c2278c5008453122224ca56ec7bd18d620ea429c6d310a522964528ac0950f042c41b40cf819e2a1c2078add15c63ef42614ae38afe44f4207832715c33d842584add950e103c06786b10d5614d42614915888e245256bc26f06512b562c9858f060e329a55bc80107292a5e137831e948b232c254483b948a4582067c83b019e0c9241dca97156e033c11f883b09612b4e0c6818703892a5e13480cf065129664fb8a2392ea3d8241dca230c523d82302c2b7057237a2067c0cf070e0e2455b8f59098517be68b82131abd092e60a8c030f861f22114ce2d0422356a067c24b156e08a4543823f019e17bc2618f930d9e2cdc4a98ad5136917be28c8bab0f5226d459b40cf956e033c13a801d04961abc35485d50bb60c9c2f7825d112d033e55b822904962a1c00e823f048620ec7d280cf0b8a20cc28d851911e238f45d591c90f52356430240cf8bb6175435486af019a1e5c44780ce915b0ddc2ed8b549087007441dc1dd0ac203da31bc57b0c6e07d2114cab70452092c543823f04860c9c2f7884310760b2c414862d0866130a421c51b0a322a5c5d58843091a2c22421c327057e22b4258483b95a612c22f7c377003a176c2ea86a90d5e220c5a58275060e2964258422984962adc0fb82a1150e007411f82f5064e489417182e110762b5c08b84ef08c614645d58843144e17bc11488de95af063456b483b83ee0a845a5883b04ba09d256bc1870ab60712241cd09043a120a569c2bf05012ade543840e8ab715842ad827492ff12cc266897e8c5700742ed83370d6d15463158952868307141a088a089330ccc17943818db21262125c381217e0e040f3832904960e04543823f04862adc15f804503ce0c9c23e82db05161bf435b90050db2154255bc23f07022b4c0f3824b150e0c9c55b87a9136a103c59b4ad3868e0d1436791e6818b031449d806713712ade0f3801d047e176c37e86b7200a0cdc36d8274952f38f44e682748aa3212413a447d857e2a5c193424b8702079c125447588ea2b4c2a8848909163bca23acab70aa23c342478eec849711f411f824b08ea2b5c569424b84962adc56bc629091b1be4266848c93a3274458348439ab2210a23ec3810dfa1adc33d8ad70c5a1a5423e4ad787021bf435b85db003a0cdc11f8ad7064d10fe21f827495af1b6c8028274915f099c13a44e589ca22bc1ae834f15e52b565bd8b0b06a62b82569c48909163b0a564d22f09852a467b08f2a89cb13945484629975618b4314424b84963bbc23b8f08956f3b4c2478ebe8c530d1c1a2862923052a862cf8f9a8d1345bc3444a97978248943d4921692eb2a5c3164381950e25d2067c381019d2a5e5d58ac08d13081c44c8689100127f67de81688397248c5548aa3039627f2547c62d21d22b02543c1691f7a131a4fcc46313f21462542d1b9114d29963b6836894bf084c6d24a45857239da48bc919122e112c52248cb8dae1b7436f888e909b16dc42644b791960a621c0c4b7070128ee18e816893f32eac14d443f939a192421f49df9fa605a2425c84b226d11be23780e6935b163c197485f8b3e3ba23dec7bd10bd1c8e4d685ca89073aec8088df30906379a15ac6690cd6368a152ca91152e27e4547872314bd0a8e15182b5054a36ea151cddf054639b2421cafb167e28944ef8adc8127024c42149b38b5e28ea489c191209d243e48791ff12250f561ea89b2945b16bc51649ad9ee60e8a26dc01d0df6136a472c88323c10bb617682eb110606fc2db88e4917706fc4724095812a0712263c8bb135a131c26289c294a73a4c10e8d36949b09b43984a4b94662c2c1a88ae0947715dc65f81f4890f351c68084871a7d284e246831b0df127d616491770599217642e89f51a6d2666094834c84a30d6c12849818aee3de2454caab098a13344c046f98df222a44d3835113311236509848c945f3a843328ea494332704481844b136d2846400899a879f0f4c1e74a0d99ea08746ca49f39c3e11e41088e1693a7418c74943cf943e0f3c868859305e127362fc80db04cd24fe033893e936312a479549a5871606bc7f5469180221a424d0c56f0aea3ad24c7c10b0539074603381d116dd25d620784c28c7f0c144c746398c7e150431c4887910e365a4a5cea7043a34f246fcf610c921294253859522e921761fb885c8d931b241028731040e051491f48a18216))))) (q (q (q (ReplayFast.packedGroup 6 0xa4e047829301b617e478f823f04ce102c795428f8da2232a0b3c0310ea1023e0118ab904e9008e011808f04d208fc121828f053643645b0830108c60c44067869f0712160407385dd23de059c48d431190661124188858109422adc06c83558a12344a188c3110566413413c88ed06aa2eac28b89d709ea05f451c429b851e08fc04780230536160418084630bba47bc1c0869f0712059c48d83fd81ce0a5e5558297154d0e0614d828f18ba22441bbc16115550c0614d8581011e09a41b980230dfe1754252838b03620074177c3811e550a6e14d82ef1066033c147808f04d2262c09683008697167c3ea429b85de118c067828f047e023c134802305662b7c14d855908b20a6214dc4630536039c28d834a86033e8468942ef819e0a3c11f808f04d20dcc01186ff0baa176c1c581af03623fac1bb801d07020acc56f830105de1eac4184301852a0c021c0c6c907010c06073830086ef01f4147c08f06e6008c1bb80cf094a0c741c485811066118c2ee883d0cc60a3c22483c1156d0a3e0118377094a118c047831d019e160434f82cb047e0ff4147446f98ba072a1bbc2cd011e09a462e8ff90567259c68941cb880a103c029900682c30acc8f8408f84ea008c0b0808f059a0c4c11f837708de0f645b08aab06262204315850921c2072a1bbc23f0046058404782cd06260ddc237cf1f052621c44e6840b1e661852205d22f0fb2237a1bbc2cd16c20c4c4a5434b84be2a92174c44921490ace334866b1e0d023e03e802302c20074164810705660a3417485810086023c13a42e980460acc174816105920a241a5868305650d2e28d84750c661ea474042e984ea008c0b082c905660a34083801d06961604021808f88e6023c1bb88330e0e177411f82e917410d2e1a582b286ef176c1ca8473040608fc424434b804605841648289053e0f64341851b08ea1ea410d8714856709d462e802302c23fe4205823f139a112468c42a38d020d2a14bc4c515490a4e2248890841b0ac415782b31bbd043e80d820c80473ef4422831308de1fb40cf80230b0e2b7c11f8275052e091c231829b21d21c240d683768047043c422831308de1fb40cf83d9047e008c0738f6d05462aac70c897f16b1008e23787ed108a09d4123823f021e0c4c0cf801d081e160425085dd23de0ddc0119071035e06e413382930a6d0dde6e38e431d0e3d0c73e42938b0247bc11f837708c620cc174825b0a660a4c450410f908a11bc3f6819f08c620cc0878adf1fea0a6411f8275139a039c555887f0396243a087c84508de1fb40cf8275021e0a5e0738716821f08fc2318299052e043c83885dd0b02121a422c7ed033e0b32151cf57004621fc55582a3233d0a4e14989f88fdb3fe462e840e8dcf21fc555446f9f7a11bc0cf82cd0d0631747fc84878816344a237c19f0dfa007418982750e2e3c7c11f85db0baa2a3c23788cb0dce12a40db81b1037e22747f589ae88df01f44388f1f151e0de42ed861508de1e2c00a803d090e27cc12e882b10b6080c1ca471795561fb48cd8aa50e2e072e0e5897a8fdb25fc55246158c2a0d6c4b04717899a23fa373ca231ed91a0e0cf85db0baa0074441823f23b60e5413a847304061b9c178462b9b9a3aa43418e8c818b1fb406243818c1a0e0449a888e894b12942ea80cf0b0218ac79586a194e6432443686a28c5709a40cf44a5864a067c7de869f094a067c37f862b0aae211418e80cf0b02256416544a5833e0c7434f84a5059608fc42544a5819e16043c5869f05961aa40cf831d0dfe17541b980150a2a08fc134890d0d4220dc3138f2b126a12920cfc161033e090c11f80cf0b0231740cd85110bba0ca44d38717174209d2371c6e3125a24c41a8891c833f067c493d04b019d1fb64bf8aaa89032acc2608986833f0ca4067848102c208fc2c085dd0fda120406785810bba12840b0823f0b8a0bd413a8f1918ba1c5c5d081b30a6e0314277848d033d1fb65d590710a321fb2240c1610dfa08fc0678581205a1e2c16580150902214c35b80d7244a09d447ec92704cd12060b086fd0d52033c2c0902d003a12021fec4a11c32145c23185b514b61a82186c3fb07fa354a0b0c0cf061a412a04ec16101390c3647e8707047e033c2c091ef0bba118c34f895f02ce246c0738b610619246e4978296861b090c48d869f0336257c47e823f0e0e033c2c091ef0bba059c231830c92bf23f438380cf0b02177434f82cb125e0c9a147c95917560a3c3c5847109f200f46f58f031dfa28146b44959a2be0a720b3c5b506ea3d5c4978166861b008c56e830c923723f40678e1908c61c1c250891b12b10c361868aaa92b316d462e823f0486407428d8a6d0a2600540c98a69036a0c947a6883d05c6296248dc8fd019e38642da8c5d0e0e128411f82cb123624be1bb82df1079246e28d8513109629a2486c953237523f6194869f0baa033c2c08adb064d1a7e62e80ce8903090c0b48327081a120456a839480ef014403b430d9d96199476640d99e321cc406c419f91fa2434186819f0ce61a7c589490d921a13345cb419f95d22b6457a819f125d0c362668631061a267247ec91b099a256447e895f033e259248dc91b1442295c0cf8a4889d730740b284ea84c309841024ae7843a3c1a571c95318d52ade00e8463226a20842244a8b81aa) (q (ReplayFast.packedGroup 6 0x1f145ab4233803a3d1c13a87e3038a42541198133066627d20c9c18d206605a407b84490c59058635d8615048a403c2df91e52066269c0c98161041a3cfc25b87bd089205a42434161a3ca16fc30a82450326269c35d900f20663cfc25b816108922e2424381690599064e37f81df04d2025c0c941618c2a3e542df862b048a28740b084568c5b18b413a4457943a40cc22b89b08c5b0954852445788ae12ac4464161a06605843c989b10c5a0b2c824462b8c2a28742df8f95206626c431682cb1555189e6838cfb1ade20146b646158d7606442df8f95003a40cc7958609095218b407382cb052d181622483c10dc117ae11e88ae8b7f1b445be456386524644193425784ae158a2c2cf470d7d158e17d8a5d04e9156e0dd8a468ab302e43c545379276113c5ba45338c0a2752289d033098d14461388328896f1bec309436786d200cc1b381f483a326e45bb8b6516f2074449d412b825601121a0c341096d13d630083f10e45115e22b83aa879313d41e4450984e601ea1e4c3c111c20f2421e44f587821b4c36e917c89d7047483144e5a0c6363474a87d71d1513563cb84c6893f280c72f8e0f1d123a3c1ed849e89a3468c79541db84de05a20eac1d5246a2c3a0eac1db03a910de7988e9108ee3aaa011c437087a06fc01144c5967a24dc2258b34897b176406740dd809a0372252c053219d0b8e171820680b3016443e412983ba0664094812b01950f1e1e38b2506fd12365bc84d51371121e0ee88c688fb160406743ed87da367a065c0cb15a5102e33e86fd0d690d0e1ea8fef06850d3e27d8d1a8687273c205835b069d06f610d82191abd025e04b81bd0b7e0d0a23ac57d1de911ce0f5805d004911c66b6821d1e090a8e00e82a288df152c3a9446384ba225222cc28f0959109e54e87148817477450b43c5841e38c2133ca2704ce27348e64399a19217aa1c0c3c110410d2e4cf885a860f20f44d6410fa2ba043a08ac56502290b461a282d1109d0bbe10392311fb629da131ca411225067e6818131843a376a031c6f900ce1b8a010c063033e09c41c480cf0042203c2c0826906e6090c00e878b22f6004401e86b10d4a066c0f381310c820c1c1ca4131a2f61ac4877864b033a155c3108fa11a3613e409881b720910086010819f80c6067c13184271135098e00e82750652098c193419f80c6067c13685d708ae1cc42e986110bb205a4193840f0d4231741778f931e550bbe194832717820b2c0b4847d091a485a010c2710041059e0b38aca835b29ac1664063835a15fc031823f003a0bbc62e878b058e00543118fc10bb21754352834b070209d4131847304ce0a740dc90d2870326941c588e505390bbe0d6857f05de18442ec860f146e222a177c1ad0afe018c11f801d22f61ac42ea86ab069619041778fd504ea11cc47e42ef8afe45ec32086ab0d4a0bbc79543078b1e115a177c01d065e0a3c1e28a1f060e09d420489a515722b7c7fc88d483f7252c10c821b1ad506b6031846f0599018e031857f003a06b448481fb0baa1aac1c5837304d23f540d882ee83f7018c4ee89090d5614d413a837900c6242435589dd062615fc121823f0b8a0e040cd82970c96188c7f1861f1cba177c48881fa8703203c0e541ad8bb20be2031c0630c221764138846f041a2aac43f83811f2606b21c0c20d052d0dde0219226869b35a410e8f0085af453416b434b83d627b2120c1050481098602a826086470dcc4ab4319816e2e1a188c6f517050c060f5887a85e7148c26842e7974e195a0d4c57f03510a6e50a8a1e852713ac2a78ff0850f12343d4424b9232245c2298919122a245a0a1ccfb043a368204ed0631d19025675783228047213404a87088043090c010869f00462874031819b033e21040ef8373063a0b2c32c913708c6189c28886ff04d22a148fe8f2a8043090c263809d0046018c16482cd03c200847ea801d047e156c13a83790286176c14386fd0a22214c41b4143859a04ac419846313ea254c40b86d922ea212204ec2430046131c03182cd059204ac0f080211faa007411f855b04ea027412585b71e5217e4173409d917602748358024811f155c32d814280c7023c0cf8fbd0046018c047819f03be1a7c12187b8818b07dc150834c811f0a4c062808f15560f6462e8aa90b3e274a149c02300c6118c0478f1f18d620cc00e823f12a61a042c081ca818b023c0318023018a0a4c1348312852708fc231883306263e5c36886cf0b0a2b8c0a140c58046018c231808f1e3e31ac11f89530d9e3e5c189408f841a018c2318023047e090c4d38a1d011e09a4189829303c20e6480190eb0e1211c478c80c511be1f3c254429380c6023c13483130046090c0cd84ef041a2aac2e28b6110fe0a4c27288250c9e0d2c48f4293a1d2144a047c0230486269c106806308c6171404781e11faa0e64801902121d61c242388313154a0c642c091ef1e7e286c5568a8d06a62a02106c20d141e21c2047c02300c6090c13a81df0f71018e01185db011e033c34f878b0022067c37f83730486066c354851103be43ac50e823f211a09a42ed85d5003a0c944418897243e0bcc25e80631e55023e01190330526008c55c831307b2023c62e8b611d1a22a484b408f811e0a4c01190951e3e437c5608a908527008c14985110ac50a4e1498b6106ed) (ReplayFast.packedGroup 6 0x129c7954133a07e41cc823409d848a0554407803b021601cc029807b07b24024796827521c208c463282eb103204cc3e184491cc20272099c155101e3cb40859009048a09d41188c6505d6206401d807300a643848878437093e398485f844882170554796880f007609cc00181dd026601e46378fe900a63194175826f10320f6c59e810b0aca2d42099c1551e5a00ec0018c6f03ba3fa463282eb033206ec407826f103204ca0aac01d030e06340aa85850006271c8a48ca107250556139807b0b0e1afc1bc83750042144c122813f94f208ea099c1391e5a00ec4e3807900f631bc029882d02c60594632910f026610dc14f849e8273000c010410b9d26398c07a8e8281df00c464340a5886a1012043cf7d010e44aa038c21b11a1000e0ed8002808f20ac1a040038802011c03880030f8a084c74e40038006100407880df07b202946ca8e93116a1e2438f80ef047e392a07ac2a720c503be0179168814b084c038c0470006156c20080f101be0f646c08e110f8a08fc0374047800602942ad840101e2037c0238d811c36381411f8e0d1bfa0a9c042876e80df37f40428e1b0ae208da023c55b080203c413c80a50802011c1098e62808f000c11f840104fe156c476808500960e3c2ad840101be0f64196804700de234401890c50a7e21a2037c07101e2000c052855b003a160417685c5080201bc030801d04e609ac13782d101de03d4531896b14c2074c0aa869881eb07e41248abb1312074c916859f157d03be53381f91579000e2ad840100061ff2023c085005a03ec0bb859d17cd000e00187c5014a156c20080f101ea03bc037807107b2011c03fce6304263812023c27916a2037c03f838f008e02140858e1b0c0215ac2c4876f005e026413e8b8a821702141c7804b005e1d84431827b171501fe74e82131c21011e06f807f0542386c6fe860103da011c709809b004a1f8c4068da71c2e0aa423d886080ff037c1098c851c9607b403f829f10722a6a03fcc850ec240ac03f873f004a1c2c406870f1d59000e2ad840101e2000c13c40998b5e3e0c7bc4003880202942ad80f501de01bc03880df07b202640f6810b000601fc0438025027226841d187890e3e029c0e087e3027e2c640bb8518827f03d4077809903da042c03f8025010e07043f1800301be26841d187890e3e029c3c187eb20c61ff409f85cc839f3a841098e128383459463f413f86c2397209cc55b08022342085c0df0952234204cc0df013212a47468e951cbe391474987730fce3d248928e7a8133056413980df000601fc0438083010202146278e491c9637f462683591c8a39342b7858b074623e430084f50f020ea43d385a70b5616a400e870d039e10a404c80250b4a071409f86f102720cc44f0873c814b156c20080f101ea03bc037807101be0f640f780a50f8a16e40e0849b051a01fc012810b180a021462744a993424312146d22104f208de86288d0838316e405287c50ab6100407880f501de01bc03883d9051a08dc36f81c1227212a211bca1f03de042c0128237052a0a7c272428d81e209bc0f7855b01ea03bc03780711e5643c438186d50216009411b830711d90296146855b080201bc03883d90b722d4407780f501e2037c052449b83de459404d849a814b07bc65082790216009403f809b0ffa00bc05287190e3e1c2c3f885bf1c363a746318ea08b7f084c7bf8e128b7308fc146c55b080201bc03883d9051a407446880ef01ea03c406f8ca1021607bc012827900fe00c486188b48acb180447b455b80e209ac826855b0a961e2a2adc26b168d1396272809c8a3323146e6440184de238a146c0f10489023e146808e85c71b5c368880105c50d2e36882df06950d4630b863a860f100428c8351060e267228cc307132d119e2ec892688af09ac0104401947a292c266895c87ef0f2428e43d788a235aa183cae5099a292a0dac7011eb206d40d88f93003a12c42eb85d90ba62914147860d0a32119c26f830686e72d0457d835d20c50d6672b837306b2086c72b4373843a349a1acc1db1c8d0bee51d8ff4846b08d470582131cf10ba60288fe084af008403d423984d205a211ace79046a086c73242359cf20874699805113be0f640b4826f200e01cc073803d20c639ca119c84102d102a6042874f0e361fac54a80a906b216e20e1c1c31aee0fd46b041c387ee100477941938cf2417a0b0c01d0c122872087c0d5207903368eb8021016e033424381dd00e201bc2b340cd804202dc0ee85d90196033c2ea801d021e00ec037823f01de23a42b2908d140e1abc0b080cd059222b46508a8682c3328441a410f804209ac2ec80cb019e0aca065c0cb18ba032c8258021016e46dc24340cb8196043c2c18558821f032c0b0855b03361ab412285830f16004c0e1801d134e187480781930a1e0054586803d00221a9c50e9033081a163c1eb8487065e12a47b082350472230408786052149070e311861f21b609648e841938b063cfc78c84bb23a2188c86d4161901e032e35d8161205a15340218615048a479425b8193037e070c17d90db020e032c12b4193a3ca1aec30a8245201e3cfc25b8161205a152c0218187031a40cc0c9837304de09a44cd883f05d1064e8f286bb0c2a09148078f3f096e3e540b0902d0a9e010c0c3818d0b7e40cc0c9823301ee))) (q (q (ReplayFast.packedGroup 6 0x22286c159043605ba24ac49502fa03ba235c46b1e9a143464645f39ede11aa090c033024207d22f8c26b14e113a6012846909d1105e37984e7082d166684485990705176e2df8b50878b0a848bc407191a201c41e245bf841e086c71b45b9841e086c71f45b3a2760c921edca3707b50e0e51b838280d728dc035459d946e263a2c9ca37232904a651b8128804728dc0114047946e011a2c7ca37116d118e51b846285df28dc177458b946e282a2c2ca3710ed159e51b8a108acb28dc375455b946e229a29fca371125082e51b820a8a5b28dc44c4301946e0c02293ca3710d5146651b852689ef28dc41f44f3946e1b12272ca370b1d135651b867e897328dc31244b5946e20e2254ca371061022e51b808a893f28dc296449b946e20ba24cca3710190e4e51b839288fb28dc404447b946e1b920e2ca3703890826010824483c30974785416d82da22120b5ca37030a25540c585268127103409b405f8562379a02dca37012608ea022ca370bb209cc01085d7003a090c307861108ce095c02d819b134e082445384f708f601142238b5b087a23d42c74045934e28741d581e1008a159c0b5859300bd11ee51b8273003a016c30786110412229c27b8243134e119c2ec8021149a165421e816b03c2111a104c24300b6269c12b84670c22183c1368273004209c423d843d041111ee39883af8652344a02dc25708ce1844307826d048608fc2ec82730042175c2e9827108f60ebc02d82099f26111a02dca37003a2d6c21e87311a260ca419382bf0256220c5c288a313ee126402d841d041111ee1398021098606cc3088f5884af09cc12b446788e609cc010807b04e201a4233447384e600842eb83aa88cf17641398021214a23ac6ad8a4d1ac60dca223c76510b1110e2c391f68883008449341cd839a26721f3c6410c860cba1d4c451088624e208cc173023226e42d9897a8233046408d8aa4833f123c248815482630a9c7c040c79bb6067c03b8dd7007a0ea41098fff1b5101de03b8ddd1bb2376c1f38d7d04fe1e0c3f587731b6e1e243a486010262340c06380512056173410d829f04aa1a2c6e38fa12212152c2ab82db0c8e039a1f3cddb00ee37746ec860107e215d445a87830fd63de411e8db6818f031c6d443a9833e076c6ed821b1b8d01de0cf83a91bae376c10d82131b8e36a40ed802100ed0ea66ec8ddb0ae2090c6be823f1b6e02141f890c501be095a16ac3e70041044e0898472851b12d45e8427b90d209ec431427f8ade0b52096c29f025909462d7834080df03c406f88d116a209e412883f104fe08fc109806e84ff0fc42b7803101be1ff42b287a7075210a4297828c84a303c413c80df04fe08fc128427f919a2d444688e4b010a0fbc862425196a223440788279000609cc06f87fd04fe22d44d48b3d0952418c3c485ff0c060204042826f04d61c7c57d8a6f014e074c128427f84fe2d4221cc6f712dd10de0288c730006401a21ac399114901ae0b48387107d01a6909806900d6240a20bc1cd17c50ffe34985730c79064e2b5819287db000c03943e784e6033a117cf490eb6186411743e58e9a08b21edc2e11131069e7d3875f034d0f4637788da874719945c94383865e0cdc41e86b886f31fcc413437585b629f21b0ca7b0f16004c00a841686b715dc0fa43518aee44443db41258e8a1fcc3a38033057a185c092835080b31b7c02c42eb8dfa0baa1a5c6dd069503f602a80fc86b3175c23e431183b20c421a0c5750e450cc644f860c85db06e42f842eb8cf61aca112c5ed04e60084112416d82da3a741f38d4282db0f941ff8d3881c3038426a802082cf0384010826f11c608fc12180cd00061ed47f5830702d9038623380e105d60a8457d8243047e0bb459f83171c96274c6ca8e93010a0d6c0f9816685db17642d040e186620a8457d8513144a07342ec85c501c209ac8bc85a105d9038612182a1126e45e46c580e100f634d2198c2a115f6176459e86f70a2628940e683830eee1fdc2e285a10c0d0bb657d8b3d120a29ba175c5db07550a86138826f126e171459e89271faa24cc150824309de3f5459d82eb144a2ae43468b4109e62ce2175cfd5167613fc59b42a19faa2cec37a81d9248a1f4c3fb910704d229ba133c267088d0a36139800310b109fe1f788d084cf11045d6844d1751092607487270c1507be01480331a0d07b62b8857d1dc106663718a55089e14aa0c3c6f70dda2e520aacdef02aa07bc6864155830e37ec0cc8de902aa15d46fc803709ea418c109821b0b5e36c46ea8db900a2095421c820483830b6c2764187838204e40c341c19a1a07b40cc81c1019d08de219909f0f1507e622484330841064e300842b1efe064c3f441999bf207bc686803d042636c40288079080606620f7c21d1bf107b610c8dd4838337e40e0821d1a1907066fc821b1baa06ee13881688333084c2068db1000600f47ff41938b121e3438687a506de169425c8454831b0a7c19441879bf2086c4ef8dd482ab0fc46fc413f99f60fb46d04133944e27341e88266821717cc0c9409d9ff20274078810a813b027401d807b00e6008402982450322062c0c286c50daa14e444f8f2a813b08fc11e810b0b0e05542898245013a41dc134813e813b09140aa803b021601cc02985871e5a3c9c04e90691ee209b42e88133221e) (ReplayFast.packedGroup 6 0x160470c8c5d0aaa090c22b87b5090e0a8c39881a5850e485a0b7c16f13850686296816505dd066e0ec824882cf17dc7bc41359b9a37440b38d01026a372401e82131b4e01440d0807882cf08746e8413582ce374c09a8d01047e090c6da819b1af5059e0b386011ba1059e0d28db502ce08f46bd41a5806e15f40b38d7b0486374c2d784f51ba1066e042857d08fd059e6e8803107e209fc3c187eb02ce04d46e98773033636d46e38f7706823dfc2e681550b4e372c345809b04aa4424826823b0abe22fa0d0c167007a000c7ff819b8426369a0b3c21d1a0104d609c8dcd224e37246e883f1224e3724150816706e6371a08ec11d026a256a02ec59700ba0c020c1c26b01750606066908882f71a9c356847a82f313f44dc416f8e0205bc7c9815c82df09b44b68273120605cc0eb837b11c62f8c3b88fa700421c0430988c11ec6177c4db881b0bce07dc4c6816f028e26ec25989b882df22e4178830702d2485a0afc223041105764ae8a3d099a28ca0acc021075504f66418f7e826b046c08f8978823b046c08e89fa821f037c010807b0bfa04d413a8441021d04d606f802100d2037c010807b0bfa167c134844111c6350a087c0211faa24cc0fd410d809a013c2c54101949a344a07fc6c91a2503e690280eb89961232073c029240d031608380c51769034e7b98a82819f20047d0400180023d3a064c0010e71028e000871280eb000439d40478c82190c25d4017807a3cf2005c537166d00263958b8507a9001602380e6800316dc00080530fb6005a000c0a3000201d40028bf3043a335a002c075000a0ed46ac80cf0e161dfc0058017019205bc0c080d3071a087c004848902b204242d8815e81a701d40058491021a03ac5fb407582de01d400080c901a6002407c8159042a10dc0ae40f9858a446203ac00b092203ac1ee801707421dfc38584d719da311a005c1a5000b00140cd80c8800b005c064858307b205bc61c8c5f20521e3c09a810f01fd00060008017019231140d240018a4a1484291847707ba000422f845d000a002a000c5250a461ebc388878d0f0a0dbc1dc853d0001002e005854117020ee200bc13d002e05ec09a80c902f2002401880750306041c16182f90d1605bc0ff80a301f225dc10985af02ba1e4c16940f987f243040c04075827a05ec09a81a10192005c2ba81ab01f20404069842d01fe01d420f41ab827a05ec09a81a1019205e40048217002e15d409880f50e7e01d43d681ab0506034a0d5c5210a46491a0bdc1ab02f6034a0d5c1ab034105ee0bc81a1042e0324004817b0306005c29085230202186c23287b70e92447c1628a8902b1068610b81a102be005c09e85210a3e05f42ff85068343057c244801682f304f400b80310a42147c0bc81350342057c24b839f0ff1068600b8179026a15d406481a101a6188409e85250a4205bc0ff80a309220fd41c880ff085a45cc26e8faf07822d220ffc13d002e00c41ef849482f305bc0d080d3002e04f4290851f0ade06ac0af849702f209dc82941ab819215fc358913c8343005c2428beb0e2207fa00bc0c9002e0f640d2819b82de44742bc407581fe149420a8f4b0fce1e7438f86cb034206ac36185770efa17ec7be401786a203240d280090336005c30e813d02be05e406485250a420d841c0807514850e0609e815f02f2148c1e48a3486c305e406485830a3e258c3c5803d02a2060200bc0c90b0600242928f3d0c3a005400b803d0302054426c80d30c420d846458381136d066e06485830012149428f819b1e7a187400a8017007a06040a884d901a618841b08b0d191610cc1c089ca86a3032440781a4819f30e40678bf6821f1e6420840eb87be03ac7b4410d8a46147c0a883eb0f22033e292852322cd032606480cf09260024209813d019e0fa40648479195e034a067c0cf026a032408680d319761eb43ff8617104e085a086c3e9082604f41a881a50082149429085230a3e0d843c583ad0aa604345cd8bb9176611a4087410d86a206941f48413027a05bc06485250f763d9c02083ad079217cc7a6846b09c204340f2849e86a30fa406480cf026a15cc290803706a2034c1d3877f1e96104428680fe86a300dc65d83510572085a16bc0f105ad0fa606480cf026a057c24583e9034a1efc2ffc7c703ff1e140ff43e982be122c0648413027a01041d6816f07d2087405184030301122e24580c88827033c06481350826057c24587bf0c0a1f2a209c0c9019e04d430481a5091e00c42b983a70f121d2404f841301fe181c069902b055617fa304c60701a614941b080ff0b5a10547a587e71f8a085a303c47919761edc302c7490832085a301c3c916e116de0b78579843a0602286c4dd16e5135e292852312510fa6291851f07d2199426b8c38892b03ac7e44413827a06942bc848f07210e7e3c28179073d0e46209879520a503ae7c28c38819f090c09e82170192033c24a8021209608fc28684190e8e1e1c39f8f4b0a420b4c0d280090722123c59580eb01fe060406985b71ed644322ffc9e503051436286848f0349143620c87470f0e0ae401081a5212e2cac1fa83dd17ee129465b41258af6049224ac23f0042090c064904b027a0b4c10b815f034a02142bd8494819f090c06485ff04e6033c28645ff847e037c09e82d3042e02142bd876718ba)) (q (ReplayFast.packedGroup 6 0xc06886c102820514150400f80ea26fc0b7800f00ba253a007c001138a056c4ce8065001e0d4c4cb823112da02cc03a81d5137e05bc4e08825248a0c44200890280bb01d40b7805d16cd0196059815b133a01d44df816f13823e648118903129e01760ee80d1016e0192007c075137e00044e28179017a077402e800f00ea056c4ce89bf02de27041b589b701a201942008824817b017403a815b03aa26744df8001138a05bc4e0890316ce02cc7cc8fdf104a0d742f1897b12da045c40c40b38002271403a8179137d02b623e807880cb01d44df816f1382113407b8003135101762e28245001f056c4ce8075137e05bc4e08001138a1ba442b809f00ba171c05b890316ce02b4059903120a23e6440f87790ee225b439b868f017a068c06080bf0e4a1da44e690e901ca07344cb8065018e0cec19c800f045902ce04f805d000227140b780b7015a02c40ad899d06ba0d4c4bd899702c62eac3428345084a0a2421f40ad9206056c03a89bf000227140b789c1136e0a0c84d869716b9017603a815b133a26fc00089c502de270402e89b702f20daa02ec09f00ea26fc0b789c100ba25b40ab80b71205017606d85f9139a05fc0ee80b3015a017458d417f939a036c0e6824302fd073605c8999031612d20bfc07502de2d9c4e6817f12f6078c67681cc83c701d40ad81d5133a26fc00089c5137a1cdc3388825076e0bd431782cc839b01d40b78b671206056c4ce8001138a2704874899706a6094c6aa90a30eed05fe03a816f1206056c4ce89bf138200044e2835d02f23e620adc26f0002271403a89bf02de240c4e0826912da420c4dc407580ea1cd447180759f7a056c0ae8001137227144e186310a0601d44d4899d103a0d7c3b88b9d04fe3e9c33989970a3a2eac87483c9044625b461e89b682b726e403a89a902de27040bf81cd02b617841fb89b6839b00044e28fbd133a01d44d488551386073400180b703c623c42b0897b0652442a0e6c075135205bc1fb8a1882ff3ef4471415b800205bc4e0815b1f7a267403a89a910aa07340f1890303ae05fa0f1c003016e0be42b088f0839b3ef44ce8075135221540e681d71206000c05b8ea911e2158419441cd9f7a26740b789c102ff233c4e1415b8002271431889c2823345241c94117800227141a9835f132e05740b18289104501d640a89b8800301d4317816f1382270c2cf800111c62674263903302ba073420b86c701f20fdc4678797143101d603a800111c6270c4ce816f13821aec277811723ca26fc267824f104a26a44db8f2b0f422d9a08bc11900ea1aec277800111c605bc4e0899d0dee40cc175840b02ba26f44cb830708721f743b881170ed24714165407580ea056a08cc00111c60ca408c415b8002238c1a841198a26043e0ae807d054501d60ac84bc800305bc4e080010b3e270a000c9c3000209bc08789bb0ca601d2087c16f138209a44b685e303c60c94481810f0fea3e9c40d8fcf03ee088c52c410f82de27043778aa11f7a2d9a03ac16f13820004134896d0bc60dc41378903021e25ec37786ff06da204c40588110e663e9c03a87f71f9e19bc55090f704461ae45b389a9041213bc2859033013e26f40ae811902b648740bf436d82de270437781e305ea19b431a89b8800309bc0b789c11206078c18e898d06da00044d4807b00d20f5a1b6c16f1382195437781e305ea18bc336880b034e0db20f1cfd5137e2ae40ae816f138226e40f1890321aa0db6134896c800305bc4e089c31206043c35d84ef0dfe1ad43378a5d132e0db42cf851302ba1bbc4dc85e507720fdc50c89b70bc200021dcd21d02de194c1dc89bb079228621dcc16f13821b1c32a83d1131a1fec2b487331fae25ea0b7c271098e26744e1816f135213244dc435582b223041aa84c70e023d640d884ab0a390d561398a4d06a90ea674e86651d3d0a8e08c81348357111c58d893282b311cc2c08159048608fc137826b209616041ec800301c21ed441985dd09420a8c2da8c5d0f1642ac00883071f4206ac28d905509f642e21d3c0f108850e86248813480ef0ac41578076873f00745984399a43e184a089ca1f0226468a1cbc4c507522dac22289408707190c1c143818e6248c421e437f85960ca214ec58709a106760ce8380835b06b417c419d93fa0a740ce837f0806000c01e83910032006c027806b1e56129c6b281110d223cf41654391807a01e21c6c05100f10a760ce8a3b06fe100c01e801d1e56000c56f858700d635944329183053906761bf840313fa06741cc8f2a833b0dfc0018c7b007a0dfc001838d0b0606742d98072871b27f41fe438186fe000c01e807300a223b2125c24b02360a521bfc03d18de277c4764373821a01e21b7c0c70562397203cc3ed00f10d86134823b0411047603e8135023a26aa1a8c0e107b2412c58f83ef07f63a4a178c07d026903ee36886d70dba254c254400f81f6003a177c5470c6d0b4e2e2839685430dfc8c442958cba12fa141c99d1382240c4a689b684ff26744e2869d137909de08382bf21b9092607884f2822304448d0421f95ce35ba097c2950aa20a62002c29f000a0832082c12f020604142938c8c842f08746aa42158e62346a0aac2b7057205520ffc1dd0ce906ae0d5802083b31bf43588534835709cc001823f21e21e5c382840d081e) (ReplayFast.packedGroup 6 0x10340fd800b003a4294475879303a2152c2a6854f0b0603f47d08207047a1ef491280110032006c16d81bb047604fc13a8f910692002c0079183034d04fe06f83190f6a23c4238834306923fbc09f86d905ca214454582a483a307ec8528f45002233141ab861d059606ec662837e837709bc1388a29001e35aa022c02503f60094022812481bb16bc0e8404b85b60e1c1c48688808b4294398840d0016011412290fb10e90116398840d05c60e1c7de8044804b04943e2803d004a012c06e800b0722013c12281bb09562c040ffcc45059506ee0b48fbd1e5503761c685da8097007406e804b0bd206ec01e87c502d201e44ef8fbd0032006c0268f2b070e359443286290b3906ee0ce87c51476432415b8aab02d23ef455840dd83aa176a012c125004a07542df4025824a067401282b706ae04d42f4804b85b64422012c01d009609cc01281bb0bb5012e0ce87c503aa17a401981ff0bb638dc77b800b00961634782857703ea1cfc3a2870b0eda277c1ec800307761c3c1de82750b0e10a477f849d047a0dec1c380dd0932322c6d08f0702ee045a0ffc0330ae2084c70a81f50e8a1db44ef800b1c72067400182750b0e08f41bd8d8702ee0d8c1b4832b0d161a4c1b08a791c75075601e838c824b04947298ee103aa087410d8d851ab63a3412a91090f2610dc51d82db080a0d5c51441dd85860be20eacee103ba3b84138821b02d23a32092c1251dc6002c0ea4125824a07520e8c6190eba08bc836412583fe356c1698125012207420ffc21d1dc10496770812503bb08746ad41259bc2049401985771d7a0adc0fa873f1e922a546cd85af0456091c0ee41e380a601e20eecd85168e0ba20eac1ff1d19049619581e3044604940ea81dd1dbe0b3456041dd9dca11846f041d583ba366c01f81251d1a08641078d5b071a38b2092c1e303ba366c67382231dca078c1958de10a62089439f875b03aa08a451d8ac1024a3b7a112c5310e8a1fcc89b8edf05763af2111c1e30656188c0ff8e8d058233746c241ff84363b820f1ce6f065a3af20eec2230ca1075616782db055a39ba0b1c1631419074601d869100f106e60cf89c8836f039c0fa41b581223c520d3c6271acd066e00c801300f1040608084068187178c0618453033506966c881771cfd068e2bb85c883330a5418d894682bf08f46914015863a005206ccf8903e9002e005815f0881002e00580558e0205d40da8534801705d40058926808b04349004021843a3bea005c5d902be002c022851b004201ec022823f0bb223ac02a8bab09f60d3202ac271060d002e0ba800a8047024403e400b8016057c03d400b82be24cc2ec822504e20114825826d0c2208fc2e9844706b200740f481a301b2015452682db112e3564011868709c6066400588e68347485c1838bab0345059657e880706be099a0afc11904e6249a005c00b167504a607180eb166d038e00080e304de09c449d81a502c9038e26380011616038c49d827304d617c45bb8b7916fe1dc40d384c1158a2dc486487310f2e04a2071c00116160c540e98b7901c61de45f140e39616000403380df036e06e45b28a710186074c39280e3013e0c545bc8be30ee23e9c0af8c3c837306e400041b78002019c0e9826d16ee2dfc3bc8725036e2d940dcc3c90f6106de2258f10834b037c0008b7903a2130430141a38a2e0d3a02ac20500aa0e020cbc7310c92289c14d8f60832b03c401c8acc832706e40d984f68323004400c82010a0905fe21b85da82f3448c5614175823200820b7c5771e1d05ae8258119800604640ac82d482cb2ffc5bc41638436086467e415b820e43720abc3170b3e233c1c286c709cd05160ef81650d1a02440cb402595be161c01e8051004905061c48168825304a40a280030f6a46246899217064e0ca407282868253000c915812902820ca20a2c003016e1ed48c480bd15ae344a0a0c003081a103c094801d063a010405b80af01da3c5c1e380f3047a22cc79e854d038a163c07b82cb05be0a2c46c81710786108c7958b53034904a60018119881a15b46894109899a29c2048cb29003a06440c2818b02320424048808b0526128c1248128821300fc08c911702122ca400e8185031605ac1c98129881a130a08ccb29098604a40c581850492007408c840c82532ca45488324823329040b541178d260da2066cdab056e38d202cc059019904360db83da81cf00dc073410b81e2161a081c5d5021503de3668a3e81cb1b3457b40db808208da068c56f09e90336132856681830fec0c940bf8b721ff205ec129215502ce00e82d080e7000c01d8073021a41a47fc4075843637b2032c1350436083c6d740158b3a0b2a005c00b04e60194297844700ea05940598b1b02ea107490881dd0a3213bc2c980bd002a040c05b81fe817b25cc05e40b38a5e13bc032800b00ea059436c80b321ad02f60ee84d512a102ce0ee844701a2126427780b712a2065400e811880eb002c139815d162e13fc5c8400b8a5e111c49985ed00ea002c27f815d019a12da03ac075089e2d0427e8b3680eb251427e893a80cb01d41398065089a1d0203ac065089e24f4278893a80cb2ce42788b3680bb485432f865b05cd003e9208920800301d44df8001001e43940ad899d138a05741af885502de270482d89032046253c22689a91e56)))) (q (q (ReplayFast.packedGroup 6 0xc8c487b504d601e42a5855501da091402d81e50b2215b458d8595017a241c206826f008a09cc078816480b7016c581852c81e3000c8c48797240103b603c800304d609bc8c487b5017a046411f808f0ada16440b5839b120e038458d8045000609cc076852b03ca0d14144852c81db0594483409f86ee0b3203cc00304d601e4047856d01fa23c4469408f8006344a03cc00300f101f600187b50ec615742ab826b04de462403e800b048a08ec00c8fa110dd01f6001855704d6023c03cc2071a2501de03c800080df1cc41cd400380fa01bc1cd80031fa6076c471807680df000c7e9917900c209cc03781f70b422cfc0008afb0de6074c2e7406f8006076c7e9917900de01f600190b680ef15b4037402b805200c41ce81f7005609cc03b8d2504aa293413883e108122bec1a0893714de23ec2d4837c80ef00c41ce85af136a0d02015c09f048a0e744da8b3d0f261022014c21d004f00a40ce8ec101e2418c01380771d05009e014819d004e05e4076807d0052067476080f120c60a7c013802b153a08cc76b8adf18ad01f6014819d1d8201f4078906280fb01f40ae80c701a7047c094407d80520674760802700fa04b4831407781a601da078cecb0052067446b407d833a01f2076c0ed005206740c18ec081db08f4014819d004e06e4760803701da3a0c0058ed51f921dfc3859063053e031c248842701e23b1c202843505d23b3c3878e2681e300a401c81e281db00a40ce8ec1004e06e403b9062805300a476a806d8016241a014c02900da031a014c5c5005101260fc80ba80572f7406340278056009c6cc804901da031c015819d00db354c0a880008093046466c4027804e394401581ed1daa15dc0ce8d5301be324c483921704221e4c12a8ec710e6012407680c701e21d84815806d0102020c3a38149029a032438e8755014e093408d8a7081e30a7c54e804b1e4903b6015819d0051009e01581ed1daa06746a980271d96037c04285af17160bfc3b08907242e0cac123829f0e62279c7638e6b071e012413d402b9d8203b476a85750056354c0788d990002076c74180df01a600c4063807703ea280c3a3811b118503b67658ec10056354c0788d9901be08fc728857d11ae2c12015cec11d960fcc015800b02320f14741402b9d8200ac76583f300c23b547e487890e3e084471389070156418c0a28e511f0e366454b80ed01e60b6c1708a9d0a4e00fc0c2849a828b1e4c12a840904de08f418f81c1028907b6005819d120d077616486e683070e7421b88ed03b605e60e589de81a710dc476407d87b212941cd404381a61fe2014c9070052010c4078ed68053354c0148ed51d9626d47608fc90f121c7c055807d02e602445618d9881570a7c83140439aa600a490b89071daa3b2c02187310f263ecc1238e511cd60bfc1558d9902f20d6c0c1873f01563b22021c043081a0eb20bcc02900163b540b980911b3205e41ad41d180e6131a071c055118101ce284827111c601541aa87010c260784039813507b2000407184eb00e106ee048879a8317062c0c28248837300e40dc41a3a05e068c3a2854706f106e61ec9075073500ee01d8372821b043404b81c4832f0e5484486fd07061aea02ac25700aa065c0ac840880ab0154308860f003a174c2eb8467032e111c21e81bf066226120cbc1750ba6175c005819704e601ec68941a586de0abc15b813482df15ec0b7419f834a067c10e81ba833f067c6828d60834b069412f88290376405c0f0805110fa07442cb8fb305f606e455585a30b3e293454f8003028211ec26f8adf0971074620289de8377067c55a41a583ee067c71782130926379a0d1c693034503d601e80ac80eb03cc29383330a59011603a81bb004208741ce826b04de268c2b68cd5008901d601080f5073a06ec07889df04de176c0f684370ada01d41cd81a5061e418a0d2ca510f121c7c06f8d91034a029a07ac39d1a9e09bc0fd90a50ada0e6c07a90631a5e0a7c79241bb800610342b690a482ff0f648314145a40a130c0a2817f1c7a10ec0f088e300dd05fe1cd83cf10320e6c1e9806f117905160b489b482870b7452740dd8642294c22d816280f3046c094404584e600045378afb167a178c46e40258a260772010c021024a05fc021801d004a1f140b4838707123ef403c804f009a00644ef80031ff2162c14e8f2b028a1b742b28864804b23ac0bf827702fe203c10f883b001601146b58d6d1a5e15c401280dd1a51009610f8d2f0c32002c0128d6d1ad620ec11e8cfb083200bc3a186370fd6167c2e64045843e20ec852800b043a33347828e7500523f1c34986190e7e1d0c31b870b0fd606ec02282550f263bdc11e8049028641047bb85430b5216ac2d682f31df60efc2148a2a837716bc117417f82fe07ea012cd6d132a353a010c125004200f41c68025004208e42ed407580ea04d2010c1fb03de009409281bb214a095412380208377341c10e8dec8043011400584710b5e15dc85281bb004235bc0e881f50e7e3d24475822b065a0cac69782db17d1074615b8d4e8043002c238821d1e0e008415b8eca8043160c2bb81f51f861cfc0a18f490f9a40a401041bb8a621d0c3f585af1f8a23aa09fc49307fd011672d821d1a5100960928025008a04fc85241a78022004c7d085550aae1f4411d413f8f26) (q (ReplayFast.packedGroup 6 0x3ce0e18d5902663db417b8e931656350a06ac2f9017b076402d40ab82ea02f405587d911be12c205ec00b02ea008c68940ab82ea08fc4ba8ae0812b080c067408b83f631cc2ed4079856a221a02dc1750985016605582f880af05dc0ae404784ba033a00dc31d04d2081200cc01b20660e9c6228019081e12c200dcf2b0033006404a82c10c82190c162800b02c202e4058823d008e14a408a801b00b2015c1e583cd0b0a108406c80af2362170a02cc52902d612b433c86dd0302170c2c280d50841011e00c80b1017201e481980950016190432182c50222011c43c91b108da033c193816d0406080406c80af030a040c5648420808f025432080190d4e0444356818f00b201e4819804701164292023c019012a0b0432082c50072042c0b08047022201aa023c039022a12bc02685850301006604a80470dfa03f416082c500321a9c02d89f71f7a0c9a02dc05b08c6082a00cc0950c82002c02386fd047a01e40cb86b90aaa079c1608019019d022e0a6919d0289011e023809501e6037c16086410c8601e41d380cf029227dc0a380bd04b6080c045812d015e05c4081841b028a0c1c4754149864e011e04a800b047a03f43208643063a09a437f83a7040a052402391b10f46069c27c8214808f01e40bd804703a50526005826901fa0c7410283a700f21b5c36e9089029214542e1841b03a7051485240f3812a0b040794095812a03cc28980df0c460a6411e8bab161a3d82079c67d047a0d1a04ac079012a033c04a851301be315c07e8b01064a27dc3b5921f06462c32078c2a71b79025628980df18ae09a404a408f8066023a001c00301e5007600180f08033007400c40498006012204ec0030139072e001824a832f00740cb41c18006098a08ac01d022906660018198801f000c00741938006064a0cac01d0329044e00e81128377000c1b041b9800624fa0d5c01d141106a60018208834f00742cc4185803a13a2023c01d008d060e00e895482f3000c1cb406b800601aa0b6c0030bd505ae00e845882cb000c4ff40638006018a0a8c00303950536001893281ab007406a4149803a0a3a034c00300d105160018448826f000c56f412d800614fa08ec003173d046600e81a88177000c05d410d8006472a07ec003229903de00e91a281db000c63d40df8006323206ec00321b1036600e8336819f000c13a40bd800607a205bc003124902d600188fe815f007419740998006250a042c003124501d60018900808b000c48540119256000e03a8011003a011413783270652000c05a80af047a22cc042921701ee0c1a042c26b0022000c39881190109023e06c8a82810b000c1cd8409240900a60148006802301141378011065101ee266812880eb011405b807515ad01de10e8eb680eb000c421406f9d4218047514045898e023c001856d081a01ec05b826b04de023c2b68045000601d4037830d02da22ac3cb90fb06262a4c509407584e609ac047807b03d602d40578075016e09bc2b6804522f202141768a31048201dc09a408584e6151403d8045048609bc8bc8e85016e29fc0e4407b811e000c2b6840d011e000c47880fd0a9609bc2b68011062611bc0b6800301be0eac08e88ef02e60372036c7c113de0a345e1402b80aa45ea011c00300f5001e003823d0056009c6a78007004608fc6aa860119ee02f42a288730f26485a015c9071a9e001c011826d047a33dc01380bd242e08fc6aa87931156352c16d813d09da3532011c0231a9e352401382131a2a18042e28007047a00ac67b4007804e353c69280071a9226d401b806d1aaa18041284007800e008e0368d54800f349401385711a9e18042d785cb242e1f9c3f88f490e92001c4838583004e353c0118d4b081a021409b8cf68047009c2b887311f66033c1238d2d19ee1f7c01181f50552031a003c0270ae234946a78601242e16bc2e587e70fd21c346ab8007013216246a5875b120e033c3248fb319ee0b3c696810d1eaa26ca04cc0271a9e180418685a4800f15c42d785cb0fe21d2429880c70cce34d413b80ed1a5a26cc30c859b000e0262072c03701a10216042838f0b12039208cc40d20c904360208d57053e0aac15e8d2d0376031a079c00b048a03c612a82e304ea0c741c3838904c248c408640bd833a02f410e9217019e1032076c29f033a0af415580c702b634b2072c601043a00bc2b885af0ee626cc04c87e7053e3d241168a95048e0cac13e89e71a59033e3988793048e349404285af07ca1dca05ec159033a085a011c907058a008a03ec3ef159501e603c8055119101e603e80790072078c202407d80f209b426d8511056501e602a86fb04da144c139914d1fc2136c1cc8271075d016e06782050d4e489200cc329064e1b6c1f34011800646243da80bd008a09cc14f826b00fa016c005824500f215b400880e50a96153407e82071f4223c416d801904760d2436c840703550396001826b05c615b4005801d171a102412282730b7a15b41378045073603940d58307039242040bd840a81cb0e6c0018027043a2522008c05b04d601e4005824501ca000c3da878b205a00441028cc5034e4892072c07900b6000c135826f23121ed405e854b0b063e84348887480f301e402d401f8476007c3e48af880f3000c13791890f6a02f490b832701ca0c1a02dc0031a26) (ReplayFast.packedGroup 6 0x6a4002c01100c2005c0b4837b19da001400583a7031601ac0b9803b008a31149108b2d1b5600e4066869706cd01160ce8e348077008c3ed8053007500160088061002e05a40a087db070e013c0268053074e062c03588171fda001436e81951e5500e616c8ef08023086c17a80610fb633b402680891faa00e40228269010e01d44f480c3002100e617a87db009a33b40448fd5033600e40558f2a81130bd403d8073015e0c5c18a82fd0dba06444c94087810e1af40448a74810f022435e810912e101d6043831b060a01d2044cfbd00e502166d782111a150116022831b060a022202cc059242d020e11e81ab025e03ec0c84081837a294a03fc19f005501e63ac807280bb0b2478f800e80b70ac40634015858e06940074005800a0054007402b841a0b34007401f803e0be2007c29700b602140eb8297003e2aac0608079001e02344be805c801f0a5c007802b15560f2426084cd155d01e614b800f00562aac1e4801f090100ae5518aab010a075c03c802b0bc2233a007c30b001e0dec194405d8056055a00bc017005900ae555802b016e133405a402b80560a5a02dcfbd151900ae555844b08a22a645518129079225fa00fc6fd1eb206bc00f9033216a13bc2188fbd062600ac2b1810e808f06fc0a1401f803e002c02d88e301c100ae09480810001007e85a801f0d4e04a4819815d09de00ac37e868b00023ef404084cd00fe01748c7804708f501fe03d807f0132000440c8ac70276028428e80f907922db2040c15d0236020a00fd0b5025240cc0ae84ef00561bf420586b50cf219dc000811b0102070400f808380f60c1c266807f01322bc4088401f8ad23f5400f8244810340cc0ae81290002046c37e86b50cee19e420582cb018e0c1c2b48fd5003e035c06f8244803f007c021c269064d00ae19a86fd0a1614e40d981af16a605d4021841d017e00aa021c67b0d6e1ae43208119180617d4272843c802f005c094403b873a101201ac03507b215d41d287810f4a1c343c4871f0e5e0e74030914101de029c00680830102048c0a7814b01460324390879f01d2180406884050a8616a41da85a5085e134c22a401780c2005c021848f0912022c01d8eb28117018404e804280eb022403a80c312d1021e18d863e808b021c181809a802301141818010805705d4004800b005602f4045402b8012002c015808b81160b3201ec165019e035409a4037807a00da023c03d008d025601e8094800700f4001401d807a007206cc03d0a89035601e81ca819f00f40cc40c1807a061a05fc03d02f102be01e816c813700f44f5408d807a260a044c03d1321021e01e8ace80ff00f45c94079807a2aa2039c03d019d01ae01c83a7031201aa037c0d90b8602ba033c2a70469016602c85ba801f008c007802c80b31a4c024c9db140100f626380f9009200f47de853b076605a40d880e3081a2934479810a809300f4030806904e2012429d83b30362038c2068a4d11e60c1c0144049800206e42698067013100f60e883550079010e1d08016802b156c00a403d84da344c3648101096100c60bb869b001a048200bc02d002e008c09c812500e233b44668e951d2618046c6802f0062057473d817d02ee3a4401d8134806336340f08173010e059c7458e450ba21e4c21e8437134d005e01680310042012400b8059008600f479e8a2e80b300f40e881930fb6008c02780d5006d005e00b87c5007a008c0ea8391033604dc027804d00e600dc7de80cf21c2022201bcf2b0d82051200bc7c5002e15dc1d48079145e10ac3eb8549006d0126018802d236e01643e2804900fe01bc7508e991b1e15dc1fd8589039e16943f287e10e921fac6348f790b9a0a7c723868b04aa067482684190aae1934752407f80fe01ce07180730f8a00f40cd80f71e5501fe01e807f03aa066c09b80898ba2051404688491f7a033a03fc7c521c2033c7de80dc80931f1403f80f305ae074402480f521c2077c067407f8f8a016475083fb0aee46dc0378e990b1216943f087eb047a26047234059808615dc0ce81d504f21f5c01787290262106415b807f006e33e409a40438f8a010c060821319da3842021c23d0f8a3a7472583e3011233b470d40379d6e04f43e28e9e806300b48db81d5017d00b669e80311a6e05646a28037188a160c67a8d430ad618040218135005a001c0bb8167010e348c69d809b0b8210940ae850f0359010e0188d37101e00de0188d3702b235146a383551a8618041d1403180620a7c831839d117900c601880091a8900c61ce803100b2350401b80070d2e0394021815e81cb01642448d4080b30e740188d3701ca016469e40e59a6e047409a8007056e22f483140599a8608f468f80e48063344c0188d430c0234f2018ccf51a6e00c46918793000e04542e68f770d16351c42e8058822b34dc3f7878710ba22d2018c0310aea059c51689b302e60a7c08f82f08227087471841118dee27c2085c307000d01ee000807b1625040e2488e34817302e409540f3908e02ea02dcfd500b50386005835080ab015402d40db853e002206ac0db017502ae330811280ab002c7ea400982ea02ac0048fbd10cd00260048055019d02ae00580d501563c7a004c175004605d406a815911de002c055805504d208fc12183211e3e077451481f50e8e1e1c07980e10011))) (q (q (ReplayFast.packedGroup 5 0x160c3118fd5000a3f041c581fb03660e7c01e4017801200140b1802f005a09a4689873100523f5402a824506f60a7c015816f020e07d43a2876d013e05cc1b1832b2472005a016c005005a0afc678829f0582002c0b781f50e861fac3a287f300f200a40248027027e16ea016c0730012001468981590eb100960608384802f27d4568855722a1001e00387570059002600b8009004a09a40184029800a00a2018c00f00160094002831f05b6485c15b89d1004e041c63281b52131009e0028034802f002400b80430049005e00280090016488414f82bf036e1d1c3c380e705b616ec01d80eb1f9100260128269004e005c083800900623194118824501063c52018c00f00f60014184802d120e0ae403b402780420a7c0759062804b009c011803700e6012c00780310072009434a403b80760844089403b800a17ba01cc00513a100de01180730096009c007800500620adc01ac085043a089a018c005242d009e011800b053e0b0415f80eb00e60dec18e804b000a11d40db87450eda1fcc07392170b7601640248365065644dc2419097034618e490c885e804701cc7ea8005056603fc4c24017800a003c00b8135056e241a010c0050101005e157805a802304145208182800b0184002807b02d2005c18a8000800b008c0028fbd07220134027839d006e0082002c00502a2008a002c0110046001401382cd006a011c0228005004605d4008829f008e009c01882cd02d20dec23a85010e8a1db47798889022e00e2018c07f1c5e38d46d580390cca1a4c4f18530804f011c0028011053e008c0ba819b004e38d403888891ae200e40b4902b06f61d143b6836906c61a2c1958a790375009e01181752442011c0028011053e018428087470e3a00ec0138de71de23674028801702a600c2028c2c1003a39c44ec8e5480770044011800500c200ea023c011053e05fc011403b8436005c01ac01d035100460078011006a00ec0768532807703b401a800f02aa067201ac011001e008c09b8061006a0e440ea90dd0042013c026803b02d23ef401b403b802e0ac4032403581da00440078061006a005c10d805e806b00440078137019a0dd401a82b7076100d607880c68023003c0f881f3004604dc0028061073a004415782b7054e005c0b48141070e03b40aa803500760d2c0238c570352008c19f833d08f607140528259021a02b201dca5f153900d60a0802302ea0f6409b819b03c2014443e837508f635e46e188030f0602a46d98255012e41cc8268fef117d0046076839d001e008c0ba80050022031c013821300761e4c4589019020630fc06980348077101401140118046) (ReplayFast.packedGroup 4 0x600780012002000c30e82ca80030914002800f003a16ec3bd902b0e8a1db40148003000205cc0658009058a01641b4806d06f60a02004c0cb00060b2c50e85831e7a004c3228a79052206ec4374001800a16ec3bd902b0e861fac3a287f3005e003c00b82c5000a01242dd802900020ffc2668008802f00a402b8026801b2cfc034822101b1001e14f8029000e06341348003064a1a8c00f8f2a801300142dd804900b20bbc7e2400780060ae403340038012188c00180068013000c004815b0006003c0aa8028800f422c0044003801200140018007001a0b042c182691a261cc4049400d8012001c00682bf0006317c0b7829f000a08f4134804b004e16ec02c808f0509003600b8002800f001c16082bf000608f4039824700f6002462f829f005221d40028049004e16ec1428493006614c42d7873f0e8e3d2439687b30456003409340078012000c00b85830ab2002400180170b06188c03980051a26097411e8c5f0176001c03785970125001e0018009000a005c2c182c31a2600a403d80070abe19240494017800a00246898041018a00aa003c063000d000e14f8005005a0dec02a8017057e0b040018cf102de07d4014802700b21dec3a2817714c9005e01682690012005c31185830062032c32240318586001468987310012)) (q (ReplayFast.packedGroup 3 0x203c00289071a26008c001875904aa096c134803f039a0022006c00100060052003c00100060172000c001000e03ac0098017047a001c0078003003602445c282cb00320034134838707120c740d0400d800a000400380170036024400780030596006405880b903ee03ac17a807b00e60044193825b012a0c040e380250eea1d2c207800c8037005c003800f01fa006c0028001000e005c014801d003203ac20781c8803b003c00182cb007e041200bc001000e003c122801d01d6004e831803a8003001c000400981fa02cc18340018002003c0048003012207fa008d22900e50026020800f000603f462280110595) (ReplayFast.packedGroup 1 0x6036c00040038002002c0ac8005048600840b1857d03fa1d1c3c3807d03f50006003800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24678 : (runProg 6 (evenMask 217) (s24678,get4 s24678 0) p24678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h44 h76 h82 h84 h86 h88 h94 h102 h104 h106 h116 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s24678 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3843,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,Z5112,Z960,Z960⟩,⟨(R u44 Z1838 44),Z6042,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2871,(R Z7300 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z195 1),Z4178,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1248,(R (R Z5523 u38 38) u102 102),Z1248,Z1248⟩,⟨Z2143,(R Z6467 u104 104),Z2143,Z2143⟩,⟨(R u127 Z3163 127),(R Z7639 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4738 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,Z5712,Z1401,Z1401⟩,⟨Z2364,Z6736,Z2364,Z2364⟩,⟨(R u127 Z3298 127),(R (R Z7827 u104 104) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z694,(R Z4975 u76 76),Z694,Z694⟩,⟨Z1629,(R (R Z5804 u38 38) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2573 113),Z6920,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z5146 u124 124),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z1919 u102 102),Z6110,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2946 113),(R Z7343 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z249,Z4458,Z249,Z249⟩,⟨(R u18 Z1290 18),Z5550,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2229,Z6546,Z2229,Z2229⟩,⟨Z3202,(R Z7664 u116 116),Z3202,Z3202⟩⟩,⟨⟨Z480,Z4816,Z480,Z480⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R Z5736 u106 106) u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6778,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3392⟩,⟨⟨(R u15 Z730 15),(R Z5006 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1734 u38 38),Z5828,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u20 Z2666 20),(R (R Z7019 u104 104) u116 116),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4038,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1112 86),(R Z5165 u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2035,Z6255,Z2035,Z2035⟩,⟨Z2998,(R Z7396 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z305 15),Z4570,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1318,(R Z5606 u124 124),Z1318,Z1318⟩,⟨(R u44 Z2252 44),(R Z6619 u116 116),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3234 63),(R (R Z7694 u94 94) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4873 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,(R (R Z5760 u38 38) u102 102),Z1492,Z1492⟩,⟨(R u49 Z2511 49),Z6825,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3489⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1796,(R (R Z5850 u106 106) u124 124),Z1796,Z1796⟩,⟨(R u113 Z2745 113),(R Z7104 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3730⟩⟩,⟨⟨⟨Z141,(R Z4102 u76 76),Z141,Z141⟩,⟨Z1167,Z5431,Z1167,Z1167⟩,⟨Z2107,(R Z6339 u116 116),Z2107,Z2107⟩,⟨(R u127 Z3063 127),(R Z7571 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z366,(R Z4658 u106 106),Z366,Z366⟩,⟨Z1375,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1375,Z1375⟩,⟨Z2328,(R Z6691 u116 116),Z2328,Z2328⟩,⟨(R u127 Z3260 127),(R (R Z7751 u104 104) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4914 u76 76) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1519,(R Z5786 u124 124),Z1519,Z1519⟩,⟨(R u113 Z2536 113),Z6847,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3575⟩,⟨⟨(R u79 Z788 79),(R (R Z5045 u76 76) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1822,Z5955,Z1822,Z1822⟩,⟨(R u63 Z2814 63),(R Z7130 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z966 u84 84),Z5128,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6063,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2883 u24 24),(R Z7329 u116 116),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4362 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1262,Z5531,Z1262,Z1262⟩,⟨(R u44 Z2147 44),Z6487,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3175,Z7643,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z441 65),(R Z4748 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1405 20),(R (R Z5717 u38 38) u102 102),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2372 u38 38),Z6742,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3317,Z7839,Z3317,Z3317⟩⟩,⟨⟨Z706,(R Z4979 u76 76),Z706,Z706⟩,⟨(R u88 Z1650 88),(R (R Z5808 u38 38) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2597 49),(R Z6929 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3886,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z5150 u106 106),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z1977,Z6131,Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R Z7351 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4478 u38 38) u102 102),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u18 Z1296 18),(R (R Z5556 u38 38) u102 102),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R Z2238 u108 108),(R Z6559 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3211,(R Z7672 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z491,Z4825,Z491,Z491⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5743,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6786 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3412⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5012 u38 38) u76 76) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1754,Z5834,Z1754,Z1754⟩,⟨(R u49 Z2701 49),(R Z7057 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4062 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1142,(R Z5170 u124 124),Z1142,Z1142⟩,⟨Z2039,Z6287,Z2039,Z2039⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z7427 u104 104),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4590 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5640,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u44 Z2256 44),(R Z6631 u104 104),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u63 Z3242 63),(R (R Z7709 u94 94) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z567,(R Z4884 u106 106),Z567,Z567⟩,⟨(R Z1496 u94 94),(R Z5769 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6829 u94 94),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3496⟩,⟨⟨(R u15 Z759 15),(R Z5031 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1808,(R Z5855 u124 124),Z1808,Z1808⟩,⟨(R Z2775 u22 22),Z7108,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3747⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4114 u76 76) u124 124),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5452 u124 124),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2122,Z6402,Z2122,Z2122⟩,⟨(R u44 Z3087 44),(R (R Z7581 u94 94) u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z378 u24 24),Z4682,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1382,(R Z5685 u124 124),Z1382,Z1382⟩,⟨Z2344,(R Z6703 u116 116),Z2344,Z2344⟩,⟨(R u63 Z3266 63),(R Z7756 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4953 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1526 u22 22),(R (R Z5792 u38 38) u102 102),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2541,(R Z6865 u104 104),Z2541,Z2541⟩,Z3589⟩,⟨⟨(R Z810 u76 76),(R (R Z5052 u76 76) u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u44 Z1826 44),Z5982,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u127 Z2834 127),Z7136,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 (R u18 Z973 18) 20),Z5135,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R Z1892 u38 38),Z6078,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u88 Z2900 88),Z7334,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z227 65),Z4398,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1268,Z5538,Z1268,Z1268⟩,⟨(R u44 Z2151 44),(R (R Z6507 u94 94) u104 104),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3194,Z7648,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z450 65),Z4756,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1409 20),(R (R Z5722 u38 38) u102 102),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2390,Z6766,Z2390,Z2390⟩,Z3324⟩,⟨⟨Z715,(R Z4988 u76 76),Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5813 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6975 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3978,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1051 86),(R (R Z5157 u38 38) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2015,(R Z6159 u116 116),Z2015,Z2015⟩,⟨Z2977,(R Z7359 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u86 Z281 86),Z4502,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u18 Z1302 18),Z5573,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u44 Z2244 44),Z6567,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3220,(R Z7682 u116 116),Z3220,Z3220⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4848,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1455,Z5751,Z1455,Z1455⟩,⟨Z2478,(R Z6815 u116 116),Z2478,Z2478⟩,Z3434⟩,⟨⟨(R u79 Z743 79),(R Z5017 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1762 u106 106),(R Z5838 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2719 49),Z7067,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4078 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),Z5183,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2049,Z6310,Z2049,Z2049⟩,⟨Z3018,(R (R Z7441 u94 94) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4602 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1343,Z5653,Z1343,Z1343⟩,⟨(R u44 Z2260 44),(R Z6647 u104 104),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u127 Z3249 127),(R (R Z7727 u94 94) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4897,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1503,Z5775,Z1503,Z1503⟩,⟨(R u113 Z2528 113),(R Z6835 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3524⟩,⟨⟨(R u15 Z763 15),(R (R Z5036 u76 76) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1813,(R Z5862 u124 124),Z1813,Z1813⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7115 u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3759⟩⟩,⟨⟨⟨Z180,Z4138,Z180,Z180⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2134 u106 106),(R Z6423 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3127 63),(R Z7594 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4698,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1392,(R Z5700 u124 124),Z1392,Z1392⟩,⟨Z2349,Z6713,Z2349,Z2349⟩,⟨(R u63 Z3270 63),(R Z7766 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z669,(R Z4962 u76 76),Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5796 u38 38) u102 102) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6873,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3614⟩,⟨⟨(R u20 (R u18 Z878 18) 20),Z5091,(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨Z1830,Z6006,Z1830,Z1830⟩,⟨(R u127 Z2846 127),Z7159,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 (R u18 Z984 18) 20),(R (R Z5139 u38 38) u102 102),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z1897,Z6094,Z1897,Z1897⟩,⟨(R u49 Z2921 49),Z7339,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4426,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1285,(R (R Z5542 u38 38) u102 102),Z1285,Z1285⟩,⟨Z2155,(R Z6527 u94 94),Z2155,Z2155⟩,⟨Z3198,Z7652,Z3198,Z3198⟩⟩,⟨⟨Z471,Z4765,Z471,Z471⟩,⟨Z1413,Z5729,Z1413,Z1413⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6772 u104 104),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3372⟩,⟨⟨(R Z721 u94 94),(R Z5001 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5818 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2645 u116 116),(R (R Z6989 u94 94) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4014 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1058 86),(R (R Z5161 u38 38) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2025 u104 104),Z6167,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2988,(R Z7381 u104 104),Z2988,Z2988⟩⟩,⟨⟨(R u86 Z290 86),Z4538,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u18 Z1306 18),Z5585,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u44 Z2248 44),Z6595,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3227 u94 94),(R Z7688 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z512,(R (R Z4868 u38 38) u102 102),Z512,Z512⟩,⟨Z1470,(R (R Z5756 u38 38) u102 102),Z1470,Z1470⟩,⟨(R Z2504 u104 104),Z6820,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3463⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1787,(R Z5843 u106 106),Z1787,Z1787⟩,⟨(R u113 Z2733 113),Z7081,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1159 88),Z5191,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2053 u38 38),(R Z6323 u104 104),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u127 Z3056 127),(R Z7470 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4618 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1366,(R Z5661 u124 124),Z1366,Z1366⟩,⟨(R u44 Z2264 44),Z6666,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u127 Z3254 127),(R Z7734 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4910 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R Z5781 u124 124),Z1510,Z1510⟩,⟨(R u113 Z2532 113),Z6839,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3543⟩,⟨⟨(R u15 Z767 15),(R (R Z5041 u76 76) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1818,(R Z5866 u124 124),Z1818,Z1818⟩,⟨(R u86 Z2794 86),(R (R Z7121 u94 94) u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4162 u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1236,Z5510,Z1236,Z1236⟩,⟨(R u44 Z2139 44),(R Z6450 u94 94),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3152 127),(R Z7631 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z406,(R Z4722 u124 124),Z406,Z406⟩,⟨Z1397,(R Z5707 u124 124),Z1397,Z1397⟩,⟨Z2355,Z6721,Z2355,Z2355⟩,⟨(R u63 Z3274 63),(R Z7799 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z689,(R Z4969 u76 76),Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),Z6888,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3618⟩,⟨⟨(R u20 Z922 20),Z5104,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1834,Z6023,Z1834,Z1834⟩,⟨(R u127 Z2852 127),(R Z7171 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,Z5114,Z961,Z961⟩,⟨Z1848,Z6050,Z1848,Z1848⟩,⟨Z2873,(R Z7304 u116 116),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z199 1),(R Z4182 u124 124),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1256 u17 17),(R Z5525 u106 106),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2144,Z6470,Z2144,Z2144⟩,⟨(R u127 Z3164 127),(R (R Z7640 u94 94) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1402 20),Z5713,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2367,(R Z6737 u94 94),Z2367,Z2367⟩,⟨(R u127 Z3299 127),(R Z7829 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z695,(R Z4976 u76 76),Z695,Z695⟩,⟨(R Z1630 u24 24),(R (R (R Z5805 u38 38) u102 102) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2575 113),(R Z6921 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5147,Z1023,Z1023⟩,⟨(R Z1920 u102 102),Z6118,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2947 113),(R Z7347 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4462 u124 124),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1291,(R (R Z5551 u38 38) u102 102),Z1291,Z1291⟩,⟨Z2230,Z6547,Z2230,Z2230⟩,⟨Z3203,Z7665,Z3203,Z3203⟩⟩,⟨⟨Z481,(R (R Z4817 u38 38) u102 102),Z481,Z481⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5737 u106 106),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6781,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3395⟩,⟨⟨(R u15 Z732 15),(R Z5008 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1735 u38 38),(R Z5830 u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u20 Z2667 20),(R Z7035 u116 116),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4042 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5167,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2036,(R Z6267 u104 104),Z2036,Z2036⟩,⟨Z3009,(R Z7423 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z308 15),Z4574,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1324,Z5607,Z1324,Z1324⟩,⟨(R u44 Z2253 44),Z6623,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u63 Z3235 63),(R Z7696 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1493,(R Z5761 u106 106),Z1493,Z1493⟩,⟨(R u49 Z2514 49),(R Z6826 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3491⟩,⟨⟨(R u79 Z754 79),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1798,(R (R Z5852 u106 106) u124 124),Z1798,Z1798⟩,⟨Z2750,Z7105,Z2750,Z2750⟩,Z3739⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4106 u76 76),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1168,Z5443,Z1168,Z1168⟩,⟨Z2108,Z6342,Z2108,Z2108⟩,⟨(R Z3068 u124 124),(R Z7575 u116 116),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4666 u106 106) u124 124),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1376,(R (R Z5677 u38 38) u102 102),Z1376,Z1376⟩,⟨Z2329,Z6695,Z2329,Z2329⟩,⟨(R u127 Z3261 127),(R Z7752 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4917 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1521 u22 22),Z5787,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2537 113),(R Z6849 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3577⟩,⟨⟨(R u79 Z792 79),(R Z5046 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 Z1823 44),Z5958,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u63 Z2815 63),Z7131,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),(R (R Z5129 u38 38) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6067,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2884 u24 24),Z7331,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z221 65),Z4374,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1264,Z5532,Z1264,Z1264⟩,⟨(R u44 Z2148 44),Z6490,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3177,Z7644,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4749 u76 76) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R (R (R Z5718 u38 38) u102 102) u106 106),Z1406,Z1406⟩,⟨Z2377,(R Z6745 u116 116),Z2377,Z2377⟩,⟨Z3318,(R Z7841 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z708,(R Z4980 u76 76),Z708,Z708⟩,⟨(R Z1655 u94 94),(R (R Z5810 u38 38) u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2598 49),(R Z6971 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3931,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5153,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z1978,(R Z6143 u104 104),Z1978,Z1978⟩,⟨(R u113 Z2956 113),(R Z7352 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4486 u106 106),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u18 Z1297 18),(R (R (R Z5557 u38 38) u102 102) u124 124),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2240 u108 108),Z6562,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3214,Z7674,Z3214,Z3214⟩⟩,⟨⟨Z502,(R Z4836 u124 124),Z502,Z502⟩,⟨Z1447,Z5747,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6790 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3417⟩,⟨⟨(R u15 Z739 15),(R (R Z5014 u76 76) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5835 u124 124),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2705 49),Z7058,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4066 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1145,(R Z5172 u106 106),Z1145,Z1145⟩,⟨Z2040,Z6291,Z2040,Z2040⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z7431 u116 116),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4594 u38 38) u102 102) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5643,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u44 Z2257 44),(R Z6639 u104 104),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u63 Z3244 63),(R (R (R Z7715 u94 94) u104 104) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4885 u106 106),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1497 u94 94),(R Z5770 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2525 113),(R Z6830 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3510⟩,⟨⟨(R u15 Z760 15),(R Z5032 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,Z5857,Z1809,Z1809⟩,⟨(R (R Z2776 u22 22) u38 38),Z7110,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3749⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4116 u76 76) u124 124),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5457 u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2130 u106 106),Z6410,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u44 Z3091 44),(R (R Z7585 u94 94) u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4688 u124 124),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1388,(R (R Z5691 u106 106) u124 124),Z1388,Z1388⟩,⟨Z2345,(R Z6707 u116 116),Z2345,Z2345⟩,⟨(R u63 Z3267 63),Z7758,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4954 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5793 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z6866 u104 104) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3601⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5054 u76 76) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z1827 44),Z5990,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u127 Z2837 127),(R Z7154 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 (R u18 Z974 18) 20),(R Z5136 u124 124),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R Z1893 u38 38),Z6086,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7335,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z232 65),Z4406,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1273,Z5539,Z1273,Z1273⟩,⟨(R u44 Z2152 44),(R (R Z6521 u94 94) u116 116),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3195,(R Z7649 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z452 65),Z4757,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,(R (R (R Z5723 u38 38) u102 102) u124 124),Z1410,Z1410⟩,⟨(R (R Z2395 u102 102) u106 106),Z6767,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3325⟩,⟨⟨(R Z718 u94 94),(R (R Z4989 u76 76) u124 124),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6976,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3994,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u86 Z1052 86),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2016,Z6162,Z2016,Z2016⟩,⟨Z2978,Z7360,Z2978,Z2978⟩⟩,⟨⟨Z284,(R Z4506 u124 124),Z284,Z284⟩,⟨(R u18 Z1303 18),Z5576,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u44 Z2245 44),(R Z6575 u104 104),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3224,Z7684,Z3224,Z3224⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4850 u38 38) u102 102),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1456,(R Z5752 u124 124),Z1456,Z1456⟩,⟨Z2496,Z6817,Z2496,Z2496⟩,Z3456⟩,⟨⟨(R u79 Z744 79),(R Z5018 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5839 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2727 113),Z7069,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4084 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),Z5187,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2050,Z6311,Z2050,Z2050⟩,⟨(R u63 Z3024 63),(R Z7446 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4606 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1357,(R Z5656 u106 106),Z1357,Z1357⟩,⟨(R u44 Z2261 44),(R Z6651 u104 104),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3250 127),(R Z7729 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4899 u124 124),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1504,(R Z5777 u124 124),Z1504,Z1504⟩,⟨(R u113 Z2529 113),(R (R Z6836 u94 94) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3536⟩,⟨⟨(R u15 Z764 15),(R (R Z5038 u76 76) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1814,Z5863,Z1814,Z1814⟩,⟨(R u86 Z2783 86),Z7116,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4142,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5492 u106 106) u124 124),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2135,(R Z6438 u116 116),Z2135,Z2135⟩,⟨(R u63 Z3128 63),Z7596,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4710,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1393,Z5704,Z1393,Z1393⟩,⟨Z2351,Z6715,Z2351,Z2351⟩,⟨(R u63 Z3271 63),(R Z7767 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z671,(R (R Z4964 u76 76) u124 124),Z671,Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6878 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3615⟩,⟨⟨(R u20 (R u18 Z879 18) 20),(R Z5095 u106 106),(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨Z1831,Z6007,Z1831,Z1831⟩,⟨(R u127 Z2847 127),(R Z7160 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 (R u18 Z985 18) 20),(R Z5141 u106 106),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z1911,Z6095,Z1911,Z1911⟩,⟨(R u49 Z2932 49),(R Z7340 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4434 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1286,(R Z5544 u106 106),Z1286,Z1286⟩,⟨Z2156,Z6535,Z2156,Z2156⟩,⟨Z3199,(R Z7653 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z472,(R Z4766 u124 124),Z472,Z472⟩,⟨(R u20 Z1414 20),(R Z5730 u124 124),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6775,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3375⟩,⟨⟨(R Z722 u94 94),(R Z5002 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5819 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u20 Z2656 20),(R Z6994 u104 104),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4026,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,(R (R Z5162 u38 38) u102 102),Z1075,Z1075⟩,⟨(R Z2027 u104 104),Z6243,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2989,(R Z7382 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R Z295 u102 102),Z4542,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1307,Z5587,Z1307,Z1307⟩,⟨(R u44 Z2249 44),Z6599,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3228 u94 94),(R Z7689 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1471,(R (R Z5757 u38 38) u102 102),Z1471,Z1471⟩,⟨(R (R Z2505 u104 104) u108 108),Z6821,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3464⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1788,(R Z5844 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2738 113),(R Z7096 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4096 u76 76) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1161 88),(R Z5192 u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2056 u38 38),Z6326,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u127 Z3057 127),(R (R Z7471 u104 104) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4650 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1369,Z5662,Z1369,Z1369⟩,⟨Z2319,Z6667,Z2319,Z2319⟩,⟨(R u127 Z3256 127),(R Z7738 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4911 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1512,Z5782,Z1512,Z1512⟩,⟨(R u113 Z2533 113),(R Z6841 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3553⟩,⟨⟨(R u15 Z768 15),(R Z5042 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1819,Z5867,Z1819,Z1819⟩,⟨(R u86 Z2797 86),(R (R Z7125 u94 94) u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3774⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4166,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1241,(R Z5519 u124 124),Z1241,Z1241⟩,⟨(R u44 Z2140 44),Z6454,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3153 127),(R Z7633 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4726,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1398,(R (R Z5708 u38 38) u102 102),Z1398,Z1398⟩,⟨Z2358,(R Z6724 u104 104),Z2358,Z2358⟩,⟨(R u127 Z3292 127),(R (R Z7800 u104 104) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z690,(R (R (R Z4970 u38 38) u76 76) u102 102),Z690,Z690⟩,⟨Z1606,(R (R (R Z5801 u38 38) u102 102) u106 106),Z1606,Z1606⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6889,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3619⟩,⟨⟨(R u20 Z923 20),Z5105,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u44 Z1835 44),Z6026,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2855,Z7172,Z2855,Z2855⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3848,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),Z5116,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z6054,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R Z2881 u24 24),Z7320,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z200 1),Z4186,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1259 u17 17),Z5528,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2145,(R Z6482 u116 116),Z2145,Z2145⟩,⟨(R u127 Z3165 127),(R Z7641 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4743 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1403 20),Z5714,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2369 u38 38),Z6738,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3300 127),(R (R Z7830 u104 104) u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z702,(R (R Z4977 u76 76) u124 124),Z702,Z702⟩,⟨(R Z1631 u24 24),(R (R Z5806 u38 38) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6922,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1037,(R (R Z5148 u38 38) u102 102),Z1037,Z1037⟩,⟨(R Z1922 u102 102),Z6122,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2952 113),(R Z7349 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4466,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1292,(R (R (R Z5552 u38 38) u102 102) u106 106),Z1292,Z1292⟩,⟨(R Z2236 u108 108),Z6555,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3208,Z7666,Z3208,Z3208⟩⟩,⟨⟨Z483,(R Z4819 u106 106),Z483,Z483⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5738,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6782 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3397⟩,⟨⟨(R u15 Z734 15),(R (R Z5010 u76 76) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1736,Z5831,Z1736,Z1736⟩,⟨Z2668,Z7055,Z2668,Z2668⟩,Z3690⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4046,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5168,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2037,(R Z6282 u116 116),Z2037,Z2037⟩,⟨(R (R Z3012 u106 106) u124 124),Z7424,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4576,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1330,(R (R (R Z5618 u38 38) u102 102) u106 106),Z1330,Z1330⟩,⟨(R u44 Z2254 44),Z6626,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3239 63),(R (R Z7698 u94 94) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4875 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1494 u94 94),Z5767,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2515 49),Z6827,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3493⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1799,Z5853,Z1799,Z1799⟩,⟨Z2753,Z7106,Z2753,Z2753⟩,Z3745⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4108 u76 76),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1174,(R Z5447 u106 106),Z1174,Z1174⟩,⟨Z2109,Z6346,Z2109,Z2109⟩,⟨(R u44 Z3085 44),Z7577,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4668 u106 106) u124 124),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1377,(R (R (R Z5678 u38 38) u102 102) u124 124),Z1377,Z1377⟩,⟨Z2330,Z6698,Z2330,Z2330⟩,⟨(R u127 Z3263 127),(R Z7753 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4918 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1522 u22 22),(R (R (R Z5789 u38 38) u102 102) u106 106),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2538 113),(R Z6853 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3578⟩,⟨⟨(R u79 Z793 79),(R Z5047 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1824,Z5967,Z1824,Z1824⟩,⟨(R u63 Z2824 63),Z7133,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,(R Z5131 u106 106),Z969,Z969⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6070,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R Z2885 u24 24),(R Z7332 u94 94),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),Z4378,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1265,(R (R Z5533 u38 38) u102 102),Z1265,Z1265⟩,⟨(R u44 Z2149 44),(R Z6494 u94 94),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3184,(R Z7645 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z447 65),(R Z4750 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R (R Z5719 u38 38) u102 102),Z1407,Z1407⟩,⟨Z2378,Z6747,Z2378,Z2378⟩,⟨Z3320,(R Z7850 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z710,(R (R (R Z4982 u38 38) u76 76) u102 102),Z710,Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5811 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z6972,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3939 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5154,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2001,Z6147,Z2001,Z2001⟩,⟨(R u113 Z2958 113),(R Z7355 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z275,Z4490,Z275,Z275⟩,⟨Z1298,(R (R Z5558 u38 38) u102 102),Z1298,Z1298⟩,⟨Z2241,Z6563,Z2241,Z2241⟩,⟨Z3215,(R Z7675 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R Z506 u76 76),Z4838,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1452,(R Z5748 u124 124),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6807 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3418⟩,⟨⟨(R u15 Z741 15),(R Z5015 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5836,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2706 49),(R Z7061 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4070 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1150 u24 24),(R (R Z5176 u106 106) u124 124),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2047,Z6301,Z2047,Z2047⟩,⟨(R Z3016 u106 106),Z7432,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5648 u124 124),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u44 Z2258 44),(R (R Z6641 u104 104) u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3247 63),(R (R Z7717 u94 94) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z576,Z4894,Z576,Z576⟩,⟨Z1499,(R Z5771 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2526 113),(R Z6831 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3517⟩,⟨⟨(R u15 Z761 15),(R Z5033 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1811,(R Z5858 u124 124),Z1811,Z1811⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7111 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3756⟩⟩,⟨⟨⟨Z163,(R Z4118 u76 76),Z163,Z163⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5463,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2131 u106 106),Z6411,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3093,(R Z7587 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u88 Z382 88),Z4690,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1389,(R Z5692 u106 106),Z1389,Z1389⟩,⟨Z2347,Z6710,Z2347,Z2347⟩,⟨(R u63 Z3268 63),(R Z7763 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6867 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3602⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5055 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1828,Z5991,Z1828,Z1828⟩,⟨(R u127 Z2840 127),(R (R Z7155 u104 104) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z979 20),Z5137,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z1894 u38 38),(R Z6090 u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2912,(R Z7336 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z233 65),Z4410,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1282,(R Z5540 u124 124),Z1282,Z1282⟩,⟨Z2153,(R (R Z6522 u94 94) u116 116),Z2153,Z2153⟩,⟨Z3196,Z7650,Z3196,Z3196⟩⟩,⟨⟨Z455,Z4760,Z455,Z455⟩,⟨(R u20 Z1411 20),(R (R Z5724 u38 38) u102 102),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6768 u94 94),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3326⟩,⟨⟨Z719,(R Z4991 u76 76),Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5815 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6979 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3998,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1053 86),(R (R Z5159 u38 38) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2022,Z6163,Z2022,Z2022⟩,⟨Z2981,Z7361,Z2981,Z2981⟩⟩,⟨⟨(R u86 Z285 86),Z4510,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1304,Z5577,Z1304,Z1304⟩,⟨(R u44 Z2246 44),(R Z6590 u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3225 u94 94),(R Z7685 u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z510 u106 106),Z4858,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1464,(R (R Z5753 u38 38) u102 102),Z1464,Z1464⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6818 u94 94),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3458⟩,⟨⟨(R u79 Z745 79),(R (R Z5019 u76 76) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,(R (R Z5841 u106 106) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2731 113),Z7070,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1156 88),Z5189,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2051 u38 38),Z6318,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u63 Z3025 63),(R Z7450 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4610 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1363,Z5659,Z1363,Z1363⟩,⟨(R u44 Z2262 44),Z6658,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u127 Z3252 127),(R (R Z7730 u94 94) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z586,(R Z4901 u124 124),Z586,Z586⟩,⟨Z1506,Z5779,Z1506,Z1506⟩,⟨(R u113 Z2530 113),(R Z6837 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3540⟩,⟨⟨(R u15 Z765 15),(R (R Z5039 u76 76) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1815,(R Z5864 u124 124),Z1815,Z1815⟩,⟨(R u86 Z2788 86),Z7117,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3762⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4146,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5504 u124 124),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u44 Z2137 44),(R Z6439 u116 116),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3140 63),(R (R Z7615 u104 104) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4714 u124 124),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1394,(R Z5705 u124 124),Z1394,Z1394⟩,⟨Z2352,Z6719,Z2352,Z2352⟩,⟨(R u63 Z3272 63),Z7768,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z679,(R Z4966 u76 76),Z679,Z679⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5798 u38 38) u102 102) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6881 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3616⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z5102,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R u44 Z1832 44),(R Z6018 u116 116),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u127 Z2849 127),Z7162,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 (R u18 Z986 18) 20),Z5144,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z1912,Z6098,Z1912,Z1912⟩,⟨(R u113 Z2940 113),Z7341,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z244,Z4450,Z244,Z244⟩,⟨Z1287,Z5547,Z1287,Z1287⟩,⟨Z2189,Z6539,Z2189,Z2189⟩,⟨Z3200,(R Z7657 u116 116),Z3200,Z3200⟩⟩,⟨⟨Z475,Z4767,Z475,Z475⟩,⟨Z1421,(R Z5732 u106 106),Z1421,Z1421⟩,⟨Z2401,(R Z6776 u116 116),Z2401,Z2401⟩,Z3378⟩,⟨⟨(R Z723 u94 94),(R (R (R Z5003 u38 38) u76 76) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1712,(R (R Z5821 u106 106) u124 124),Z1712,Z1712⟩,⟨Z2664,(R Z6998 u116 116),Z2664,Z2664⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4030,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2028 u104 104),Z6246,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2990,(R Z7392 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z300,Z4550,Z300,Z300⟩,⟨(R u18 Z1308 18),Z5595,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u44 Z2250 44),(R Z6603 u104 104),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3229 u94 94),(R (R Z7690 u94 94) u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4871 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R (R Z5758 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u49 Z2509 49),(R Z6822 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3465⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1789,(R Z5847 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2739 113),Z7097,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4098 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1162 88),Z5419,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2104,Z6334,Z2104,Z2104⟩,⟨(R u127 Z3061 127),(R Z7567 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,(R Z4652 u106 106),Z349,Z349⟩,⟨Z1370,(R (R Z5663 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2326,Z6670,Z2326,Z2326⟩,⟨(R u127 Z3257 127),(R Z7745 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1513,(R Z5784 u124 124),Z1513,Z1513⟩,⟨(R u113 Z2534 113),Z6842,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3557⟩,⟨⟨(R u79 Z786 79),(R Z5043 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u44 Z1820 44),(R Z5869 u124 124),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2800 u102 102),(R Z7126 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4170,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1242,Z5521,Z1242,Z1242⟩,⟨Z2141,Z6455,Z2141,Z2141⟩,⟨(R u127 Z3154 127),(R Z7635 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4733 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1399 20),Z5709,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2360,(R Z6728 u116 116),Z2360,Z2360⟩,⟨(R u127 Z3293 127),(R Z7819 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z691,(R (R Z4972 u76 76) u106 106),Z691,Z691⟩,⟨(R Z1627 u24 24),(R (R Z5802 u38 38) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6890 u94 94),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3620⟩,⟨⟨Z934,(R (R Z5106 u38 38) u102 102),Z934,Z934⟩,⟨(R u44 Z1836 44),Z6027,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2859,Z7295,Z2859,Z2859⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3849,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z965 u84 84),Z5127,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6062,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2882 u24 24),(R Z7321 u94 94),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4342 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1260 u17 17),Z5529,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2146,Z6486,Z2146,Z2146⟩,⟨(R u127 Z3166 127),(R Z7642 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4747 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z5716,Z1404,Z1404⟩,⟨(R Z2370 u38 38),(R Z6741 u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3316 u124 124),(R (R Z7831 u104 104) u116 116),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z704,(R Z4978 u76 76),Z704,Z704⟩,⟨(R u88 Z1649 88),(R (R Z5807 u38 38) u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2594,(R Z6925 u104 104),Z2594,Z2594⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,Z5149,Z1038,Z1038⟩,⟨Z1923,Z6130,Z1923,Z1923⟩,⟨(R u113 Z2953 113),(R (R Z7350 u94 94) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4470,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u18 Z1293 18),(R (R Z5555 u38 38) u102 102),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z2237 u108 108),(R Z6558 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3209,(R (R Z7670 u104 104) u116 116),Z3209,Z3209⟩⟩,⟨⟨Z484,Z4822,Z484,Z484⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5741 u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6785,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3399⟩,⟨⟨(R u15 Z735 15),(R Z5011 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1737 u38 38),(R Z5833 u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2700,Z7056,Z2700,Z2700⟩,Z3691⟩⟩,⟨⟨⟨Z88,(R Z4050 u76 76),Z88,Z88⟩,⟨Z1129,Z5169,Z1129,Z1129⟩,⟨Z2038,(R Z6283 u116 116),Z2038,Z2038⟩,⟨(R Z3013 u124 124),Z7426,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4584 u124 124),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R (R Z5623 u38 38) u102 102) u124 124),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u44 Z2255 44),Z6627,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3241 63),(R (R Z7702 u94 94) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4881 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1495 u94 94),(R Z5768 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2518 49),Z6828,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3495⟩,⟨⟨Z758,(R (R Z5029 u76 76) u106 106),Z758,Z758⟩,⟨Z1800,Z5854,Z1800,Z1800⟩,⟨Z2755,(R Z7107 u94 94),Z2755,Z2755⟩,Z3746⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4110 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1181,Z5451,Z1181,Z1181⟩,⟨Z2121,Z6347,Z2121,Z2121⟩,⟨Z3086,(R Z7578 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R Z377 u24 24),Z4678,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1381,(R (R Z5679 u38 38) u102 102),Z1381,Z1381⟩,⟨Z2338,(R Z6702 u116 116),Z2338,Z2338⟩,⟨Z3264,Z7755,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),(R Z4920 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1525 u22 22),(R (R Z5791 u38 38) u102 102),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2540 113),(R Z6863 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3579⟩,⟨⟨(R u79 Z794 79),(R Z5051 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1825,Z5978,Z1825,Z1825⟩,⟨(R u63 Z2826 63),(R Z7134 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3861,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u20 (R u18 Z972 18) 20),Z5134,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z6075 u104 104),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u88 Z2889 88),Z7333,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4386 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1267,Z5534,Z1267,Z1267⟩,⟨(R u44 Z2150 44),(R Z6495 u94 94),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3185,Z7646,Z3185,Z3185⟩⟩,⟨⟨(R u65 Z449 65),Z4754,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1408 20),(R (R Z5721 u38 38) u102 102),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2384,Z6764,Z2384,Z2384⟩,⟨Z3321,(R Z7852 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z712,(R Z4987 u76 76),Z712,Z712⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5812 u38 38) u102 102) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6974,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z3974 u76 76),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5156,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2003,Z6155,Z2003,Z2003⟩,⟨Z2965,Z7358,Z2965,Z2965⟩⟩,⟨⟨(R u86 Z276 86),Z4498,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u18 Z1299 18),(R Z5566 u106 106),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u44 Z2243 44),Z6566,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3217,Z7677,Z3217,Z3217⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4847 u124 124),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1454,Z5749,Z1454,Z1454⟩,⟨Z2454,(R Z6811 u104 104),Z2454,Z2454⟩,Z3420⟩,⟨⟨(R u79 Z742 79),(R Z5016 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1761 u102 102),(R Z5837 u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2707 49),(R Z7065 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4074 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1151 u24 24),(R Z5177 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2048,Z6302,Z2048,Z2048⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z7434 u94 94),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4598 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,(R Z5650 u124 124),Z1341,Z1341⟩,⟨(R u44 Z2259 44),(R (R Z6643 u104 104) u116 116),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u127 Z3248 127),(R (R Z7720 u94 94) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u44 Z578 44),(R Z4896 u124 124),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1501,(R (R Z5772 u106 106) u124 124),Z1501,Z1501⟩,⟨(R u113 Z2527 113),(R (R Z6832 u94 94) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3521⟩,⟨⟨(R u15 Z762 15),(R Z5035 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1812,(R Z5860 u124 124),Z1812,Z1812⟩,⟨(R (R Z2778 u22 22) u38 38),Z7112,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3758⟩⟩,⟨⟨⟨Z174,Z4134,Z174,Z174⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5464 u38 38) u102 102),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2133 u106 106),(R Z6422 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3124,(R Z7590 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u88 Z385 88),Z4694,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1390,Z5698,Z1390,Z1390⟩,⟨Z2348,Z6711,Z2348,Z2348⟩,⟨(R u63 Z3269 63),Z7765,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4959 u76 76) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5795 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6868 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5056 u76 76) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 Z1829 44),(R Z6003 u104 104),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u127 Z2841 127),(R Z7157 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z980 20),Z5138,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1896 u38 38),(R Z6091 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2920 49),Z7337,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4422,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1283,Z5541,Z1283,Z1283⟩,⟨Z2154,(R (R Z6523 u94 94) u116 116),Z2154,Z2154⟩,⟨Z3197,Z7651,Z3197,Z3197⟩⟩,⟨⟨Z459,Z4764,Z459,Z459⟩,⟨(R u20 Z1412 20),Z5728,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2398 u102 102),Z6769,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3352⟩,⟨⟨(R Z720 u94 94),(R (R (R Z4993 u38 38) u76 76) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5816 u38 38) u102 102) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6981,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4002,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u86 Z1057 86),(R (R Z5160 u38 38) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2024 u104 104),Z6166,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2987,(R (R Z7380 u104 104) u116 116),Z2987,Z2987⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4518 u38 38) u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u18 Z1305 18),Z5583,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u44 Z2247 44),(R Z6591 u116 116),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3226 u94 94),(R Z7686 u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4859 u38 38) u102 102),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1465,(R (R (R Z5754 u38 38) u102 102) u106 106),Z1465,Z1465⟩,⟨(R (R Z2502 u104 104) u108 108),Z6819,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3460⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1786,(R Z5842 u106 106),Z1786,Z1786⟩,⟨(R u113 Z2732 113),(R Z7071 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1158 88),(R Z5190 u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2052 u38 38),(R Z6322 u104 104),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u63 Z3036 63),(R Z7465 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4614 u38 38) u102 102) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1364,Z5660,Z1364,Z1364⟩,⟨(R u44 Z2263 44),(R Z6663 u116 116),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u127 Z3253 127),(R (R Z7731 u94 94) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,(R Z4909 u76 76),Z618,Z618⟩,⟨Z1507,Z5780,Z1507,Z1507⟩,⟨(R u113 Z2531 113),(R Z6838 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3542⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,Z5865,Z1817,Z1817⟩,⟨(R u86 Z2792 86),(R Z7118 u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3763⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4154 u38 38) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1235,Z5509,Z1235,Z1235⟩,⟨(R u44 Z2138 44),Z6443,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3151 127),(R Z7617 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4716 u124 124),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1395,Z5706,Z1395,Z1395⟩,⟨Z2354,(R Z6720 u94 94),Z2354,Z2354⟩,⟨(R u63 Z3273 63),(R (R Z7779 u104 104) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z688,(R Z4968 u76 76),Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6882 u116 116),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3617⟩,⟨⟨Z917,Z5103,Z917,Z917⟩,⟨(R u44 Z1833 44),(R Z6019 u116 116),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u127 Z2850 127),Z7169,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z990 20),Z5145,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1918 u102 102),Z6099,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2943 113),Z7342,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z247,Z4454,Z247,Z247⟩,⟨Z1288,Z5548,Z1288,Z1288⟩,⟨(R u44 Z2191 44),(R Z6543 u104 104),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3201,Z7659,Z3201,Z3201⟩⟩,⟨⟨Z478,Z4815,Z478,Z478⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5734 u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6777,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3380⟩,⟨⟨(R u15 Z728 15),(R (R Z5005 u76 76) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1733 u38 38),Z5827,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u20 Z2665 20),(R Z7002 u104 104),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4034,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5164 u38 38) u102 102),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2029,(R Z6249 u94 94),Z2029,Z2029⟩,⟨Z2991,(R Z7395 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4554 u38 38) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1317,(R Z5596 u124 124),Z1317,Z1317⟩,⟨(R u44 Z2251 44),(R Z6618 u116 116),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u63 Z3232 63),(R Z7693 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4872 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,(R (R (R Z5759 u38 38) u102 102) u124 124),Z1491,Z1491⟩,⟨(R u49 Z2510 49),Z6823,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3488⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1791,(R (R Z5848 u106 106) u124 124),Z1791,Z1791⟩,⟨(R u113 Z2744 113),(R Z7100 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3729⟩⟩,⟨⟨⟨Z139,(R Z4100 u76 76),Z139,Z139⟩,⟨(R u88 Z1165 88),Z5420,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2105,(R Z6338 u116 116),Z2105,Z2105⟩,⟨(R u127 Z3062 127),Z7568,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,(R Z4654 u106 106),Z353,Z353⟩,⟨Z1371,Z5671,Z1371,Z1371⟩,⟨Z2327,Z6671,Z2327,Z2327⟩,⟨(R u127 Z3259 127),(R Z7748 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4913 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,Z5785,Z1516,Z1516⟩,⟨(R u113 Z2535 113),(R Z6845 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3572⟩,⟨⟨(R u79 Z787 79),(R Z5044 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1821,Z5870,Z1821,Z1821⟩,⟨Z2806,(R Z7127 u94 94),Z2806,Z2806⟩,Z3794⟩⟩,⟨⟨⟨Z194,Z4174,Z194,Z194⟩,⟨Z1247,Z5522,Z1247,Z1247⟩,⟨Z2142,Z6462,Z2142,Z2142⟩,⟨(R u127 Z3162 127),(R (R Z7636 u94 94) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4737 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1400,(R Z5710 u106 106),Z1400,Z1400⟩,⟨Z2361,Z6732,Z2361,Z2361⟩,⟨(R u127 Z3294 127),(R (R Z7820 u104 104) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z693,(R Z4973 u76 76),Z693,Z693⟩,⟨(R Z1628 u24 24),(R (R Z5803 u38 38) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2572 113),Z6891,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3632⟩,⟨⟨Z935,Z5111,Z935,Z935⟩,⟨Z1837,Z6030,Z1837,Z1837⟩,⟨Z2862,(R Z7296 u94 94),Z2862,Z2862⟩,Z3842⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24678 ok24678)
