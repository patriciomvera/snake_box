import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s36284 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 111056580591624) (lf 57349)) (node (lf 8486285992611741450374) (lf 837755296490422288) (lf 891816086218522684) (lf 8486285992611741450374)) (node (lf 100344827939109294114947140) (lf 123157516910646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080990369708572840) (lf 891789698409218060) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 11476770955) (lf 3178845) (lf 7748542315054057996300) (lf 11476770955)) (node (lf 102816619585683) (lf 5637767184) (lf 9003002014245277368400) (lf 102816619585683)) (node (lf 133605361344659) (lf 138555109113976) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867109) (lf 860285396503117862) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537312389) (lf 119857706909712) (lf 9003001981259928535060) (lf 10537312389)) (node (lf 1548349) (lf 7896107269240841109532) (lf 1548349) (lf 1548349)) (node (lf 138003542139035) (lf 1008916274136842312) (lf 138003542139035) (lf 138003542139035)) (node (lf 70926889558125) (lf 1004423676336767044) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8117414157133615939724) (lf 16913031292) (lf 7674755355251759988778) (lf 8117414157133615939724)) (node (lf 98531217821732469624815622) (lf 8265069178910537269288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843877) (lf 1135030259721961556) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 666609712007053320) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597575) (lf 3162439) (lf 6789068428839538032652) (lf 1597575)) (node (lf 1400875) (lf 11677319184) (lf 909834882774548548) (lf 1400875)) (node (lf 131405532684431) (lf 12885590080) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930661) (lf 1098955282677751820) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887797112474035109892) (lf 3195245) (lf 990868891083964428) (lf 9887797112474035109892)) (node (lf 101717107957911) (lf 131948912214032) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672078421) (lf 864793388674187322) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147507) (lf 882798991828877354) (lf 8121147507) (lf 8121147507))) (node (node (lf 101165808402580) (lf 1008913529384468508) (lf 101162317971492) (lf 101165808402580)) (node (lf 1564735) (lf 9298167905236374257692) (lf 1564735) (lf 1564735)) (node (lf 68725718605909) (lf 9298167929425630068808) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975708) (lf 1098987168514957382) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269911) (lf 109962102145096) (lf 909824987169898546) (lf 1269911)) (node (lf 48933703852103) (lf 105564793733166) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892515) (lf 105012755791880) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 945837291111350280) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 7453232280287582666764) (lf 4630814725)) (node (lf 12617859212) (lf 13825064976) (lf 990899677409542212) (lf 12617859212)) (node (lf 62127843434513) (lf 688204) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 990873288258060308) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973581) (lf 3408249) (lf 7674692292762348781588) (lf 1140973581)) (node (lf 66524816023593) (lf 92369446043676) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108007568553951430) (lf 9150485886046581620800) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 882810542673657912) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 900827139535339566) (lf 111057922768932) (lf 12550627475)) (node (lf 141300197728417) (lf 123156577386536) (lf 141300197728417) (lf 141300197728417)) (node (lf 105181121531399715726983196) (lf 1117010363385823308) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2105595) (lf 114362027802704) (lf 2105595) (lf 2105595))) (node (node (lf 1319069) (lf 131952334995532) (lf 7453367412465659838520) (lf 1319069)) (node (lf 99740291233317385855918146) (lf 864786791604420654) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16443547845) (lf 108858027065352) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 936842186350477320) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133315338247) (lf 3342675) (lf 7674692288364302270476) (lf 40133315338247)) (node (lf 4362461201) (lf 105558217064464) (lf 936859779073704010) (lf 4362461201)) (node (lf 132506252353737) (lf 15033172052) (lf 132506252353737) (lf 132506252353737)) (node (lf 140753663541456) (lf 111057050353700) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161191059) (lf 3539327) (lf 7674755343157132083220) (lf 14161191059)) (node (lf 33539064487979) (lf 117658213859356) (lf 33539064487979) (lf 33539064487979)) (node (lf 12691900407449987498068) (lf 1135012667535818816) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8389615707) (lf 891820484734795844) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386186381) (lf 13826023502) (lf 8117414160427787976742) (lf 103914386186381)) (node (lf 97926681115943860034904130) (lf 900812289551695912) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1827035) (lf 8265105228598277226574) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 1099000918718709842) (lf 8658067569) (lf 8658067569))) (node (node (lf 1315106069256880132) (lf 1080981569252753494) (lf 936849884811231288) (lf 1315106069256880132)) (node (lf 51132458688581) (lf 8855364992568851546158) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175128745) (lf 14966161416) (lf 16175128745) (lf 16175128745)) (node (lf 3162411) (lf 936852081955274760) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 90119) (lf 3375425) (lf 114355115524104) (lf 90119)) (node (lf 2751782949) (lf 783718697226534928) (lf 9002956967253887303740) (lf 2751782949)) (node (lf 44535523139655) (lf 105565599039546) (lf 44535523139655) (lf 44535523139655)) (node (lf 1925227) (lf 945860934504169484) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 3318163) (lf 9002920912068589207564) (lf 11476885643)) (node (lf 837769598262853778) (lf 131948912148496) (lf 1098993765584666706) (lf 837769598262853778)) (node (lf 1089990970752647314) (lf 9150449851752004452406) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724918087124272316500) (lf 882796792805621798) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5838921751) (lf 131954482479120) (lf 936839987327189028) (lf 5838921751)) (node (lf 68723839311901) (lf 1008892084881031196) (lf 68723839311901) (lf 68723839311901)) (node (lf 138003407790235) (lf 7896134315027861192776) (lf 138003407790235) (lf 138003407790235)) (node (lf 68726792364093) (lf 1098986074036666436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270351) (lf 900827140743299136) (lf 7231952437086679138354) (lf 270351)) (node (lf 127008023060679) (lf 1080956277062533160) (lf 127008023060679) (lf 127008023060679)) (node (lf 942183) (lf 9150566962934502342742) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 882782497342062600) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3293511) (lf 7674512144379207122956) (lf 1597587)) (node (lf 10994736881380117200906) (lf 927837185984806928) (lf 7748569367438147846212) (lf 10994736881380117200906)) (node (lf 8781650092566125265038) (lf 131954281152576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429734148749317144652) (lf 860280997248581652) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 85771370446980) (lf 3285391) (lf 882786895388770324) (lf 85771370446980)) (node (lf 100617327796375) (lf 1008923970718318608) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327403610133) (lf 1008908577555447866) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986798647) (lf 1004423674591936554) (lf 7986798647) (lf 7986798647))) (node (node (lf 12349341846) (lf 878307491728326696) (lf 103361341259812) (lf 12349341846)) (node (lf 516143) (lf 783718699776720936) (lf 516143) (lf 516143)) (node (lf 68725718605853) (lf 1008919572671742028) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054572732) (lf 111063492919370) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1237135) (lf 109964249694280) (lf 8117504239017405317170) (lf 1237135)) (node (lf 44535120437257) (lf 11677630510) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 81370235961352) (lf 1990851) (lf 1990851)) (node (lf 3260685) (lf 101158828146696) (lf 3260685) (lf 3260685)))) (node (node (node (lf 107762072780933) (lf 3457359) (lf 7231925394598193938444) (lf 107762072780933)) (node (lf 96218744414351) (lf 15033171984) (lf 909835983628353606) (lf 96218744414351)) (node (lf 62128917192781) (lf 16107044940) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943791) (lf 1098959680724262932) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957261) (lf 3539321) (lf 846758101054357524) (lf 5435957261)) (node (lf 1405189058732695592) (lf 8264898035527627112476) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 9076798001593970114710) (lf 963875879145537600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 101161445818424) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698373275) (lf 1080959579020197934) (lf 990906273405468708) (lf 14698373275)) (node (lf 1153027620231119008) (lf 7379517376979811090472) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139103322218653) (lf 1117012562409111628) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 990906273606893648) (lf 2105535) (lf 2105535))) (node (node (lf 1843361) (lf 1080977171206242382) (lf 8117450199120411656248) (lf 1843361)) (node (lf 99740291233317385788735498) (lf 9150449847353957941294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 6912794663) (lf 122609505796104) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 891810587452260360) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605864921497911300) (lf 3473751) (lf 7453367388276404027404) (lf 79791760605864921497911300)) (node (lf 7583834153) (lf 1008911876090232848) (lf 945866979670638666) (lf 7583834153)) (node (lf 131956429430990) (lf 123159664394326) (lf 131956429430990) (lf 131956429430990)) (node (lf 7718199347) (lf 122609640030244) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 1335312) (lf 7748569341049868779540) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 138548935098396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 9150548936441364922432) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 1004413780731969604) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914654638229) (lf 14362001475) (lf 882796792335859750) (lf 103914654638229)) (node (lf 97926681115943859833552900) (lf 8265042157312772997160) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106390194929471084095537232) (lf 8855419053356566134862) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658034785) (lf 7248535640) (lf 8658034785) (lf 8658034785))) (node (node (lf 56628540203047) (lf 1008926174237950042) (lf 9002956965054864048184) (lf 56628540203047)) (node (lf 51132458688525) (lf 1116988373153251374) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712081637) (lf 666609717040283660) (lf 16712081637) (lf 16712081637)) (node (lf 3211569) (lf 891820483057057800) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 115454627168264) (lf 1106053)) (node (lf 2751782921) (lf 92364077334544) (lf 7453376426261984362564) (lf 2751782921)) (node (lf 100949364644900102929432590) (lf 117660227125306) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742763) (lf 122604942458892) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3473761) (lf 936825695555420172) (lf 1155085)) (node (lf 8929061901273685835922) (lf 963883575726948368) (lf 1098999263142838360) (lf 8929061901273685835922)) (node (lf 64327403610195) (lf 927841584031563830) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028069) (lf 105014501244966) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1761431) (lf 13087506460) (lf 1098971775351734308) (lf 1761431)) (node (lf 12685107357) (lf 963856087936303132) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029609626) (lf 981894675970031688) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 936857580520210502) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 778267) (lf 963877535526600768) (lf 7674728338052042227762) (lf 778267)) (node (lf 7896134315035445444742) (lf 9150548923247225389096) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892581) (lf 9150666042126304673878) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 76971719622664) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 882782497342259212) (lf 1409359877)) (node (lf 12550758539) (lf 1080959575597105168) (lf 9002947964452679057476) (lf 12550758539)) (node (lf 53331750412365) (lf 113263120072776) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 891794096455729172) (lf 1957999) (lf 1957999))) (node (node (lf 5301723143) (lf 3482023) (lf 1098959680723779604) (lf 5301723143)) (node (lf 9076653869361651925158) (lf 1008926169741606928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 9298276008120105762874) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 882810542271004722) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946378251) (lf 963877533915988008) (lf 945863679390810148) (lf 1946378251)) (node (lf 1564847) (lf 102265856147496) (lf 1564847) (lf 1564847)) (node (lf 68725987057741) (lf 117653516222540) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056879) (lf 990902975072010314) (lf 1056879) (lf 1056879))) (node (node (lf 8191210140627507527822) (lf 1008916280780783688) (lf 990889780731117618) (lf 8191210140627507527822)) (node (lf 12101460473106039078920) (lf 136351119769646) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7852630117) (lf 105014500835336) (lf 7852630117) (lf 7852630117)) (node (lf 3408145) (lf 114354578292744) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 7305739392490930634764) (lf 4764803079)) (node (lf 855780147877691534) (lf 100060658843664) (lf 936857581392625734) (lf 855780147877691534)) (node (lf 53331750363153) (lf 117661569302606) (lf 53331750363153) (lf 53331750363153)) (node (lf 8855513644349823500462) (lf 105015306240036) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 3391869) (lf 7674728321559367811092) (lf 1204243)) (node (lf 12416639145) (lf 9150368772665060474908) (lf 12416639145) (lf 12416639145)) (node (lf 53332287348809) (lf 1135012667535753280) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130805) (lf 882808887433527356) (lf 16712130805) (lf 16712130805))) (node (node (lf 51129237020685) (lf 13087719478) (lf 1098993765584617508) (lf 51129237020685)) (node (lf 614467) (lf 837761894768394280) (lf 614467) (lf 614467)) (node (lf 138553297944732) (lf 1135030259721961548) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056383) (lf 1098992666073096272) (lf 2056383) (lf 2056383))) (node (node (lf 352291) (lf 119859854393428) (lf 891813887195267128) (lf 352291)) (node (lf 981897982089117834) (lf 8265042160611307880494) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1892519) (lf 5906096136) (lf 1892519) (lf 1892519)) (node (lf 3195173) (lf 882806686598234120) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1138699) (lf 3277145) (lf 8117450174931155845132) (lf 1138699)) (node (lf 1369155862459121680) (lf 109956263641104) (lf 1098989367538155594) (lf 1369155862459121680)) (node (lf 50033618231379) (lf 131956025983066) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 120959097602084) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190509587) (lf 107215269134352) (lf 9002947938064399990804) (lf 46731190509587)) (node (lf 138001394393267) (lf 864776895462899740) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626072694859) (lf 9298167925027583557696) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315707) (lf 945863686705791044) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719763613) (lf 16107462768) (lf 936839987864404006) (lf 121508719763613)) (node (lf 1026930679425286276) (lf 92364614500392) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 106390194929471083827036192) (lf 9150666037728258162766) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050873) (lf 134155384815704) (lf 17249050873) (lf 17249050873))) (node (node (lf 100617059377319) (lf 1117012567442522202) (lf 990893080339775544) (lf 100617059377319)) (node (lf 44535388872717) (lf 9150593962542034059310) (lf 44535388872717) (lf 44535388872717)) (node (lf 16711983273) (lf 860280996711710732) (lf 16711983273) (lf 16711983273)) (node (lf 3359031) (lf 107758045659144) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 134148203937800) (lf 1597573)) (node (lf 31338833158153) (lf 1008898681950502928) (lf 891820485607211076) (lf 31338833158153)) (node (lf 131405666967751) (lf 138550948364346) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250187) (lf 105012756578316) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559941) (lf 3162467) (lf 9002956940865608237068) (lf 15944059559941)) (node (lf 30239992635415) (lf 1135020364117164048) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135158341) (lf 8043744286519220420662) (lf 64327135158341) (lf 64327135158341)) (node (lf 136355885498596) (lf 1004423674323501094) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14429642887) (lf 927848736091652124) (lf 882806686598234148) (lf 14429642887)) (node (lf 16980123837) (lf 8043744272225569259548) (lf 16980123837) (lf 16980123837)) (node (lf 53332555817037) (lf 8265123239698251857992) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224719069) (lf 122608834773062) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319063) (lf 1080969474624847936) (lf 882803390747803698) (lf 1319063)) (node (lf 1646665) (lf 9150666016837537234984) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 9150666047623862812768) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 846758097832804360) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 76973061996556) (lf 2483134469)) (node (lf 12617859212) (lf 12482723856) (lf 9002956971651933814852) (lf 12617859212)) (node (lf 62127843434569) (lf 131954818023496) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927759) (lf 945860935041040404) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745222791) (lf 3309941) (lf 828743701202665492) (lf 11745222791)) (node (lf 1515577) (lf 1117015860944044048) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 7896107289032050409536) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 97862910935090) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 11678277678) (lf 936857579513495588) (lf 10537361555)) (node (lf 8657575993) (lf 113260972589096) (lf 8657575993) (lf 8657575993)) (node (lf 51132995575837) (lf 138546787287116) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007711) (lf 122609103372362) (lf 1007711) (lf 1007711))) (node (node (lf 6509830173) (lf 13086916684) (lf 7305757431078695960632) (lf 6509830173)) (node (lf 14027399365) (lf 9150422825756193669166) (lf 14027399365) (lf 14027399365)) (node (lf 7852564517) (lf 101161445556232) (lf 7852564517) (lf 7852564517)) (node (lf 3293461) (lf 882796790993436680) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3195219) (lf 828739303156154380) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 864793387331960848) (lf 108858899628102) (lf 8781505959233624260750)) (node (lf 101553310987325458780586000) (lf 136353267253326) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194641) (lf 107764957872164) (lf 7584194641) (lf 7584194641))) (node (node (lf 5570453523) (lf 3359103) (lf 882786898073387028) (lf 5570453523)) (node (lf 16711688377) (lf 109961632350236) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769429) (lf 963875879145603136) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114361) (lf 105015977803836) (lf 16712114361) (lf 16712114361))) (node (node (lf 85837127663781805736230924) (lf 12885450816) (lf 134148204101668) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 8265006128515753967656) (lf 1663171) (lf 1663171)) (node (lf 778331) (lf 1008919572671791182) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 1004423677276291154) (lf 1958079) (lf 1958079))) (node (node (lf 1466531) (lf 136352529055828) (lf 8117477220718175928376) (lf 1466531)) (node (lf 44535388921925) (lf 1008901980485681198) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781927) (lf 120952655151112) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 101162317971464) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2885902347) (lf 3391835) (lf 7674737324360576057356) (lf 2885902347)) (node (lf 63225878470707) (lf 1008916274136809488) (lf 990906273405534288) (lf 63225878470707)) (node (lf 102158438020455122562727954) (lf 136354475212896) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 7248535588) (lf 16846315699) (lf 16846315699))) (node (node (lf 1243039678052057092) (lf 113260637044752) (lf 9002956945263654748180) (lf 1243039678052057092)) (node (lf 7010609527555859234970) (lf 9298023790048298139676) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003542139091) (lf 927851479636213832) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 107758515585092) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730829) (lf 16644333688) (lf 91266713583654) (lf 121508719730829)) (node (lf 56630151028807) (lf 1080956277062467624) (lf 56630151028807) (lf 56630151028807)) (node (lf 1013431976714698912) (lf 1135024762163740756) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17249018097) (lf 1098999263142862940) (lf 17249018097) (lf 17249018097))) (node (node (lf 100617059360903) (lf 1117015865977405536) (lf 7748515319844572790844) (lf 100617059360903)) (node (lf 59929625468997) (lf 109963377180726) (lf 59929625468997) (lf 59929625468997)) (node (lf 16174882985) (lf 860290892316508172) (lf 16174882985) (lf 16174882985)) (node (lf 3277113) (lf 936857579513495560) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90117) (lf 3178813) (lf 111057922768904) (lf 90117)) (node (lf 8486322021408760414342) (lf 864776894657298448) (lf 909830484728037436) (lf 8486322021408760414342)) (node (lf 100344237589254090412032012) (lf 131953610063926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117019166727536808) (lf 909832137485139980) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 13624254603) (lf 3244381) (lf 909804096448970764) (lf 13624254603)) (node (lf 133603213631667) (lf 117653516156944) (lf 1098992666073202768) (lf 133603213631667)) (node (lf 1089990970954113218) (lf 7379562420672666271798) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867093) (lf 860288695038050342) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85771907383428) (lf 123156241842192) (lf 1098959680724369428) (lf 85771907383428)) (node (lf 35738222026781) (lf 8043681221830785957916) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003407855819) (lf 1080973869248512072) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 107764958199876) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414155484147122316) (lf 878307492667850806) (lf 936842186887659562) (lf 8117414155484147122316)) (node (lf 98531217821735768159698950) (lf 8855364989270316662824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 876645) (lf 1135043453861691476) (lf 876645) (lf 876645)) (node (lf 17248821441) (lf 76968229961736) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1204363) (lf 3211591) (lf 6936642381429482881036) (lf 1204363)) (node (lf 58827831894059) (lf 864786790262095888) (lf 8117477227315245695044) (lf 58827831894059)) (node (lf 8781650092566125297862) (lf 117660629778496) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722662989) (lf 105013292859412) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9887797112474236461060) (lf 3244397) (lf 9003001976861882023948) (lf 9887797112474236461060)) (node (lf 135802102669491) (lf 136347495596048) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133264076821) (lf 8265006138411358617658) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147495) (lf 909832139498405930) (lf 8121147495) (lf 8121147495))) (node (node (lf 10738647188) (lf 878297596123529256) (lf 936852081955274788) (lf 10738647188)) (node (lf 532543) (lf 9298275991627431346204) (lf 532543) (lf 532543)) (node (lf 51133398294557) (lf 113255335444556) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606975676) (lf 936859779543466058) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1269903) (lf 109964249628744) (lf 9002920932959310135346) (lf 1269903)) (node (lf 44535120453641) (lf 109962840309806) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990891) (lf 76972189384712) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 81369766199304) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 7674593209172499939340) (lf 10000375941)) (node (lf 1540236) (lf 688144) (lf 9003002007648207601732) (lf 1540236)) (node (lf 53331750395977) (lf 14362001484) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194319) (lf 1004423673115541524) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973577) (lf 3424633) (lf 7748479269057321205780) (lf 1140973577)) (node (lf 1405158271937331240) (lf 7084306414808068325404) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 999917328870719638) (lf 9298059838636526469184) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528305946681) (lf 882806688410271800) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111123) (lf 107214061273134) (lf 1098989367538040868) (lf 14698111123)) (node (lf 869299194305118368) (lf 131952670539816) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 139103322218715) (lf 1135024762163740748) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 114355585351760) (lf 2105591) (lf 2105591))) (node (node (lf 12953329821) (lf 113262784577614) (lf 7674728341350577111096) (lf 12953329821)) (node (lf 99739700883462732043010058) (lf 7896071250339426730030) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927751) (lf 122608834625544) (lf 7449927751) (lf 7449927751)) (node (lf 3490077) (lf 93464394285064) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134926016521) (lf 3359063) (lf 7748479264659274694668) (lf 40134926016521)) (node (lf 7583834159) (lf 927847081589604368) (lf 8117504252211544850506) (lf 7583834159)) (node (lf 1080987069898670280) (lf 16107044948) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1990771) (lf 114355585286180) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 107212852920336) (lf 7748542319452104507412) (lf 12013723795)) (node (lf 33539064487963) (lf 123155772080156) (lf 33539064487963) (lf 33539064487963)) (node (lf 12691900403601495457864) (lf 8043744292016778559552) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8389615675) (lf 1004411581708681284) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230797) (lf 688195) (lf 7305793449980110340134) (lf 121506572230797)) (node (lf 97926090784102505085681668) (lf 7600959370658021179432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1827031) (lf 9150548944137946316878) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 120959097602136) (lf 8658067553) (lf 8658067553))) (node (node (lf 1368103) (lf 1080981571400237142) (lf 9002947957855609290808) (lf 1368103)) (node (lf 59928551710789) (lf 9150512897748741242926) (lf 59928551710789) (lf 59928551710789)) (node (lf 16711999689) (lf 134148203995144) (lf 16711999689) (lf 16711999689)) (node (lf 3195179) (lf 103359999082504) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155655) (lf 3408193) (lf 990906273405468680) (lf 155655)) (node (lf 31338833174565) (lf 11274616848) (lf 103361341489212) (lf 31338833174565)) (node (lf 61028197556295) (lf 109963645616186) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449976939) (lf 945832893937762316) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624369291) (lf 3375457) (lf 7748569336651822268428) (lf 13624369291)) (node (lf 1089973376620322978) (lf 136347495530512) (lf 9003002015344788996178) (lf 1089973376620322978)) (node (lf 8929206034056095482002) (lf 900819986133090358) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936101522781798484) (lf 909832139229970470) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1237139) (lf 136352529055760) (lf 91265370996772) (lf 1237139)) (node (lf 1423205656064114716) (lf 7896134290838605381660) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 9224371956933029675210) (lf 8043708267617806041160) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 1098986069003329604) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778273) (lf 107215269232704) (lf 7674692309255023198258) (lf 778273)) (node (lf 118210990497927) (lf 1116985074618368040) (lf 118210990497927) (lf 118210990497927)) (node (lf 942187) (lf 9298140915524447191126) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 891789696731021320) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 666609717912698892) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 95663149137936) (lf 936856480538820676) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 136352327729216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314408012) (lf 882810540257738772) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 3154255887) (lf 3408241) (lf 936830091722522644) (lf 3154255887)) (node (lf 135801968418983) (lf 1080981565829988368) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327672045637) (lf 1135009369000935482) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 105014769844266) (lf 7986667575) (lf 7986667575))) (node (node (lf 12349341844) (lf 107213658619944) (lf 891820483057057828) (lf 12349341844)) (node (lf 1581247) (lf 8264925063722461151272) (lf 1581247) (lf 1581247)) (node (lf 53332555767885) (lf 1080977167783411788) (lf 53332555767885) (lf 53332555767885)) (node (lf 1153060609204125884) (lf 111057050468426) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1564823) (lf 963880284506996808) (lf 9002947954557074407474) (lf 1564823)) (node (lf 48933166948361) (lf 117659421818926) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990819) (lf 12818087944) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 103358119837704) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3490127) (lf 7453286323483111211020) (lf 1105927)) (node (lf 131403384971431) (lf 16107044880) (lf 7748569368537659473990) (lf 131403384971431)) (node (lf 53331750395921) (lf 16643981388) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911055) (lf 1099000914557960212) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731785) (lf 3187075) (lf 9002857866071852417044) (lf 2214731785)) (node (lf 106115288719529) (lf 9297915703657241051164) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332287348821) (lf 1008911876090331200) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543863466033208) (lf 990893079467360312) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8043618171440365453450) (lf 1080971124630487086) (lf 114356457701412) (lf 8043618171440365453450)) (node (lf 1597507) (lf 819747496258879528) (lf 1597507) (lf 1597507)) (node (lf 138553499295962) (lf 1135026961187029068) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056439) (lf 1004423677142073424) (lf 2056439) (lf 2056439))) (node (node (lf 15101075617) (lf 1080977173353726030) (lf 882806689282687032) (lf 15101075617)) (node (lf 129207314800843) (lf 900815588086579246) (lf 129207314800843) (lf 129207314800843)) (node (lf 1958119) (lf 115461539381256) (lf 1958119) (lf 1958119)) (node (lf 3490079) (lf 936846584397053960) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205152082650513412) (lf 3490135) (lf 7674728317161321299980) (lf 9740205152082650513412)) (node (lf 7583637521) (lf 1080969471201902608) (lf 9002956974950468698186) (lf 7583637521)) (node (lf 1080987069898670280) (lf 131955757547606) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577896691) (lf 12818513956) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 1597456) (lf 936830092259754004) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 819740899189112860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 9150566950839874437184) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 936856480001851455) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682645) (lf 14362894422) (lf 882796793678037030) (lf 121506840682645)) (node (lf 125907571875973) (lf 8855337967672552390696) (lf 125907571875973) (lf 125907571875973)) (node (lf 106389051217826615441096736) (lf 9150566958536455831630) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8658034753) (lf 14966161496) (lf 8658034753) (lf 8658034753))) (node (node (lf 88858040197222780681601030) (lf 1008926176385433690) (lf 990893079266000952) (lf 88858040197222780681601030)) (node (lf 59928551710733) (lf 8855401021365870575662) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175112393) (lf 105012755988492) (lf 16175112393) (lf 16175112393)) (node (lf 3244337) (lf 909834881834975240) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1098993765584617480) (lf 1138821)) (node (lf 31338833174537) (lf 927833887449874448) (lf 7674737355146901635140) (lf 31338833174537)) (node (lf 114912858300615) (lf 123157785346106) (lf 114912858300615) (lf 114912858300615)) (node (lf 7181262891) (lf 990896930777956364) (lf 7181262891) (lf 7181262891))) (node (node (lf 15944059559947) (lf 3490145) (lf 9002947933666353479692) (lf 15944059559947)) (node (lf 1499191) (lf 981897974504865808) (lf 134148204101720) (lf 1499191)) (node (lf 48933972369429) (lf 963870381587398710) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461982863588) (lf 122606687289382) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282159251) (lf 878307490923020316) (lf 882803388063301668) (lf 12282159251)) (node (lf 16980091067) (lf 981870486714220572) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 1008916274136907848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245789) (lf 1004417079401119814) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 188431) (lf 981891934036115520) (lf 7748515314347014651954) (lf 188431)) (node (lf 8486430125394151096454) (lf 8855446054063609479208) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925349) (lf 9298239994716249522262) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 990868890009567240) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 909804095509135372) (lf 2483101701)) (node (lf 15772115115) (lf 1116988373152940048) (lf 945863679793578052) (lf 15772115115)) (node (lf 62127843434573) (lf 13422461000) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211047) (lf 909832138022010900) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301985295) (lf 3506545) (lf 7231925398996240449556) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 1080983764853276688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 900825483691229248) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 882803389875388466) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 1008898686447255592) (lf 107758045659172) (lf 3959660571)) (node (lf 1581121) (lf 105564391079976) (lf 1581121) (lf 1581121)) (node (lf 53332555702301) (lf 119852807913548) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056863) (lf 1004423676739420234) (lf 1056863) (lf 1056863))) (node (node (lf 1318945) (lf 1080973874818842696) (lf 1098976173398622258) (lf 1318945)) (node (lf 114912455614661) (lf 138550143057966) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693637) (lf 93464864047112) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 5905874952) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3260753) (lf 7453313345080875483148) (lf 4765048839)) (node (lf 1071961176664260774) (lf 963870381587218448) (lf 9002947965552190685254) (lf 1071961176664260774)) (node (lf 62127843385361) (lf 119860592590926) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 122607492284452) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3416479) (lf 7748515297854340235284) (lf 3422724115)) (node (lf 16711622839) (lf 100066027552796) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769431) (lf 8265069192104676802624) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775554745) (lf 105015977639996) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127537679366701088780) (lf 13087752250) (lf 120952453791780) (lf 85837127537679366701088780)) (node (lf 680003) (lf 7379562412976084877352) (lf 680003) (lf 680003)) (node (lf 138553499295900) (lf 1117024657037197388) (lf 138553499295900) (lf 138553499295900)) (node (lf 2023663) (lf 115461539430482) (lf 2023663) (lf 2023663))) (node (node (lf 417827) (lf 123156241842260) (lf 891813888537444408) (lf 417827)) (node (lf 1053955576127045770) (lf 8855337970971087274030) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911047) (lf 6376062984) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 891813885987192840) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2885787659) (lf 3293529) (lf 882782500026875916) (lf 2885787659)) (node (lf 1369155863667130384) (lf 927851479636181008) (lf 990902975944425546) (lf 1369155863667130384)) (node (lf 102158438020456222141603906) (lf 136354072559706) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 120952655151140) (lf 16577880275) (lf 16577880275))) (node (node (lf 1243008891726479364) (lf 109964249595920) (lf 945837291514511380) (lf 1243008891726479364)) (node (lf 103916399583387) (lf 864776895999770652) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961242) (lf 9150666030031676768320) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 945863680263340100) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386137229) (lf 16107044931) (lf 8117504232420335550502) (lf 103914386137229)) (node (lf 125357547602052) (lf 963862685006004264) (lf 125357547602052) (lf 125357547602052)) (node (lf 141302345474257) (lf 9298239990318203011150) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249050865) (lf 120959097733212) (lf 17249050865) (lf 17249050865))) (node (node (lf 96218610196615) (lf 1135026965952036954) (lf 1098979471933669432) (lf 96218610196615)) (node (lf 59929625501773) (lf 9150666020136072118318) (lf 59929625501773) (lf 59929625501773)) (node (lf 15369576617) (lf 860285394758287372) (lf 15369576617) (lf 15369576617)) (node (lf 3408183) (lf 990899676335603720) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 120953527566344) (lf 1138823)) (node (lf 3825541129) (lf 1080956277062172688) (lf 9002902928456405270596) (lf 3825541129)) (node (lf 114912858267791) (lf 109964048269376) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250155) (lf 76973062479884) (lf 16846250155) (lf 16846250155))) (node (node (lf 42333143965709) (lf 3195235) (lf 990868890010189836) (lf 42333143965709)) (node (lf 93696104730989123407855638) (lf 117653516222480) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 46734814781461) (lf 8855401025763917086774) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554908754148) (lf 1098983323579875366) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14429905047) (lf 107212853379100) (lf 891813885987192868) (lf 14429905047)) (node (lf 139101174472861) (lf 8265105201110486532124) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725987057755) (lf 8855419050058031251528) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719037) (lf 990900776048754758) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319055) (lf 1080971125838446656) (lf 9002893911361545863218) (lf 1319055)) (node (lf 44535120453701) (lf 9298239969427482083368) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925351) (lf 105013293342740) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 882786895388639240) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 1098955282677268492) (lf 4630618117)) (node (lf 1540266) (lf 12885426192) (lf 990899676335767620) (lf 1540266)) (node (lf 44535523123217) (lf 136352864600136) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449927727) (lf 945837291984273428) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892706439) (lf 3342709) (lf 7231970434992514236436) (lf 13892706439)) (node (lf 35737953558569) (lf 1135030259721961488) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038939215052822) (lf 8043681241621995257920) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781943) (lf 1004423675128807474) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 13087653934) (lf 108857557303332) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 11274977320) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68725718556701) (lf 981902372551442508) (lf 68725718556701) (lf 68725718556701)) (node (lf 974959) (lf 1098989372571549770) (lf 974959) (lf 974959))) (node (node (lf 4362346513) (lf 117660831105100) (lf 7674692312553558081592) (lf 4362346513)) (node (lf 114362699792580) (lf 9297996778346138517550) (lf 114362699792580) (lf 114362699792580)) (node (lf 6778560549) (lf 107764957872136) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 936839987327189000) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3227987) (lf 8117396131735627300876) (lf 13355901063)) (node (lf 4362461225) (lf 102259682131984) (lf 1098987168514900038) (lf 4362461225)) (node (lf 123709085573321) (lf 138552290541646) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577380161132323242064) (lf 107758515421220) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10134659219) (lf 3383707) (lf 9002893894868871446548) (lf 10134659219)) (node (lf 16711622825) (lf 10469605404) (lf 16711622825) (lf 16711622825)) (node (lf 66526426865737) (lf 1008911876090396736) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018041) (lf 103361341546556) (lf 17249018041) (lf 17249018041))) (node (node (lf 86322065875085) (lf 13087801408) (lf 7231925408891845099558) (lf 86322065875085)) (node (lf 1728707) (lf 8855301938875533361192) (lf 1728707) (lf 1728707)) (node (lf 778327) (lf 1080977167783460942) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 115455969452114) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1315073083908046852) (lf 138551552344148) (lf 909828287046959160) (lf 1315073083908046852)) (node (lf 51132727140427) (lf 1080959575597350958) (lf 51132727140427) (lf 51132727140427)) (node (lf 15503777959) (lf 122610311200776) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 882808885621522440) (lf 3162407) (lf 3162407)))) (node (node (node (lf 5033517067) (lf 3473755) (lf 891789697939456012) (lf 5033517067)) (node (lf 11289920815357227327522) (lf 1080973869248479248) (lf 114356457766992) (lf 11289920815357227327522)) (node (lf 102158438020456222074355730) (lf 138553498501216) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 134153237332004) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981046450943836164) (lf 113262784528400) (lf 990873288056700948) (lf 10182981046450943836164)) (node (lf 9224227824150620029082) (lf 900805692481929244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439131) (lf 109956800544840) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 122608700555332) (lf 2072701) (lf 2072701))) (node (node (lf 6936696433977169445004) (lf 16643981379) (lf 7231925411090868355114) (lf 6936696433977169445004)) (node (lf 98531217821735768226848834) (lf 1116985074618302504) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1153045214564941984) (lf 1008926169741606996) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018081) (lf 1099000919389798492) (lf 17249018081) (lf 17249018081))) (node (node (lf 127005875364007) (lf 1135030264486920288) (lf 882808886963765308) (lf 127005875364007)) (node (lf 51132458639373) (lf 12214435894) (lf 51132458639373) (lf 51132458639373)) (node (lf 16711753897) (lf 882810539720867852) (lf 16711753897) (lf 16711753897)) (node (lf 3359035) (lf 108857557303304) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3277117) (lf 1098989367538040840) (lf 155653)) (node (lf 8486322024707295297670) (lf 85767007469584) (lf 936852082492309564) (lf 8486322024707295297670)) (node (lf 100344827939109294114947084) (lf 136351656640566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117024664419893416) (lf 1004413776973873164) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 11476787339) (lf 3277149) (lf 8117477196528920117260) (lf 11476787339)) (node (lf 133602945163411) (lf 119852807847952) (lf 990907372917162066) (lf 133602945163411)) (node (lf 981902380672499858) (lf 864791189114060854) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724936103172250681444) (lf 860290894061338662) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1237015) (lf 123158389325840) (lf 828753594659684388) (lf 1237015)) (node (lf 68723839311931) (lf 8265042150715703230492) (lf 68723839311931) (lf 68723839311931)) (node (lf 120410684874907) (lf 1117002666804346952) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 107759388057668) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615890572) (lf 1080963977066709046) (lf 8117504234619358806058) (lf 8117414157133615890572)) (node (lf 118211393167559) (lf 963862685006069800) (lf 118211393167559) (lf 118211393167559)) (node (lf 942181) (lf 8265123247394833252438) (lf 942181) (lf 942181)) (node (lf 9482761497348356702400) (lf 747674506507681800) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1335435) (lf 3227975) (lf 7231790286609372577804) (lf 1335435)) (node (lf 10994736881380318601250) (lf 900815587817930768) (lf 909834884116725828) (lf 10994736881380318601250)) (node (lf 8191291231262545068174) (lf 119859653066816) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930637) (lf 122605478903828) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10537246859) (lf 3309933) (lf 1098955282677858316) (lf 10537246859)) (node (lf 101717107859607) (lf 138546787287056) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610181) (lf 9150449853951027707962) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147479) (lf 105014769680426) (lf 8121147479) (lf 8121147479))) (node (node (lf 101165808402580) (lf 11275624488) (lf 103359999082532) (lf 101165808402580)) (node (lf 516155) (lf 95668786282536) (lf 516155) (lf 516155)) (node (lf 68725718605901) (lf 963883575726948428) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513900345000124) (lf 1004417079669555274) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1564827) (lf 927851487487967304) (lf 7748569357542543196210) (lf 1564827)) (node (lf 48933166964745) (lf 11677564974) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 122604941836296) (lf 1925315) (lf 1925315)) (node (lf 3195149) (lf 1098959680723648520) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3408207) (lf 747674511205515276) (lf 13221601413)) (node (lf 1433647) (lf 14362001424) (lf 1098986069003436100) (lf 1433647)) (node (lf 62127843418185) (lf 14630469708) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194287) (lf 81371108990996) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140957193) (lf 3449251) (lf 846758099712180244) (lf 1140957193)) (node (lf 11511308769138242404392) (lf 756690504405811228) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1108007568553951382) (lf 927847081589702720) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926620893241) (lf 891817741928415288) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 12550627467) (lf 107214061338670) (lf 945870276460675108) (lf 12550627467)) (node (lf 1153027620231151800) (lf 136350717116456) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709890977949) (lf 1008926169741606988) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 122609505861712) (lf 2105583) (lf 2105583))) (node (node (lf 15100813469) (lf 963883583041880142) (lf 7748515317645549535288) (lf 15100813469)) (node (lf 99740291179273090748661770) (lf 8265006131814288850990) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927719) (lf 111057050353672) (lf 7449927719) (lf 7449927719)) (node (lf 3522845) (lf 1098971775351734280) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740061023700435124228) (lf 3408215) (lf 846753701665669132) (lf 9740061023700435124228)) (node (lf 7583686673) (lf 105558753935376) (lf 936859780415881290) (lf 7583686673)) (node (lf 123159329751240) (lf 16643981396) (lf 123159329751240) (lf 123159329751240)) (node (lf 7852679251) (lf 115461539381284) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 107213658325008) (lf 909808495837659156) (lf 14161207443)) (node (lf 67624059232307) (lf 131951865233436) (lf 67624059232307) (lf 67624059232307)) (node (lf 12691900407449987498056) (lf 8265105220901695832128) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8255135803) (lf 909834889686761540) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730843) (lf 1597524) (lf 7453367402570055188518) (lf 121508719730843)) (node (lf 97926681079912863791333380) (lf 900812290088566824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827023) (lf 9298122896727891165262) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 120952655151192) (lf 8658067521) (lf 8658067521))) (node (node (lf 30239724216359) (lf 1117010368419266646) (lf 945857082723811384) (lf 30239724216359)) (node (lf 42336231399437) (lf 1008901980485746734) (lf 42336231399437) (lf 42336231399437)) (node (lf 16711999657) (lf 134155384815624) (lf 16711999657) (lf 16711999657)) (node (lf 3309867) (lf 990895278289027080) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 114356457701384) (lf 155659)) (node (lf 22542605918217) (lf 864783491727163408) (lf 1098981670956761148) (lf 22542605918217)) (node (lf 100948774286038799349235726) (lf 12482871354) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8255283307) (lf 105012756414476) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624500363) (lf 3408225) (lf 936825694213242892) (lf 13624500363)) (node (lf 1089971177395601554) (lf 138546787221520) (lf 1098993765584830546) (lf 1089971177395601554)) (node (lf 51133264076883) (lf 7896107283534492270646) (lf 51133264076883) (lf 51133264076883)) (node (lf 13724936103172250566740) (lf 909818390569893926) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1237127) (lf 138551552344080) (lf 990883183660941348) (lf 1237127)) (node (lf 12953559227) (lf 8043708243428550230044) (lf 12953559227) (lf 12953559227)) (node (lf 8191345281055680184474) (lf 8265069196502723313736) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 1099000917779185732) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221207) (lf 927848738507571264) (lf 7305793456577180106802) (lf 221207)) (node (lf 127008023109831) (lf 1134999473396285480) (lf 127008023109831) (lf 127008023109831)) (node (lf 942115) (lf 8855446079352376918102) (lf 942115) (lf 942115)) (node (lf 3252619) (lf 909804095508938760) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 3424585) (lf 9002677717688710758412) (lf 1089541)) (node (lf 11745452171) (lf 963865983540641808) (lf 8117504248913009967172) (lf 11745452171)) (node (lf 1712209) (lf 138551351017536) (lf 1712209) (lf 1712209)) (node (lf 13429788191944845590604) (lf 882786897200971796) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5301739535) (lf 3441009) (lf 945837291111481364) (lf 5301739535)) (node (lf 135801968320663) (lf 1117010363385823248) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995510293) (lf 8043744288718243676218) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130803) (lf 93465736896554) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269787) (lf 927848736896958504) (lf 909834881834975268) (lf 1269787)) (node (lf 1564859) (lf 8855220874082240544808) (lf 1564859) (lf 1564859)) (node (lf 68725987057749) (lf 1117005965339246668) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 122609103208522) (lf 1056891) (lf 1056891))) (node (node (lf 1826967) (lf 981894683016511560) (lf 945853784188928050) (lf 1826967)) (node (lf 48933703852041) (lf 123156980039726) (lf 48933703852041) (lf 48933703852041)) (node (lf 8929278100447367282850) (lf 6375637000) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 107756703219720) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1543577607) (lf 3178833) (lf 7674647252368028483596) (lf 1543577607)) (node (lf 131403384971407) (lf 16643981328) (lf 936857580050448454) (lf 131403384971407)) (node (lf 62127843418129) (lf 16912449612) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911023) (lf 105014500835364) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957257) (lf 3219847) (lf 7305793440084505690132) (lf 5435957257)) (node (lf 12953526455) (lf 95667980976156) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 1080969471202000960) (lf 48934106603593) (lf 48934106603593)) (node (lf 13872528070710259286072) (lf 1098979471933562936) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1286173) (lf 1116999921649516590) (lf 1098992666072973348) (lf 1286173)) (node (lf 565315) (lf 819747496795750440) (lf 565315) (lf 565315)) (node (lf 123160135155868) (lf 1080987063388209228) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056431) (lf 114356457824336) (lf 2056431) (lf 2056431))) (node (node (lf 303139) (lf 1135020368882270286) (lf 9002893914660080746552) (lf 303139)) (node (lf 120410416439435) (lf 900815588623450158) (lf 120410416439435) (lf 120410416439435)) (node (lf 2023655) (lf 115455096930312) (lf 2023655) (lf 2023655)) (node (lf 3522847) (lf 97862440861704) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205152083120300038) (lf 3178841) (lf 7748515293456293724172) (lf 9740205152083120300038)) (node (lf 7583834129) (lf 1116998268757737488) (lf 990902974870650954) (lf 7583834129)) (node (lf 131956429430984) (lf 138552827412566) (lf 131956429430984) (lf 131956429430984)) (node (lf 16846332147) (lf 6376063012) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 107214597963792) (lf 8117504222524730900500) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 837755298235498524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626206978123) (lf 8855446067257749012544) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598971) (lf 936856487451033668) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638221) (lf 15033983072) (lf 7453376409769309945894) (lf 103914654638221)) (node (lf 125357748953282) (lf 9150485872852442087464) (lf 125357748953282) (lf 125357748953282)) (node (lf 106390194929471084095537184) (lf 9298140911126400680014) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657969249) (lf 134153237332056) (lf 8657969249) (lf 8657969249))) (node (node (lf 88859811084653856798556166) (lf 1080983768276009050) (lf 101162318233656) (lf 88859811084653856798556166)) (node (lf 51132727140421) (lf 9150548926545760272430) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175112361) (lf 76972189581324) (lf 16175112361) (lf 16175112361)) (node (lf 3309873) (lf 936856480001851400) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 120952453791752) (lf 1204357)) (node (lf 3825541157) (lf 92364614205456) (lf 891820484265033796) (lf 3825541157)) (node (lf 131405666967755) (lf 131953878499386) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 990868890211549196) (lf 16040943819) (lf 16040943819))) (node (node (lf 42332338626571) (lf 3514795) (lf 945832893468000268) (lf 42332338626571)) (node (lf 31339772796967) (lf 1008919572671741968) (lf 1098999263142969436) (lf 31339772796967)) (node (lf 51132995625029) (lf 1080963973643862070) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863588) (lf 990896932522786854) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642899) (lf 900827138327379996) (lf 936846584397053988) (lf 14429642899)) (node (lf 139100906021021) (lf 1008892084881096732) (lf 139100906021021) (lf 139100906021021)) (node (lf 1810525) (lf 8043744296414825070664) (lf 1810525) (lf 1810525)) (node (lf 139105067245757) (lf 945864779774967878) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86441664369572614215221262) (lf 1008911880586788928) (lf 882803389405626418) (lf 86441664369572614215221262)) (node (lf 8486466154191170060422) (lf 9150593959243499175976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990885) (lf 9150593986731289870426) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 76973061799944) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 936825693676011532) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 1135002771930857488) (lf 8117513256112264724548) (lf 8633913991695749628042)) (node (lf 44535523155985) (lf 117661166649416) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584211023) (lf 909808494965243924) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 3178869) (lf 7674647256766074994708) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 1135026961187029008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106587207) (lf 7600959383852160712768) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 1004410480989077554) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 1008913530189774888) (lf 107759387836452) (lf 6107144219)) (node (lf 4362575929) (lf 109962437656616) (lf 4362575929) (lf 4362575929)) (node (lf 68725987057693) (lf 123151745450060) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 111063493083210) (lf 1007735) (lf 1007735))) (node (node (lf 2214830097) (lf 1117002671837872200) (lf 9003001997752602951730) (lf 2214830097)) (node (lf 13490512069) (lf 9150404811357684154414) (lf 13490512069) (lf 13490512069)) (node (lf 7315693605) (lf 97862910623752) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 120952453365768) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3342673) (lf 7674674273965792755724) (lf 11208351879)) (node (lf 1071961176664260750) (lf 1080963973643681808) (lf 945864779305205830) (lf 1071961176664260750)) (node (lf 62128917192721) (lf 123159127523406) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211053) (lf 105015708942372) (lf 7584211053) (lf 7584211053))) (node (node (lf 5570207763) (lf 3506557) (lf 882786896731209748) (lf 5570207763)) (node (lf 12953526441) (lf 102265050841116) (lf 12953526441) (lf 12953526441)) (node (lf 66526426882121) (lf 8855365002464456196160) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130745) (lf 103360469073980) (lf 16712130745) (lf 16712130745))) (node (node (lf 85837127663781805736280084) (lf 12885426211) (lf 7248478244) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 864783492532666408) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 963883575726997582) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 115455096979538) (lf 2023615) (lf 2023615))) (node (node (lf 1368227) (lf 123158389325908) (lf 7674755362948341383224) (lf 1368227)) (node (lf 1053962173196812426) (lf 9150485876150976970798) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911015) (lf 14965997576) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 936849882931986440) (lf 3260709) (lf 3260709)))) (node (node (node (lf 5033271307) (lf 3342681) (lf 9002893890470824935436) (lf 5033271307)) (node (lf 1466419) (lf 109956800512016) (lf 1098989367538319434) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 138553095848026) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 122610311200804) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046450943836164) (lf 10939367440) (lf 8117513229723985657876) (lf 10182981046450943836164)) (node (lf 138001394393259) (lf 8265006121918684200988) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357895706) (lf 9298239982621621616704) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 1004418178778546244) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 16107724912) (lf 936839989206581286) (lf 121506572181645)) (node (lf 1630279) (lf 981877083783921704) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 1008923970718318676) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249050849) (lf 120953527591004) (lf 17249050849) (lf 17249050849))) (node (node (lf 127005338443943) (lf 1080987066810892384) (lf 7305793462074738245692) (lf 127005338443943)) (node (lf 51132727140365) (lf 102266795671606) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712081609) (lf 860288693293219852) (lf 16712081609) (lf 16712081609)) (node (lf 3424567) (lf 107759387836424) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 134148204101640) (lf 1204359)) (node (lf 12416524455) (lf 1116985074618007568) (lf 7674755369545411149892) (lf 12416524455)) (node (lf 131405532717255) (lf 12885524544) (lf 131405532717255) (lf 131405532717255)) (node (lf 15772246187) (lf 122604942622732) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887797105876965343236) (lf 3342691) (lf 76973062422540) (lf 9887797105876965343236)) (node (lf 93696104730989123407757334) (lf 119852807913488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158293) (lf 7379562422871689527354) (lf 64327135158293) (lf 64327135158293)) (node (lf 138555110105316) (lf 1098969576328912934) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 12416376981) (lf 963877533110681628) (lf 936849882931986468) (lf 12416376981)) (node (lf 16980091037) (lf 8265123215508996046876) (lf 16980091037) (lf 16980091037)) (node (lf 53332555816989) (lf 8855446071655795523656) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224522429) (lf 1004423676470984774) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1564833) (lf 1116999922857476160) (lf 891810588660383794) (lf 1564833)) (node (lf 48933166964805) (lf 100067235512366) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990887) (lf 107764958093380) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 891794094777597960) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 7231871351402665394188) (lf 2483200005)) (node (lf 1392780) (lf 13422362640) (lf 107759388000324) (lf 1392780)) (node (lf 62128917192783) (lf 138551887888456) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 105013293285396) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 3252619) (lf 7305757411287486660628) (lf 13892968591)) (node (lf 66524816023607) (lf 1117024657037197328) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164807) (lf 8265042170506912530496) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 105015306715186) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 864786796906020910) (lf 1098987168514752548) (lf 12550643867)) (node (lf 106115557171361) (lf 117659019165736) (lf 106115557171361) (lf 106115557171361)) (node (lf 68725718491165) (lf 1008923970718318668) (lf 68725718491165) (lf 68725718491165)) (node (lf 909407) (lf 1098989367538212938) (lf 909407) (lf 909407))) (node (node (lf 6509830161) (lf 119857706909772) (lf 846777890921480248) (lf 6509830161)) (node (lf 1663051) (lf 7379562416274619760686) (lf 1663051) (lf 1663051)) (node (lf 2007269) (lf 107758515421192) (lf 2007269) (lf 2007269)) (node (lf 3375389) (lf 91265370996744) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 828739304498331660) (lf 13356032135)) (node (lf 3154452497) (lf 1008908577555300368) (lf 1098987168515063878) (lf 3154452497)) (node (lf 132505178595529) (lf 14362001492) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194321) (lf 122608700391460) (lf 16175194321) (lf 16175194321))) (node (node (lf 10403094675) (lf 3441023) (lf 891794095985967124) (lf 10403094675)) (node (lf 1116998273120780456) (lf 113260167282716) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 66526963769417) (lf 1080969471202066496) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315284664) (lf 1098983325056270396) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914386186389) (lf 13423370312) (lf 7305757421183091310630) (lf 103914386186389)) (node (lf 1613893) (lf 9150449844055423057960) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 1135020364117213262) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 1098993770618060882) (lf 2105473) (lf 2105473))) (node (node (lf 1315106069458231330) (lf 981902379597906006) (lf 7748569360841078079544) (lf 1315106069458231330)) (node (lf 59928820162635) (lf 1116988373153185838) (lf 59928820162635) (lf 59928820162635)) (node (lf 16712081639) (lf 12818677768) (lf 16712081639) (lf 16712081639)) (node (lf 3211559) (lf 891816085010481160) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597722763) (lf 3490139) (lf 891789699281633292) (lf 9597722763)) (node (lf 11289920813158002606098) (lf 1117002666804314128) (lf 1098992666073038928) (lf 11289920813158002606098)) (node (lf 133605361377491) (lf 136355548954736) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 134148203995172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1243039678521843716) (lf 13086916624) (lf 81371108933652) (lf 1243039678521843716)) (node (lf 9224227824150619963546) (lf 7600959364060951412764) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003542139083) (lf 963880277192048712) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084845) (lf 990899682979577924) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8117288054694580748428) (lf 16644595832) (lf 7674728333653995716650) (lf 8117288054694580748428)) (node (lf 98530627489893313900199942) (lf 1134999473396219944) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9445746397716005126304) (lf 1135026961187029076) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249018049) (lf 134153237332076) (lf 17249018049) (lf 17249018049))) (node (node (lf 6715398561535624495238) (lf 1135043458626453624) (lf 9002893916859104002108) (lf 6715398561535624495238)) (node (lf 59928551661581) (lf 12214501430) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664420122824) (lf 882782499154460684) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3391803) (lf 108858899480584) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 945870276460675080) (lf 286725)) (node (lf 1384489) (lf 1008892084880637968) (lf 945859283089244220) (lf 1384489)) (node (lf 1695823) (lf 138550679928886) (lf 1695823) (lf 1695823)) (node (lf 1117024664285675688) (lf 936825694683004940) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 13624270987) (lf 3342685) (lf 909804097791148044) (lf 13624270987)) (node (lf 133603213598867) (lf 123151745384464) (lf 115455969394770) (lf 133603213598867)) (node (lf 1089988771729391762) (lf 7896071254737473241142) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936103172250681428) (lf 882810541465698342) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3691175943) (lf 131952334995472) (lf 882796790993436708) (lf 3691175943)) (node (lf 68723570860061) (lf 963856087936237596) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003407855771) (lf 927851480038883400) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329235005) (lf 122608700719172) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270359) (lf 878307492936286266) (lf 936842188229836842) (lf 270359)) (node (lf 113812943986823) (lf 1008898681950863400) (lf 113812943986823) (lf 113812943986823)) (node (lf 876647) (lf 8855419057754612645974) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 828739301008310280) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3260743) (lf 7453151215494289850380) (lf 1597579)) (node (lf 10994736874783047434250) (lf 95662612267024) (lf 9002920942854914785348) (lf 10994736874783047434250)) (node (lf 8781650092566125297806) (lf 123158187999296) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314408036) (lf 860278798225293332) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246853) (lf 3342701) (lf 846758097832935444) (lf 10537246853)) (node (lf 135802102669479) (lf 981902372551442448) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972254741) (lf 963872580610654266) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 990896932791222314) (lf 8121147447) (lf 8121147447))) (node (node (lf 12349259924) (lf 13087604776) (lf 990895278289027108) (lf 12349259924)) (node (lf 516151) (lf 7084333443002902364200) (lf 516151) (lf 516151)) (node (lf 51133398229021) (lf 981897974504865868) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606779068) (lf 945866978798223434) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1826971) (lf 109962102210632) (lf 936846584934170674) (lf 1826971)) (node (lf 48933703852101) (lf 113261375242286) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925283) (lf 105013292728328) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 91262015537160) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3440975) (lf 7674611223571009454092) (lf 13221666949)) (node (lf 3154468903) (lf 14630469648) (lf 909835982286176326) (lf 3154468903)) (node (lf 44535388905489) (lf 15033172044) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943823) (lf 1098983322371915796) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361882121) (lf 3506553) (lf 8117414150532183326740) (lf 44531361882121)) (node (lf 11511308769138242404392) (lf 756690504942682140) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1108007568553853078) (lf 105558754033728) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259515480) (lf 909828286174543928) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14698111115) (lf 1008913530592428078) (lf 114355115524132) (lf 14698111115)) (node (lf 1153027620231151776) (lf 138549740404776) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 139103053766813) (lf 1080983764853276748) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 990906280049344592) (lf 2105567) (lf 2105567))) (node (node (lf 1581217) (lf 1008919577168183374) (lf 882806687940509752) (lf 1581217)) (node (lf 99740291233316286277107722) (lf 8855301942174068244526) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7986798631) (lf 114355585286152) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 882803388063301640) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205138888510980100) (lf 3424599) (lf 7305793435686459179020) (lf 9740205138888510980100)) (node (lf 4362412049) (lf 963875879145439248) (lf 945866978328461386) (lf 4362412049)) (node (lf 131955422773448) (lf 16912449620) (lf 131955422773448) (lf 131955422773448)) (node (lf 7852679219) (lf 115455096930340) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 107214061027344) (lf 9002920916466635718676) (lf 12013756563)) (node (lf 67623924949035) (lf 136349911810076) (lf 67623924949035) (lf 67623924949035)) (node (lf 12691900407449987481672) (lf 8855401031261475225664) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16980599027) (lf 909834883244310596) (lf 16980599027) (lf 16980599027))) (node (node (lf 88521223348365) (lf 14362001443) (lf 7674728331454972461094) (lf 88521223348365)) (node (lf 97926681115941660810297348) (lf 7896107275837910876200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 8265123242996786741326) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 12818677848) (lf 8658034801) (lf 8658034801))) (node (node (lf 30239724199943) (lf 1135024766928781398) (lf 945857084065988664) (lf 30239724199943)) (node (lf 59929625469003) (lf 1080959575597416494) (lf 59929625469003) (lf 59929625469003)) (node (lf 15503794345) (lf 860268902083624972) (lf 15503794345) (lf 15503794345)) (node (lf 3326251) (lf 103361341259784) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 1098992666072973320) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 900812289282998288) (lf 9003002003250161090620) (lf 3825541159)) (node (lf 100949364644900102929465358) (lf 12482936890) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742795) (lf 76972190007308) (lf 7315742795) (lf 7315742795))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 8117504218126684389388) (lf 7453250302387237781643)) (node (lf 1089973376418857106) (lf 113255335444496) (lf 120953527566424) (lf 1089973376418857106)) (node (lf 48933972369477) (lf 9150485880549023481910) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028083) (lf 945860936248999974) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1499287) (lf 878297595318222876) (lf 936842186350477348) (lf 1499287)) (node (lf 139101174472891) (lf 8265069172313467502620) (lf 139101174472891) (lf 139101174472891)) (node (lf 9224371956933029675162) (lf 963880277192114248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 909835982755938374) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221199) (lf 107215269298240) (lf 7453367409167124955186) (lf 221199)) (node (lf 8486466157489772093634) (lf 8265105207707556298792) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 106994141370981130044981282) (lf 9298167937122211463254) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 936825693675814920) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3457353) (lf 828739301008506892) (lf 872488965)) (node (lf 15772016811) (lf 1008901980485435408) (lf 936856481880997956) (lf 15772016811)) (node (lf 44535523156041) (lf 13422395464) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429788193594314358860) (lf 1004410478975811604) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5301723147) (lf 3457393) (lf 81369766330388) (lf 5301723147)) (node (lf 7010591510958326464662) (lf 1135024762163740688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327672045589) (lf 8265123232001670463546) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 1098983323848310826) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378259) (lf 107213658685480) (lf 936856480001851428) (lf 1946378259)) (node (lf 1564855) (lf 100066832859176) (lf 1564855) (lf 1564855)) (node (lf 53332555767837) (lf 1135020364117164108) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 990902981514461258) (lf 1056887) (lf 1056887))) (node (node (lf 1564815) (lf 1008916278633300040) (lf 9002956961756329164850) (lf 1564815)) (node (lf 12101460473106039095304) (lf 131953073193006) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1876069) (lf 14965571592) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 108856349065224) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 7231952416195958210572) (lf 2617319431)) (node (lf 131403384938639) (lf 16912449552) (lf 8117504250012521594950) (lf 131403384938639)) (node (lf 62128917192777) (lf 13825114190) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040714415) (lf 105014769303588) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907356971112272592904) (lf 3375485) (lf 7453367392674450538516) (lf 82209907356971112272592904)) (node (lf 136902151184567) (lf 783712102170083356) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882133) (lf 1116998268757835840) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872528070710125068344) (lf 882810542942093372) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 33537050976269) (lf 12214362166) (lf 115454627168292) (lf 33537050976269)) (node (lf 581699) (lf 7084387486198430908456) (lf 581699) (lf 581699)) (node (lf 1135030266232520860) (lf 1117015860944044108) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056415) (lf 122609506025552) (lf 2056415) (lf 2056415))) (node (node (lf 319523) (lf 117660831105108) (lf 7674737348549831868472) (lf 319523)) (node (lf 1053962173398212802) (lf 8043681231726390607918) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1892551) (lf 122609640030216) (lf 1892551) (lf 1892551)) (node (lf 3178789) (lf 846777889042399240) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205152083120300036) (lf 3211609) (lf 882782498684698636) (lf 9740205152083120300036)) (node (lf 1369155863667130408) (lf 1135012667535654928) (lf 111057922883658) (lf 1369155863667130408)) (node (lf 1728595) (lf 123159932829786) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 14965997604) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 105564055535632) (lf 936830093601931284) (lf 1220629)) (node (lf 103916399648939) (lf 9150422815860589019164) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398212635) (lf 9150593972437638709312) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315739) (lf 936856481008582724) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682637) (lf 16107044899) (lf 891803991590617126) (lf 121506840682637)) (node (lf 109964384813188) (lf 927833887450169384) (lf 109964384813188) (lf 109964384813188)) (node (lf 106390194929471084095471648) (lf 9150593980134220103758) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657838145) (lf 134148203995224) (lf 8657838145) (lf 8657838145))) (node (node (lf 88859811120682653817520134) (lf 1080983770423492698) (lf 1098979471933505592) (lf 88859811120682653817520134)) (node (lf 59928820162629) (lf 8855446057362144362542) (lf 59928820162629) (lf 59928820162629)) (node (lf 16711983305) (lf 860278797688422412) (lf 16711983305) (lf 16711983305)) (node (lf 3162419) (lf 945863679390810120) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 7248478216) (lf 1335429)) (node (lf 2751766537) (lf 963862685005709328) (lf 8117459212916736180292) (lf 2751766537)) (node (lf 114912858300559) (lf 136351925076026) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943787) (lf 1004423672578670604) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143932939) (lf 3539297) (lf 945832894810177548) (lf 42333143932939)) (node (lf 31339772796951) (lf 1117005965339246608) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327672045651) (lf 1116992771199696950) (lf 64327672045651) (lf 64327672045651)) (node (lf 138555110105330) (lf 990883183862710310) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 12282159239) (lf 107212853313564) (lf 846777889042399268) (lf 12282159239)) (node (lf 12953559197) (lf 1134992876326518812) (lf 12953559197) (lf 12953559197)) (node (lf 53332555817045) (lf 8265105225299742343240) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067049149) (lf 108858027212870) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319067) (lf 1008913531800387648) (lf 8117450195821876772914) (lf 1319067)) (node (lf 8486466157489704943750) (lf 9298167911833444024360) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876163) (lf 9298167939321234718810) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 81366276538376) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 76971719819276) (lf 1409392645)) (node (lf 12684976269) (lf 12214255632) (lf 945863681135755332) (lf 12684976269)) (node (lf 53331750412361) (lf 123158724870216) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584210991) (lf 936830092729516052) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 3277173) (lf 7674674278363839266836) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 1080987063388209168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426781003799) (lf 900825484228100160) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880247) (lf 105015306551346) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 1080956280485314600) (lf 1098986069003108388) (lf 6107389979)) (node (lf 4362543137) (lf 11274911784) (lf 4362543137) (lf 4362543137)) (node (lf 68725718556749) (lf 131948912214092) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007727) (lf 111057922941002) (lf 1007727) (lf 1007727))) (node (node (lf 4362346525) (lf 1135017070347386952) (lf 7231970454783723536440) (lf 4362346525)) (node (lf 14027399367) (lf 837765193303277614) (lf 14027399367) (lf 14027399367)) (node (lf 7852564549) (lf 105015708942344) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 828753594659684360) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 7748461250260765179916) (lf 13355835527)) (node (lf 1071961176664227982) (lf 1116992771199516688) (lf 990900775847395398) (lf 1071961176664227982)) (node (lf 101553901350691461298487368) (lf 131955220676686) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8657969261) (lf 105015977410596) (lf 8657969261) (lf 8657969261))) (node (node (lf 5570256915) (lf 3539325) (lf 8117450179329202356244) (lf 5570256915)) (node (lf 136902151184553) (lf 105563585773596) (lf 136902151184553) (lf 136902151184553)) (node (lf 53332287332425) (lf 9150512907644345892928) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018101) (lf 1004423675799896124) (lf 17249018101) (lf 17249018101))) (node (node (lf 85837127663781805736280076) (lf 12886237248) (lf 134148203937828) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 864783493069537320) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 981897974504915022) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 990907373118521426) (lf 1958111) (lf 1958111))) (node (node (lf 1400995) (lf 131954482479188) (lf 909828285704781880) (lf 1400995)) (node (lf 8634058124478159274122) (lf 927837185985052718) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781959) (lf 120959097602056) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 101160975794184) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2885804043) (lf 3359067) (lf 7453376395475658784780) (lf 2885804043)) (node (lf 32439284424723) (lf 981894675969933328) (lf 8117513262709334491216) (lf 32439284424723)) (node (lf 102158438002440724053245970) (lf 131956428636256) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 12818677796) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243039678521843730) (lf 13086851088) (lf 945837292856688660) (lf 1243039678521843730)) (node (lf 138001260109979) (lf 9150449837458353291292) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733439179) (lf 9298276011418640646208) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 107758045659199) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730837) (lf 16643981347) (lf 9002956955159259398182) (lf 121508719730837)) (node (lf 47834058006599) (lf 1008898681950797864) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153045214564942032) (lf 1080981565829988436) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249050817) (lf 122610311331932) (lf 17249050817) (lf 17249050817))) (node (node (lf 100616656707719) (lf 1080987068958376032) (lf 7674728343549600366652) (lf 100616656707719)) (node (lf 59928820162573) (lf 105565330604086) (lf 59928820162573) (lf 59928820162573)) (node (lf 16712081577) (lf 828739303625916428) (lf 16712081577) (lf 16712081577)) (node (lf 3506487) (lf 1098986069003108360) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 666609713080860684) (lf 1335431)) (node (lf 12349415590) (lf 1134999473395925008) (lf 7748542345840383574084) (lf 12349415590)) (node (lf 113813078204559) (lf 113262583201856) (lf 113813078204559) (lf 113813078204559)) (node (lf 1126030764498567338) (lf 1098983321835044876) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9887797112474236461066) (lf 3178861) (lf 1098955282677694476) (lf 9887797112474236461066)) (node (lf 101717107957927) (lf 123151745450000) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133264076869) (lf 864793388137316410) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023543) (lf 882810541734133802) (lf 2023543) (lf 2023543))) (node (node (lf 12416458901) (lf 1008892084880695324) (lf 101160975794212) (lf 12416458901)) (node (lf 1135012671898730652) (lf 9298140883638609985564) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 51133398294605) (lf 9150593976835685220424) (lf 51133398294605) (lf 51133398294605)) (node (lf 139104664395965) (lf 108858899685446) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1826977) (lf 1135014321366990912) (lf 7674755359649806499890) (lf 1826977)) (node (lf 40136939708425) (lf 102266258800686) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892547) (lf 12818571352) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 936830091722391560) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 7305658327697637818380) (lf 4630683653)) (node (lf 12617859212) (lf 622608) (lf 1098986069003272260) (lf 12617859212)) (node (lf 53331750412305) (lf 13825065036) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194347) (lf 81370236518420) (lf 16175194347) (lf 16175194347))) (node (node (lf 927837190347636870) (lf 3375481) (lf 7453331363877431509012) (lf 927837190347636870)) (node (lf 66524279136297) (lf 1135039055815114768) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116066455) (lf 8855337980866691924032) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 860290895269298232) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698127515) (lf 878307492130979886) (lf 936859778536783908) (lf 14698127515)) (node (lf 141300197728441) (lf 119858042454056) (lf 141300197728441) (lf 141300197728441)) (node (lf 105181121531399715726983244) (lf 1080981565829988428) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 115457138689183988937637950) (lf 945870277333106768) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6510092321) (lf 123156241842252) (lf 7305793459875714990136) (lf 6510092321)) (node (lf 50033081294923) (lf 864786791067549742) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876165) (lf 122608700391432) (lf 1876165) (lf 1876165)) (node (lf 3391773) (lf 990883183660941320) (lf 3391773) (lf 3391773)))) (node (node (node (lf 891803995751956615) (lf 3293523) (lf 9002839847275296391180) (lf 891803995751956615)) (node (lf 7583686697) (lf 900825483422728208) (lf 7748569370736682729546) (lf 7583686697)) (node (lf 132506252353743) (lf 14630469716) (lf 132506252353743) (lf 132506252353743)) (node (lf 17248952529) (lf 111063492804644) (lf 17248952529) (lf 17248952529))) (node (node (lf 12013707411) (lf 3506559) (lf 9002902902068126203924) (lf 12013707411)) (node (lf 1531963) (lf 10469670940) (lf 1531963) (lf 1531963)) (node (lf 12691792317210438565960) (lf 1116998268757901376) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056315) (lf 891820491177246788) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230805) (lf 1597516) (lf 7748479278952925855782) (lf 121506572230805)) (node (lf 46734412161093) (lf 9298023796645367906344) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843423) (lf 8043744299713359953998) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 1098993765584724050) (lf 8658067577) (lf 8658067577))) (node (node (lf 10773348921001831055364) (lf 1008923977362178134) (lf 936849883469054008) (lf 10773348921001831055364)) (node (lf 44535388921869) (lf 8265069182209072152622) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175128777) (lf 7248535560) (lf 16175128777) (lf 16175128777)) (node (lf 3326247) (lf 909830483788398600) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10403029131) (lf 3539291) (lf 7674755338759085572108) (lf 10403029131)) (node (lf 11289920815357025861650) (lf 113254932774928) (lf 990906274479308880) (lf 11289920815357025861650)) (node (lf 133605092909203) (lf 138554572243056) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 134155384815652) (lf 2007157) (lf 2007157))) (node (node (lf 10537312403) (lf 117660831105040) (lf 1098959680724205588) (lf 10537312403)) (node (lf 9224227823600260169882) (lf 900805693018800156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733373595) (lf 981894675969966152) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727731888189) (lf 990899676537126980) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 8117414157133615939732) (lf 16912449603) (lf 7674737340853250474026) (lf 8117414157133615939732)) (node (lf 98531217785703672605851654) (lf 927833887852838952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153045214564843680) (lf 1080987063388209236) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17248952545) (lf 134148204101727) (lf 17248952545) (lf 17248952545))) (node (node (lf 8486322024707362447522) (lf 10469212176) (lf 7674737350748855124028) (lf 8486322024707362447522)) (node (lf 59929625468941) (lf 117659958689846) (lf 59929625468941) (lf 59929625468941)) (node (lf 1117024664420122792) (lf 1004410478438940684) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3506491) (lf 936859778536783880) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p36284 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x167437c52bd8bb64af29d8c4d90ad94ebe3bb8726a75b1e0c0e58346a757234446988aa86370c6c3bb8346a7531d9419d53a78aae1db422a856ea74b0294395805500554e8e1a683ef0b660d929d0c5b1273f00cc987539d80e64cba9cdc5b10e0a18b23dac6670952034c07c827d0fde1ed29ccc6e70ee21d6a9c6c78327194e5e36a86db0eb54e5625480f8a72701ec1135391845a08bc1ea47ef91961fba9c7c25f04d2288a9c6c55f039615fa9c5d38b0b7216d4922538ba26a16c489b5107842e0844883412b825648bc2db9282825716c42d99230824f049c0cc812aa71303ac245429b864e0a6a9c3c795102d4e1601a8364a7070d5c02b80bd072d4e0614f92bca6ff48ac1fc9278850b00ac089828505654df691583fd21194dee04183d0a6f304fc09d83d0a6ef115421e8a7e82a7155c2b7815326eb22343dfc8d30f7d4dce0e39371822204a2373c6e90dce16b29b7c6150ca108060ea8200a6db020c1e952bd83aa4af29b5c32b0efa0b3c1a4535ba6d248bc9ad921ca6d34da41f283e321214da693283fd20fd4d9e30c83d3079e009437785aca6cb3fb480683e31ffd4d8e1958348a6c316f436c85fea6bf1bac2a38726a6bb04d427a535b87d60f8c83544278aca02f4213535981060f529abcfed201a0ff47c753558ee21d6c37393538c3216b29a8d351245e0fec848535187f20ffc835534fa11e49fc1fe922ca69b203c449c89511254d2e18c8722a693043c0e382cd02514d1e372813705d54d1619686f5268718fc3ad53418ac20cb437b875aa657011c1b8532383960d2298ac67b01d60a320c2c66b0b5a1abc34c41838306065c0c2530d8b1e4cac31651bd8b92014c1c048a3841a20c60ef80690f3b1f443cac8cd0f391e4632286608f1316bc2df911f238e0734020878903c11e3602180a88f131f5c3ca881d0f1a1e248de478d8fae1e5440e87d50f2222dc3e9878d114616fc8e3834d223e01042de91ef23da16bc382883106d218b4986860f23ad20c62de91ef0b7e471c8f685af0b2e164c1f1931507f2475c8f5930d07aa4c5c27b866523c91e262df91c723da1e241f191d7262a20c47eb47898b7e471c2de91ed0f1241641a6911f008247bc2d793052172010c0b99323020520c62df91c7069a447c02085bd23de165c2c98831073e0ea48e891df08260f4a99fc04302e6040a99ec01b01514cee37d8550a6731dcc3905337a6321f4a99ac043266705d4054530d896212ac24c90b923d64794070930c906316bc2cb859306ce12ac24c883107a94cc638183ff0c594cbe01783f7018e0272996c82110294c362cb859509324c32995c89f11962262994c703095e1a2a993c1cd00720782992c60f0c514c8e1a6930506d242e424c80e123c94c863088628a63f0704092531d86ca18b498dc819263322f445153178e0a1a2a98ac3e307fa475c0419058906347ac27b91e48f13447c01c91ef039a16bc0f083fd069a16bc2cb85950f9e1f5c3c48795106220741b493050956126485c91eb23ca038424484e909ee475c03a860f078d4c4e35e811b05654c46062809ca61f07340f0530da3ca13dc244530b9062232c40a53098ca6119a983c0d501f14c162db803f09620da2981c49d01aa03ea980c5b903c14bfe35e811b09894bf61a9866501aa11e297dc0fb25f31f543dbc8a90f6d4bde3ea87910f6e03e297ac83111961e8a979c6d10dae1d6a978c04506e14bbe0a883ff01454bb63218660a5d7066c0cc82570ea60ad2974c64504ad4b9e36687f111b622fa972c6eb0a1d4b8e2af857e81bb0d6406e462f8ba208741528059040518ae31785830c554b8608f92df823a06c296ec60f07ce18b206ec61d011a0f4a06dc0dd01b606c2213c64f084d4b6e1988254a53f1594327842a8e57056c0b380a50362036c94f47298e521d04395529f83aa02a4015815b02ce4a7a959c1d925654b662b284268fbf4b040d847998f321f7a414c88910514b5e465883090431e24410484191622102965c35525951f8646587e0800f001c0018611044d4b5608881b090bb1e4442e48238b7e4b3a3c5c78b10454b4e41a88bd10b520e641c87e4a58f00d4019802f005a4b1c81892cf20694b4631688311196227a3eec8cd0fb94b3e1aa83b906e14b362de85bf226d4b2e2e0837284a30cc412848398f2a20e2964c7dd119a1f8a963c5bf20611f6e46587daa58b22443d9c8b10f654b0e08a81190055044e08b811300554b06086810b00550d1e1958346a57f1bac09f850ea57b017410152bb8ff6236c46752b981be0a3234ec7490e8a08b412a46978d3a165434b52b795462a7c2698a9aa56b0fe480552b381be19c414652b183824abe0878128a55704ec09f83d4a5534aa48ed83fd23814aa61f583e52395077e0e681dea5471d243a0813d05f524fe951899b11e2099449f52a3a546252c1308908a54b4aa495292ab255b340422a8a70a557113c21c8d28a5534aa46a68a8908a2340a954ca95254f34742258a7a952b110c223842f15294a96222844908663432951c26304da239a950c055253f01640d8529d84c609b4519529b808a0dca87ac0430205407e247849f21e93e5e1a684a706c53e0694d8f81005e00cc80f4f81a5363e5c01c8f80a53700c401b803d1f054a6694c909d07f64a3a94cc3fd07f2426a94bc1bf0675) (ReplayFast.packedGroup 6 0x89a1e4c351079115be2ab856e86f70d3c1bd4381869e0e0214ec327053907be0e781ee83db073c0f641eb839e07aa1e2c35107890ba619282e883bb07340ee427f83a609fa13dc1d304f521f6191929686770c8c19d4365869a0d92409c03f1f2d0d861a6836086d30d341b4447786a611da1bec34f06f90dfe1a7837e87070d3c1c1447386a611ca23dc35308f511d61a9847489eb156427a440f8aba103a3e3c8130f8d204640988109003204c4004195912a06523e1c8950f85212e44a884a900f225443e400f900e003a3ecc8070fb11eb640387ac8f43201c3d0479391121e4a439c88910e51eae44487aa90bf222442f48af916222ba424c8b1109120be458882e90cf2314433482d918a20b245bc8d311a121e64698878907f234c41f47fd91a61ff244cc8db11311e5e46d879690ef236c43b486391b6218a421c8db10851fee46d87fa8fe3236c3f848a9915222da442c8a9110921c64548870900b22a440247f991521fe2441c8bd1105214645e8850906b22f441a47eb917a1faa3d3c8bd0f4d21be466886e909f233442747e9919a1fa23e6c8cb0f991e1e465878690af232c42b473f91c21cfa44ec8df0e7d226e46e873e9133236439f458f9136163a3e6c8990b1d1f2e44e858e832b1f2c0ca47c78f9a06523cbc7c70329003e3cb800e8f271e4c007478f8f1e003a3c3c787001d07860e685b103c15126023837285d70c9417542ed864a0bb2279c55909e512e62ad84b88977156c25d440d8aba1032208c55d08210f0e1a883c2878f0d441e343c186a20f0223cc35308f115b62ab856c8ad3155c2b4456b8aae15aa80fc4a7203d4dde0df9376a5cb1584972457f8abe15fa1a4c1cb06914fb62af93eca5370d5494d53cb8ac64f2a9fac1d727e94f7e19693dea7d30d6c9f453818bb64e029d3c1bd274d4f0e30993c2a6f30d649bc537b86b24dea9c4c67b27114d661ac9358a60b0d3498253278b6a4c9a9a3c325268d4db61ac936ca37b0d3c8de532b86aa4caa978c35525e14ba619892e8a57f151c95f42538662094a12cc33104b110ae2b2842aa88f0d6494d437186aa0dc2285c5610a150dbe1aa836e86e70d541b9436d86aa0db21ebc35907ad0f461ac83d0879f0d641e752b983b24ae2212c5650849108e2b284228853159421442b1865e0ac215ac32f05690ade19782b689070d6c24142ff865a0bfa17cc32d05f1080e0ea820283ff07540ff420583aa0812144c1d905110a360ec828c89170d6c245448586b612120fec1d503f90e561ab83948993158c26444c78ac6131a262c56309890ace19782b28d3b02d434e429183b20a42145c1d905150a3e0ec828e846b075c11a439786ae0e5a1c9c35707250e3e1ab838e87230d5c1c843d386b20f4a1eac35907a912261ad84888983158c26044c38ac6130a1a2c32b06890d0e19583428af7157c2bd45138ac2144a287c5610a1d14362b0850c8a23158428852ab86b24aaa2bcc55f0af115de2af85768afb157c2be541986ae5062a09c2d328254f9e1ad93e68637070c18d52ff8ac64bfa98ac1d926294c4e197931290470114411462f83aa18baa22c047259550f62af943ca887026c625543da87a2932a20c5bd0d2950fe02a8200a87b15fc1358c7c84ab07f410185d504a950ee2e88202a873038408147c98f920652a1bc03f06cd1ee644487b901f150d6088812290d7225443547f5918a1fd2a19d423185550c611582f8a85b50b4615542f821e0b74093542da8462d12a15c1c1024550a609e817aa84f1a241b388b9903a22e2a12c0d3276d508e1338a4ca843071c1a3541fa77622e2a0ec055282e0802a0dc1c90251093e3ad824f0361506602e85db072d505e05c80b500550d9e1a68366a82b167c0108200a8270cbc359810f05654dde2ab876f0ad943ce2249376a1a743cc24884a9094a434a879d0f3093a126486a50f3a1e612c4919448786b6121aa08c13302a91f1640987c4a81f04dc372847109e515c62ab8570a81b13642678b8ea817174430154098c8218fc2d642af865e043c15754078aae1da49d886c7280b223c461c8c51185500e2ab81b90a5e15b2a00c5d10bfd42261f183fd21114ffe86d923f092648e29fec7430e961c829dbc34d007e03e49db8366890f19ec24353fb827602940bd53f98ee61c8a243c0eb090d4fde3b9934327ca16b29fac3590c3a16b29f9c55f03921dd42bd42fb865a0bea9f8c19727df068409053ed839215ea9f5c61100e6163c113889d0fcf201c3f353e981c212229f3c5610ac6120a9f2c5d90baa1d6a13ec1d304f94f8e249849b1fe12f261328bc8a7c30d6c0708486a7bf1bb417d53438ee64d0a9eec35b090d1e7e444879ea7b707542e881fe85fb0cb417e53d9865a1bb417e4181827a060212bc33104ad4f5e19581c306854f5612993d38c9a19242d64363869a0d8a114c1d100e608a22bfc4610efe15fa1a4c78306914f469e893d320e20f8c85053d3a7a24f4c1f09072a7a70f9c9e8d087210a0fe483453cf819203347c353cd8ec21c329e5c11109894f261f483e524814f1e01d93c0a78b065c0d08122a787074403d8228a78316cc1b4481d911220729dfc197034204a29dec0d5007a127497b9300a77722243dc53b983b2043407182030b3a0a329dbc81f0f77201c3dd53b587f20fec7ca53b38b36)) (q (ReplayFast.packedGroup 6 0x32043b985ed0bf21784373846527f2159405e875b25b619ac11785ac92ef22343df81b50b8625ec4bb83090c76055c60b812d026a08ac63986f705f94b566258ae718f2293463e846925aa534e1368c2aa5ab4b5464085c329914b5629993a711161fec1328bb1017a193ca518c17060e4b52a68c535299b1d8c2b754c98eee5082a62c22b0e821d1417e81a3294553061159495a9461d3417e52d58a6a04cca3c80910b8608fc1108265176208ac60b81330f631b8c17646a98ac64b522e1d4c10f622934a4a8a4d29821aa4a62877f038a170c97148bd916e202a2e1c6a9298207143bf857b2982117c62c80ad08c230ec62588bd18561aa4180897b0a2a15242a28c8118e631943b286e1077e0d7c1308311182e04dca35887b10fe21dc42088491002233c2008403081e103417682eb0e1a4ee42e194c78cce4ea245ec7b1117a5302a62c6a90382293463c94c7299a5312417c82f1121531635494c518560c7464094c104c22ec43b781bd0f620c044be8979189614c42b78897102221f415c87910d3a53240b980a725820482a64c5f90bda4d3c99594c8a99b531c3548a4d18f25314615831d19020c4460b86e3298209845d8876f037a1ec44be8979189614c42b7888b0ff6191418094cd25d24b6c0f98221045a08dc176812d02fa533e08080ff0055533605e94cb8bf21192a64d3f102f9531e3548a4d18f25314615876f037a0c0428a81770ade225c40894bb10f9531618b86a8a9835304526489d90962272a61c8670975530663e86a904da0c5c61554bf8f06526aa5ec04506dd52ee15c8126a92b5254625549f889a312aa21c7d9103d1aa6526944318f21aa4a4f877315ce0c6461581b70626305c180826117621e4462594bb0a723192a5dcc4b0136117c62c87730266055c3de8877039251ac63994b98a8615eaa35c6e5077e13d2a21d3eb0d520c4c60b831918562b9ca359442a96f08bc30f54438ede2b9c09981b7060215bc44687bf288552d615c8120a96702cc2085443a886055aa4fcc7d0d520c64a4f54b18f02526aa52c6f70a25526e0e3949aa93b154c28846a9a94a31f45738c81293a31e429a876303720c0452686a918560c7c625844b013615bc130888d112e2ec43df88110c8a056446f94a301de0ae4a57c19b03520482a56c37727ef1aac08484ba8d5314d43b181b9060225ec4bb830d182e4fdc31dc6e302660c9429a87630372155c445888d0ff61efc45b82ed05d605540ab870f0e1a4ee403986110cce034c04d8629113e1f843f787cd044e09f4354863b113152965738c81293a31e4a528c4aa957043c15954a58a6a1d8c0dc8301089218942b7888d116e1c3c3718c17061a527aa36c63528d95276a4e87b1294a30ac18f8a4d04c22ec432294a9a946066c32294a3016a06a4115864504a6087409094a78f1a08f2143c6f102820a1c17f54a58f6222f619582d51179527663e949d0f06527aa51c22b25b55276a4e8c7ca9434c5417f549da93a527e615826d149952763d881cb29370b549b154998e1e525e3e288d6a92b111c2fc8c3aa8c71134526542d826e1b9417647b1a8c61ec4a165493826e13d2a2dc2350479514e110823ca89f066ca26c1a902451ec618b87b118f23204a268ae703721d8c29a945b0add51363d8944d18f150f6a29856e8f63518c3d8942ca867174410047b199024e345a29433168a50f4a278c4b149a118461d845f18b202b43d8831715cd1ec603183010a7a06d404d80cf0f621efc0ab8133182e0c34a195491838a15242be543da87a312aa47c1c525c550f6a1e8c3b088e2932a46c13f0a21522e31a840ea913176c1ca54878dc213d2a42d327266e18b2a3cc1b928f1520e0a486f70a2152061c2842928ff1d4c263547d85da088496d544f98fa513c5a2547b8a925182a3cd3a728ef4dd40ab547581de048aa39c10f05b951c69a6856ea8df043c092546d815a103aa35c533189551a60ab93750add518e5a294631499519e3758510a8cb1e1c40a546384ce0c646155461838a15ea279c1350dc211c427947af90861ebaa2fc64525b5517632792daa8b722343df888b0ff60c041868c1702661b8c17681570442024411e54598b7e0db2a2bc7b30f81515642e881aa8a71c3ca28c8b7111950f6a1e8b4486930cac1a4543d839250f2a27c26b149951369f58a4ca8972264445543b8f2e222aa18c1951139509e2db9426a83b0e14263540f8dc2232aa03c7630a6a15b29ffc0b504a14fde2b793eb8896312a9eac64504a54f264008896a78f03ac33d828ea783004400e8102a77b191411b8252a7731c342d8870ea76307549fb53a580864e929aac35926a9093e198824ea75307449f54285865e0a1298ec34d263909560ea8254a72b0754a1d539389b2501a9c8c33127a91ed60e987b482a706e40a948a38066228a9c7c1d528394e1686993fea6cf00c49ca535d8ed24ec2977c03725dd4ca62d89328a6a316e498b53318b624cc29a7d351269d4d0e1969430a6471564a07530187d64f22975c3fd278d4a5e37493429f2f09ac9c748e1821e4ee246fc323275123760e693bc91b70d349e048d9869a4e12469c613272523463c08660919b0d649c848cb8ab24d72462c19d25d522f63bf9322916300f498048958b724c3a444c35926cd076e0e681da844b0744112422783a2) (q (ReplayFast.packedGroup 6 0x117c9a3553f864a1b8c44c553d98360c14605553ba886077aa9cc1d703aa094aa9bc47f099119d633c86748e1f1b8c38753438056505c9a15535807a076aa99c09b036a055aa98d2db04ae08bc0fa85acaa5f0724088857b0e86131aa8ec1a10a25539e05994e6a9c706f405694e30ae121a6056886910c6212444584110e6254721a1c1c7068554b6035952b8f3a077aa94c04f006a01ac9c38362aa4f052437b850ea9871d8ca6155258ef61b72098c77b28c1025e04b813102ad0bae09986e305d54f6618993d8aa471aec15b55218a320efc2189262aa3f0c5c1a3551d837a11442b8551b8d56042414e551585ae5452894c53502ad3f9e89482171fcd546629e93eaaa2f16ec1b35451a8a21c42a8ac77d26c54fae18393eaaa274b0c2635477837204d428e94770ad9540609983070dc654029c9c6832725544619286e30c6a2262a87c11b099149ce35286c8a4474f44980922307fa49caa86c0e901ca06c2a85d26f213a0f9491e5299a53248ea6b7cd6f157210c454b4d6f889610d46b75509865a04f40d85507827a0bf2a82c7410cc1540e32780bd0851524608494908e570c5439555018ff60bb2a7fc6e5292553f6a7d8a8b08a23412a7dc4310896110c53946078c0e2ae455e84491515366609e93de8c0f181c22584551aa5181e6cc844d1a9d181630285910c0d25ee09e897a919b193c62c80bd04ae23340f981f5072a10aaa7cc1090d5606543fb829a83f302e40fc8256a9cb53940a18288a9ef119ca4ac64f292953d612881a9056d539698a94e5051553ce3c1857aa9e30c5c9d654ef83721124a6854ed8dc21c3aa72c6790a1d531e29694c6a9c7103ca6fc8491121536606f8288a997046c26354c7a79a51449d354c38ada514438654a9815a02ac5f1543d8ec650f2a4fd41704ad52661ad83590a19525605e8256a9231aac14d547ba986211aa31c2cb26c645863a1874522c15176a4b8156a8471f0c3ff53eb82661b8ca4c8156a68708b496d520d82225072893c1f104a609443a99126a2c307c412b912783520ad263ec30d268531e61158c59817a5172625c09d18771eb440f4c2b8f261f92526cc2b14990a5e14b9463189530ae6158c7d052e10b48938c590c8630ec63c877f0cc1449e14b84351895418619694e49fcb483486284b123f532067f29161041a449a632c5d7072930ee9f582969857527c14b4c17a58204a25d8c5930b461a62140c23105012d1643c888c95cf055c3e1880e8b87510c1b3429795ce30ac52682970b86508c1368261168a31f45d88c73190241846328c17060a30ea632c645298a198261dc5c3052e312c2fc85ed18764bc48fb835f18c9418614b826d18fa09845d88c731902170ca778c17060a41840628fe0a8f31dd4a4853478efe4b8a76bc1c102f531ce3b9879095cf293457385c329c631f49eb826b29bd2b9e57385c3284231f2573ca4d0b864eb463c8ae704ca2ec476b80912686305c0998c7318954d0ea62822b068e065c0cd94949daf09945d885c3275a31e4a778c170266312c04d8c738a6651e42e1830729923202602c88b0ae10a06140802a92fb1dd4a3d497b84564f623d8c1330f6125e609c813b0055233e08884c68f630c1c3d84801851e52aa3efc87910891cae09e93d886f308d41204297852e29342e1897d12f21cac0e293ad1856099c1368261168a31f45d894a90efe118422f864518b202b42bd8c3b189632045d885c3275a30ac4bd85150a8a31cc632869706be0de460b813d268608aca778253014e05d40f8836f262a4e121bcc3bf0dc21d94182813728d621ec43f88771082212440088cf08061004206934705da4ee43868379298d1cae52682970b8625f44bc94f329c630ac1338261168a2ec419886450e5632043b985e10bda17e4373846527f21594602472b8b860a5ca7994e3185629341338b4504c22ec44be897929ea029c3ef872b182e53040cd94f08e570a5ca798a4d0b86538c6158267168a09845d88c790ede536462594ed0ade222c3fd94f50fbe029c322833112fa1b8c1828ed7299602f497492db0e5608840e0817f025a0bb2a65c5c3052e53cca718c2b149a099ca658b448fbf0294053897d12f2058c0b783310bf211942b280bd0fbd53d62e18242a9e7293414b85c318fa09b41358c2b168a0b549eb54f1827a4d0ca60817f01be505aa77c22b047153b62e185310a323204639877326bd53ae35a875aa9d30efca73c63d081d539637882fb0ceb19d43ad54e3838653863c08346a9bf0b545a254dd901e224c2b854c1827a5302a6dc03b014153662e181bb037a30ac9d68c78a5ab186c11a49778dea0bf214bc97718962b9c52685c312fa25e49d68c2b25aa31f41338261168a2ec4a548c810a7a0a5aa54c64506621dfc2af85ed0bc21b9c9fc8c058eb6202e3358698852f29345738c4b12ee4b5463e85c3275a30ac22f8c5904c22ec43228267168a02b42ae809b036a0a5ca548c16852f0c2419181330dc6534c3de87bf0ff61e5c40582eb05da237c14b8221180a07c412954d78456528c0d193d8a9a704cc1818156a5ab170c9d694d292ef29344bb8b4525aa099c61552d5a5aa170ca10c781284153560da94d10c770c1c31d497798962b9c63c8533149a026c0da85c312fa25e496a8653296230ac3b7856f04c22ec4198864512ee) (ReplayFast.packedGroup 6 0x4bde97b93269e133c24430485f90be22c2a87c11109854d661fe8364a5a31af4a874e578b26164420983931cab006c1e94e0980824c3a6fcc0750c1e0fac96883c49beb00e40198f889be7036413f8e9b261d082e1058df2852f16ec02081de8417082c6fc82231c260a5c6f88e57093e383214bce130ea206941de85112a86382424a935884470cb419581771ca9082e2dd8041261e1f3c3eb87d30fc2207498c82232b3e37c41058e0d1c320f8c30783650c52136c36c8296841701042dd930f0f9e1f843f782232b3e37c496b87db0d0a37d414a820b2b6209f42c585890cc619a40f78e09001256b2ad8c685001a002c06c81ef1c12161c33795ada7d213a473d83c6ab3f0b849e18e031c1a127c2478e131c12566e337959789ee4fa2111c0410b764c3c3e787d7103a0d3411180410b760da473d8df0ab03034c07c55738ed60cec70f86c8a61b16e433381df04fa3a6e3f787ce9cf70f8c70c4e6581a64bda72bc5bb00820d3472b4e5181b2394272bd30f04461f3a72ac71f063d3946334847884471a140e7832d065e0cc45fe8c0f175209e41114e4f87c6183c31647cb8d0a073c196833103d2079c3e587870c1201c411a4e239c661a1270fc8111191328606b8e511cb237ac74d8e1f1c46566c72b8e590d0a0cb41988ca11c9e0b8473d4ca19cae034c6504e1f865a3a6c72b80d71ca239646f58e1f1caa399472782e10d0a0cc473dc247173d39960218e57069a5614ad58e5f1cee18242c985a30b660f8c732930d1cf653e636c86989ccb1d2433386691cf6399407093e90d364d7c081530d8d0a073c3a88749065e0cc433f87050e462ecc98681e9180d200e3f7880299435614ad58e5f1cee18241f185b319413a6e74d8e58a6b313ac62f4e9b9bd63a6c73b85b31cd61a146d5956b009e0eac10895809e131eec07c4e9b9d363994196832b2b3e39c40bc831f0e3e39ec2588e2301c243d274dc48f1cd538e62c995969c57017c0154e1f9ca21a1414a82b90d0a078c197821f041e2cba06bc0d71c3d328601f832d06560da440f88190f764c6407d862d06122efe1838ca0976f0cb4198832b177e0c145db4e1faaa60cb4197828929b20a2c0118e1e9c530edc2fe4e1f865a168c19882351c9e399472c8e2309361a1412383311751379e3ed81ec81af09d406b85bb0b723c2206bd5af1c56035c70f8e2b2b5e035c6f395531c12010477895b081af38a406b4e338412077a714d5531c52126c25895731eb938a60208ef103be1f5c9dd8e29029a03f2714c32d065e0a246d3c015004602a26cdc369263618a206bc32d065e0a2caa98e391d3655cc7238665093209d434283310656168cad58e2901ae08241238b29178228ac2fb826d17cd035e2d195ab1c5216542ce8d9b00821a140e783210412091c0ef87cf0fae1f4c3f087db10ae20743f588d306ce38cc1cc93590bfa13a4329847908e656b41388da70016035c0dd80c329f207aa70fd5731c3d56c6ad881de9de308243424e2bab5e3bc471555b1893a035497b5317893a199498b4ef1aaa63bc446e82751e1156be196832f29b1088e0f482230f9956b6123826eab570cb4198958cab531a140f1821eab4f0774ad2d3370c51568ead187ce9b43368401a802f1bf536866dd803b1b4137c66f895851c05568e96b83c4aaeb19bc9ee4685aaea1a12ab5c041006a36aa762c07300ea3a7cac28ee49d8300d41b3938700d136de197833127b60874760832f06624f6c10e8db72ad63b141cf8e55008216ec2e882050096081ca9655a19efa12ac7b9559f893e39aaacec26d04ca2f02acdc4a71cd556660a68552a84b12c4a1255978b461a52ac0d58106cd565633793e0ab27170c0ef559180a201aa784c32d065e3c2474a8eb0ab1f08d411d558d810208d2ac5c17904755626039809cab0f54ec1b2556f80a255baac2c32d0662560e30e808d0469560640f957f8f4201aaabec0332a5955d60d5819d065e0cc4aba93daaaf700441b8557980220dcaabbc59b07a555d610e8128aae70cb41978e94aae32174413556f8f3a01aaab6c4072611217e42f87d6a9f753ec54a8d0d086a29e2ab5c32f066255a62ed805d0409559e2df83b9265555963e787d70fa64b5c3d59319078a02742208628aac716fca24556180ea1f5c3d580a0aabf104c06e555d89ee4d62aadc07b0c260f1aaacc0750141555e2e0929aaaab19bc3495553865a0cbcaa8c0eb0cf60a42aa7c5bf253552d698c86269d3706ac0ce94b49d2b19c41454e4d86063062342c6851c993a4603980a09d1f05d4743c083015108a6170861104511e9e3d387d28d0b1a147438def8b7e06ac0ce8db186e6011c09146858d0a36c401982070b76077c3eb881d1d220eac1b38def06c93a2e3378e278b7a1a626f7c4a7091e127c2528e271d1e3a5474d80e10cde4fa427b8e8b07ca37bcaa6c17521e9552e56b8ad5060a2ba2aa3c03d2a8d55262e78394aa8f4bdc0ef4e85a61e3a0e3448e8191521f52342c32f0d0a0cac5fb8b2f0662096c5ce46859c9a36c410b832f065a067419595450356048ca6c8e811d0636c436c8e9b0cce39342dc80331d221b045988b3303be1f5445486890d0a128437d83051d2a3a140bb831eaa8b06ac0ce8128aa8719bc9f45541835606740914e83865e0cac52682dd1d060af415f8b32a68f)))) (q (q (ReplayFast.packedGroup 6 0x48641d2923cada70e7c1d59258ada30b3410151298aae1f1489456cf885a4b8ab66c375098d056629a94d126ea0562b65c4b12bf95b26a0c938304a15b1e1c980b904a15b16b5c805d0c9e5972b61c00106c95aee62b8a4b087e31da5c9c7f12a352e0e5c196bb17255b0602c82029f4f086c1078fa6a07344d481c83e522815a56b4a913507e240e2b5fd6bf2d820eb41d38facad8344bc1d58fb0ad7f3ecc8a383a9226534fe6a984d31a7d33566668ced08623352b5ec14905fd5aee2188b78ad73017410056af80b25aba885cfb30422442ab5bd6b7067523267d888c9225d5ade70f86ccad6b1a9c9ae56b38c5e06c2b58c3e311b14b2616a82d90c0907b696481ecad5f0a9410156a98086048a7d7d6a92d5e3eb41ce8faead5f0e941d5912aad5b06fca6e56ab83924b8ab54cfb322660e7c89d48c9873e44e2417c82f0ae10a764108380830f22fc46487f110220a740c3833aad4f06fcb51537786ee12ea9a6d377269a21f2a6ec76f29ba21f2b52c64f08d1512e372944aad471374b50d4050ae15a7e0f895d4ad3b105406e569b8f5656ea051c6a70d99027e0518003013d5a6601a8069270e2362456c65b0d9a230c4565697912222bc32d5033a06644b41f59030a0670ff41f19032ad2b0fbc1fb9030a4eb491493a83e521495a4e20a936cad23199c069827ead1f03ec00680a0ad1b034cb1c40ed827203b29d2c1d52749593e019964eab4f16d4ad34df38cd237ca97bc03925ed55961ee9564a68754e49a15531a7a654c2a82c74d2a090a162d48284a63b16cc98e56738d6a59ca105c0d7041557ae10b95eaa5f700e497d535d8ebe4d72aedc3e32bb521a621d8868a9c710fca715129837244a2b3cc4a52cf1592e0dc964aabfb16ecafe568b8072077ab44c03d03bd57fe01d95fe9c9f16cc72754e9816653a2a60c311298151ae09b946a89e7148c27956838b765a0ab43c78126c5595608b9654ac2b14e4b0a55d5821e5752aebc6432bad37d60208df4aa6f1ad4a9b42eb860e0baa4bdc31312f553460dc94d0ad0b07249b852eb869a4baa469c1d111a521f63b7887ca57f158495f568380820d92981c49d26055a065b7843f16ed59fe039967d8c22089ab3dc3ab094e0d9ab3cc5b707560d9ab3bc4f707a959d60bb8102ace716ac2d492c300560e2c263567181b6040aa65c6bd299559be2e585cd0eb5547e0e1951ea6bb13649ae566d810201f496d54ef8ade537c20854518eda1894a2894eeacd7008c00a816f015159a609f850eaccf07142bc56658ea61d3433e9408acc7167c2cb85fcacc359841d483a3242959867fd839b1fe1597e30a83d6acbb174c1c9565b8eb21d4c2b18119098e596602b81b0952b2a54b2c8a87087634a2b2cc451086e29fab2bd65708a2113c2218a88acaf595c55b8445150d595e22984471a9959560fb82b4aca702b421f840caca3594406680c91f21594680480c52119593e106952baa560192105c20b1bf5593633a828eac9714742b6564986062b8ab23c6470b5959163a692d8ac8702b42208635082153ce0e594f2ac83022c27f83d4abfb0104afe563f8e8a1d3439055d98efa5762b1ec519274d51f609681a328f94f9e24984a9094e3c349f38ef4ac7706e40ab54d3836e534a695c3dd081234aa981c03d260558e6333827cac6f4dec7965635970a134c5c356338ce21a52aefd5df162951de3b49476ac6300041b35605aaae58129ecc22b27b158be2198b80ac5b20a43eb562ba5f25892b14c29f2571589e06a849301f1589601e80f8ac471f440ef55938082564ab10c1d1048e234ab0fc7a110555876027952c8f8b1f1439f48a3809e228ab05d2d7078930ee61d8364abc7157c2b0960b2bc5586e2b185652af60e4244ec71f0d3513be44e841089db13bc2769430ac33157c2b284649d27158c2b28e9328323c62b0bce9928323c72b0ac55f0ac2148c2978d44ac2719c4b08c0df051d583e2dd8e08ac1b15842b2937aabc7555c2af819f034e1584a2295e2ac171c7c2a5541f80a617241bf53038cca507c981560990ba1e3aa02d4050d99581e1f1860f10b6217441a881b078e000c46d56058e9e1d1c2af85610a9615340bc8722ac07311cb00cadb0a3a3112affc3e506d157f61b494431c1157ee2b085652bf3023430e83d6abef19c414755ef81de57baafac5610aca0f441e780130b260dca058c7310add02be05780b10f0d4e262b18561271154ee020953b06d1507ea0f868aabe706b40cf8128abe3137c4378816abdf06b40cf8122abdb061c2b855eb805e0314af4d52b00dd579e26a84dd09b635d2af2c5630ac257829f3c66f27cd578e0bd854cabc30384242538986b64e22aefcb170a362c4aaeec58106cd576e3078d9b8b66366aaecc1c705b24d8aa44c05d2911575e22e8428a6bb155c296868326ba501436455d585a20ad2ae9c05303d9574630086030c864e5aae7c5d12b61559603a860f2ac957362e78392ab9755c423955c98ace154aae3c6eb0a154bee0a792fb261d22c60e688b0ab8b18741ea55c38fb24c9aae0c31d048556fe2c583c8aadb183c1f583c52ada18a2adec0c52b7701d41f5809cab73152c09f8552ab6f152c2a995b5827e144a1e2c0750c1e0f12ad9c07507d6028242fc1cd10bd56c614f8202ab5b1bb439143c587d60f12acfc29f0519) (ReplayFast.packedGroup 6 0x81c5ec975f2f761124bc9918384da09945de4bd9880e2f64b7496bf083a460abddd7b32f231964bc8579f802e0094054405f870e017a185c70906155de63a9977905665e7ca0457b99fc6031483257b79fae03348ef57b5a6da5dec066977caf6748ac93d91470b66561a99ec01126795ec66d3828eaf23405c0669790af5f29ec5e9cbd304c232fabd6d6e92d7e1074b2b9182ae171d343a9970aaf57183cad357a9826658eabd3c311047d5e96118808e905f0224bc443af905e0eba2d3c5a10b4e1942678c76b0675328e57a8ca3060e33c2bd1cc09184a2b5c192944aa407419490197a187ca47eabcfc029051d5e0e1f290d885030a04bc19788af3b19c4146579bae6e30a2b5bc7690ed633b257cc76b2d6d2bc6578862515f15e663a6823705f65e22bc8d155247a16ecbc857978b6a5e560288831806620c2bc9d00924f6451c8ef85b5114608748b8577b9f66400480b8ff10b6a5deaad1c0592eb94e6e028804f22dd460e804922b24f6498493e80330c1e0f8cad181df00f61f4c8c19319046e4e6c9024bd9889e11145ec826319955e4680b9155114645e264dc6a50d4e326abc7c78924e55e3691d901524af0e7c92b578ba432405abc4c61704695ba6b3096e920115e1e2de9272af0b16fc939545b8026516abc1c023051d5e062e9838e83ef007c00d801103ee044c02f577fa1c243bc1f190d0aefb451c93d924d24c2402491585b5073e5dee1f19586aef359541425513a8c6544ab24d64918255dae0eb823c99d30edc6744e2b8b6a57a2674cce90eb21d343ab87452cde19442d392c1024604a406d821d1c555d7e65e976b1a39336666c975f09aa133c65b4cd599aa5de4669843319955de621e8449198905660dc8158aeef1d643a687570e8a59bc93985930ca151de6138c2528ee2b5abbad6b515a55dce41587a100d91b2e9a6887d0a2a2034b1f88c30d9514a629e85291a895dc63528bfead3316ccb4c576f86062e7ab9bcae506063052674c59f2e6d32266608ce919ae51ec644575d8eb21d343ab87452eb95db630a83d2aed7098c5e8576998ee098c5d655ed8d4a211a9bbc1bf2e85211e1bb8411108e210c433888b2bda4ddabb3c07f00fa06c2b40d681142610c450857658022004c05f5763943210dc50944bb80ae0e4a0c9c6a506ee064c25d57618a662dc2b7ac7450ea6233cb7a857aaebf33042668cde99b333a465c84db19b15bd62e996f4aebb4f94102575b887602b4b8b575988fa1322babcc1f18365d046115755851e0adaba9c68315bd1b2e33f86caac970dd4264544b8aae512cb2557518a62146c622574faa7e222aba6c69725255d2e2998152ae930ae410f54f583ae07540ec94f482371d4cb2a93130236597446284c8ae8f197497157459f76085c8845743886e0ddc2b894df29655d06059843728f55c760e4857f0c82190c3a28753119e15ecb7ad6f52e395cfe0de843f0ae1387e10b8fbc91bf06dc18488df1c3e5cbab9ec59d0b461942401c80306155cd63ac874d0eae1d4ca0493b103ae0764b9a573b90fa1a94a9f8808ae730acc158811704015cd6b9a82b6868f065c1a341558a760552b9bc5a50ca15cd60d082feae6710642635731a78e4bfab23c5cb0bfd49ce2e585fc980b192cb234869837e1dbc15e84d30ae249cc447472f815a0ddc43484110976210c3978c04ae5f1d7c34186c8ae5b10eca3d50f7a1ee123c86c50dda1aa43741cf8fa2ae57072ca8a5491a3da471c1fe9058a4e7230ca48867f24e52e4e5c988beae53131426081190725518e1ad8357098123160ec835b0cf616b2165c2cb28c607c44625727857a028aa48c6ab02121d343a988670fea5242b92c43b015a51eaa48c4b9292211bc13a867c8d9f19bc34c46cb8d9e1cbc36557238e3e1a5ab90c37529dd5c7e0e4857eae3b0e3c1c99435003a596c0af8102ae3713541bb809b20f55c6604d906eae2f1354a3d45698ec615a2b8ac6830e195b3608896ccae2702fc0d857118372280a2b4c5310ad158eeb1d856aae1f11bc289570d87fe41bab7cc4c72df21302a74d46b0fbe53a2b85c51303421322a3dc10928f5525e370813502ab1c34a4b8154ae131a0c59d42e98dc60ba2a3dc3770d5651ea388c8b70e215a8e35396a28e231d7c34187109453151ca4648c191821b22396ca29086228ba176c72d05d95c1e353953e97bf5c145ec843517bd5c1621f844b17ad1ebe3d780ceae07072c2bf570182360adab40c56708965a02b7fc5330136423ab7ec109097158ee9ba963aa8f751ec20856fb8a6a0c249a648ad8ece22b2b7cc11509115bde1af853920e15bd60088392a8e31dbca38887c918322dc46056f38eda15c2b78c76d0ad15bbe2a185108327064c20852a980820da2928d25120191c4629b8710a0a74aa482e904f07c6414ab76c5bd0b7e3fdaaf4c0332bd15bae0288064add349341cf922aadcf17241c156e587c6236aad1c04107c6568c0ef56e382360ad26f3cde70f9d5b8626d86830d9d5b7e525843b18ad5b763a2949aadb718440038628ab0f0104ac354b5a96a1f4a003c89f114e1f843ec800703bd4946917839f24a14b1696280ceaba71724ae952e7a5ce546ab6cc84b0821588e3f49622adaf06dc18488deadab5434244558980725624b69c7a703bd3ff690c90171ffa0e747fa5219ada6)) (q (ReplayFast.packedGroup 6 0x28e08d86510146043ca0d44b781d6122219cc5430e41046e05187530ca259542e5863117ca17b432e863f0c86046c1c98a672956289446297b706722fac52643398376098419c84b7175a2e8c5d58ba708a21a940568846896f52a45f78bed17c62f54a7e83770e5e211c25b924a97d7309c60d8ba11846307c3b481bd2e85299e051865117ca190c08d8631144a2faa511ca6d14be288c5318a6914ce02cc21b87692bd92fae5268a49147628f45108a41148a1da49bb4949863e08ea328c745129228940e492e30cba19445f549498e8a32240e4974712911e663cc8bf699ab2e8c5d38bab2e4a2e724a4cbe1129132264a48be10bda32245268cbd0c8602443a687450c621d4c60f8c271742256c4ab8bf7015a1da421f94090d4e5d5cb9f8111111e222c61088c310861b1c208867f0d060dd461684c927f21c8423e830102f251da65ec261057a2e72644c643149a32243218c1f184e306c5fb8769087e06f4b514c89837609843b58bad173a2e8c5d3843f2d4525263a2894903925d1c5f980a32f1d25265f980a3178617b432e894897e728ec52682bd146d252651d8643149a18fc978936d17b647548f091c307c62a1c5388a510d4e25225edd4fb152a29c25ecc43b088e33125dec8990dfa1b1a57cc6a7057a2be25dac0532dcd046e2e585ed0c7e190c08d4a538ec653ba51ac319275d25263b596a68f332e8460d8c1f0f32308a365ca4d12921b2c5244a2d949e0c244ff4949af7a293cb7d89fe927b2674130894c8f3302ccb9646ffa9521bfc1308c8919ae10ec66046ffa9522ed45ea8be32e5a2fb22d3c1970af915b64a0826113110e2e1328ba08147172c10387450146029ca8f838b0bf217b432e863f0c860dc4a47856d144a4db4bbe456d8eb20e3c25d81c1286a056c354438b8e8a028ca8f80a50b96181c2b685a70ca20e2cbb486ff28c10e2e49f84d307162ef2328cbf30f31169e05185cb0e8a169ca30948f02f2194466f45a78ada1d14051951f0c0e029405382b9040e5da45ec8769037a169c5de86a50d9a231c4498571089611545ed82611999169e1cc85cb0ea6169c49e9513076a0edc1c2936f19aa5d7a49ec99904ca24f22d3c3990b961d4c136826112922f6ca89844b076a0edc1c2936f2ebd15b63a280a32a3e02942e5856d0b4e51845f586ff997a523a328c45b0ca1169e3a2951f0c0e24fcbb4879909a60e2c516456d8e8a028ca8f8607127e029405382b905a2070466f838b0ada5da4a30948f02ea116ca268ce88adb1d14a8f856d14750e2e0e08753119e4834a1a838b0b4e533a2b6c1bf06461da42ab87452a3e1d343188a53145a231c45f86a511262be444c856d0602145437f8727146a098c55f4cdf814607043a2951f127e029405385cb0bfa2f642cc9461258205d40914bd98e8a028ca8f8bd8997b116c0bc86518ca2185c11d40a38e8a028c64d865d2d55326e16a8be4990f116cb554bf38c0e5ddc5f98bd3a3062f4a5f9c7450ea613545de81c917e3233c20c92e297d7181c3a287532eee183426a81c925c610644678a2c97cb2f0c5f0cbe104ca09846144be1975e09b45d04bc39442292c1318a3a8c1b297c3068a7a95572ef4516caab14592ef65e1826504c2339a051c0a305aa0ae42e58a250bf2181c5f28be1177a09b46434be189a613645f0826504c233725f0c6310ea62f0c4678375070a194430b823b06022f04136887d17c2203c056843f2db12f0e5e1826d17d52f965f297b5156d2f9626c8bd1945629941318aa09557299c1318aaa944b28945f88bf317ca32f41308bd097cb2fcc26d8be504c2336a5f9c4dd09b22fcc1308cb697e7136426e8bcc97e32fc453c84db153d2fc626e84d914e928965128bef17932f24660826117a92fbe5f8826119dd2f2626b8be904c2337a512ca7d1572135c55147998c0e1e645128bbd09ba2f4a5decced04c22fba512c26d04ca2f1426e8bbc8f331e6455b84dd14f51e66bda84dd14be18361318a248c0f181c3068cf304c22fca306d29d1791181ebd98abc81470b54bd785f90732087415c85cb040e1d4c05183b507720b444678a550c0e1834328936f0c2e08ec1808799019a3ef480b8ffb20023f0c32c8409048e2f823ccc7990cb2326c55b8a6b037e2be23ccd25922f21024937460d8c62101ca9680cd1ba637447de8fb3202e3fec2da8659283e5adc64d882b104a1b343cc9319117e574c44c82610c1a33b42258628aa5b101c8bc8659149545e68bc9259202e013cbb9941e94ab49ec8a39009006616d49cd952c81475ebc2fc8399043a0ae42e582070ea60b4405197ad0ca24dbc30b97912ef608ec52683012ebe033455b8a6b14aa06fcbc957ad87760e64103841d2f225decbd68a4a81470b442fc82b9085a0edc4678a4d01465da6bb48ced14d2321e1328bc481471da4be081bd0ae2223c46186cd01461a9464d826d190d5f063b48a53118e224c2b897bf837e5c42529c6cd01461a9452957af85aa172c10397af17b15ef652497bb84c22eb2bdaca2f04c629a2bd9d29d14d95ebe2f6865d0c7e190c99e92f126da0e4cbbed77d2dd253ecbda8a70af5b0334bafd22b24f65d7cbd95791af225eeabc9c6a715f15e46bc89787a45649ecbafc3e324c12f662e582072eee5e14bc385fd08da16bc5ec97af080e5eb25ecc21d0572) (q (ReplayFast.packedGroup 6 0x5a5c2b74ceb87ca561a5a5cb7b16aa0af45a54b6f96ee10f45b74ce787ee0f748414cd589560da265ec49309464a2a3cec79d03b5170eb0785bb0082170a658c48f22a12fc606a849b276d2fbeb0794432d052fae9b283d907de400a5f1c5d504012f868a583e3227d2f7601a942697af581c7284bd58f42019a5e4c6670d152f0e1f79698977319943454b238932576a577c4d509b6273a568c04f2c9d113e5688443089e2702568c9bf088a27d253ecb6d16ca13645b44a33871e597437f8a3309f6596a52cc48f094a404a52bca57247a4914248923694af295c24784a52519295e9498499250d28ceb2e86ff003a1222512c051009e40fa25bc67b096d288e2da81de927b16cc9c5486983725ea23ccd50d09091bfe3a985d32e525e02365c5bb2b0d19461ab8355077512e6115813d06220bf2140c22b062608ea0a3d4d127921ec2096c12d060a0c24577412d96460c0c658411b983609845d140b383921d143a98bf08147028c0e48be11786028c2fc971d0c861d14a4d8631023602cc3cc863104c23352059c11b01462f0c0e487452d9e17e4b8e86430c62290451b8a21148a28f4059971682372f0c05185f92e3a190c3a2949b0c62046c37f8cd904c22f5208dcbc30c861d14a4d8a59146602cc051971d155a17e453e8a57023618c4a3d84cd1545028e5e180a30e8a526c25c812d0ca2051c49e8ced0e8a0b443a994ab021e4f1c97f88692936288c3b493c70c7e516c3a996550c865dac3a686312306308c365828109a61a941de9779144a5e8a511c64304c25c143b48b9f159a04cc181929d174924f60a38753025a57545e18643021e0b44a558651014612e4434863f28b659543a2949b0eb21d343ab893d17de2fac5688281276219c49fc87210602288c6528ce7177217e45e44bb98a2a06f45f1963a944709843b78bb902664a745ee414794921d14a4d8a3b06461d14a4d80a3097204b4087865110d25efc52687691786190c3a982d129564f1c97f863f28b65954bb5874d0c62290451c8a2111d627fc522828109a61a94bbc944b148e4b140a385710a26222c1de884329cd0a06bb58595050208f2096c7452936288c0968cec90d3070418e8cea825b028cbb58bc30ca2288c52685ed10d21da40de85570c861d14a4d86310ea6460c6048bf7183e2e840969409064a1a9c21f8111184213642b8888b10862264a5986e506ea5d6461248698bda1d14a4d8cbd04c206f4321976b23062e9ca04843f10d204445d484d924965374566830117ad33aea0f823e99cf04cc09b8af719d6337e18e935e944729243a2949b147629343a2949b17e619445e180a314452f5ea26823e9447190c9628a39037e5dac5118a4309b253741808303047e51344ff4a2391d61d14a4d81110bda288ca044651a6ee12e605187452936194425c93d0944b051c28944b981461d4c6738a250e8a526c6768a4d144a19445e186430e8a526c05184b917ae52343218745293652a40de87690c621d4c60f80ad19be51dc56b54a9a91a1d14a4d8c2ca91b190c13097050c862ecc0de87690c621d4c5d380ad19be2b3426385352e41337e3a686310ea607041888181027a0bec28a93152c9653ba25cca4d144a2f0c3a2949b19be04b60de87690aae190c3a6863118462fdc60f86cb09a61a940848327015a0ef4b9f8c1d111e222c1df88670f2e309425c812d2e1d337e5128a4d014632f41308bab09a6337c1888242a8ef14d4b6694eea89b0704a0f4a25944a028c328874529364f46121831f03825132512c0a30ea62894673c2d127a128963a2949b14761d14a4d8a4d17e629245278a37037e5ad452146519786190c320863f01465dac3a2949b0222043c3288a25149a17b48c185ad0c6233b42ab8769037a21a46168ce7183e308c445843f09a615c2434c26117562e9c5ce843f10d128065168a0114dd28963a2949b0222043c3288a4d17e6028c3188243060229245278a3b148a28e42ab87692e751b2e6768c1f1846134ca714651821e1b2c3284a23949228ec5228869146d1b2e15c81111786190c3a2949b014618c41218301062217e432e8a252ca21b2c5115469873e41ba047c1a10352023c96054578c2a10541e7544da83e08f2957c1c917c30b449574bc38e8a526c5f08bc2a83f1d643ab8617046a20bc04281b0a7a352ac9e7c23d05de090a9d7c0ef024d2f0e3a2949b17854dde051831304854a760de929ca6031a0c26c852d2985488e9e8922326020ffc1fd9224a6df1514a3052c58bf22f6a94ec09b0a6651a2925c2612ede5ab28c1c93b04c2256a8bcd3cf20aa03147ea4cd7877e41fa5f1c09b17b9296654b8be304c2335a501d3c725a107be02981ee94032804501830714b13746312870e97db563411d4be9810208ea3cccc1b0f3213546114bd58dfe2f545f684cd17d133565d58ba309aa3352677c545291933b6bdd8c2697df2fbc55c4ce988c215da500c305061228025f3d59d19ba09845f34bd7889610fc5eb82611989339e5fb97071811337e1308acd2df62eca644c1bf0ae124f649e890a97d7112c21f8d2c97bb333c1308bdc95a32bdc1308ad094cf4b142b740a38e8a526c051472fa8ae033a051c0a30bf22f8439748478ed21a9426996a08e5f028c2fc8bc28ca3568c10f442f94c2297c2178a62823729f454b842f1515) (ReplayFast.packedGroup 6 0x204cb778f0a9c93137c028886d10420df2409d7071c92204c7af8f6f10a3156c2ab849309be5c8442b886c902701b440985931efe0fdc1f983dd1c423de4aae8f3c9027204c94d8e2090275c3c036cde32dda15742ab885310263b34b7688550f42033410d806c878315742ac860f0781204eb838e491bc600c4b76855d0aae204c103821d1d3a0334027845900d21e8442a48139bc65bb42ae8557102620944288853819a1162409cde310263c2cb76855d0ab65c644098f0b0b7e5bb42ae855b0aae5cb4329845710a621c4b9896b70c063a742e791bd1e415cc62ad85570d8213947b7572dae5a18042e78f2090273dbcb7697071c92156c2ab84a72be2204ab96c55d0ab60df40288de2ae4b01d41e14363807e126c1b194552e4315642ad80d508e95c7696b8880ae330ed4b8c56edadda378ab83d7072ac63c2ab8dc6b127955c66790971780a20df2b87c3f71efd3a3e0218e8eae0f39f46f196ed2dde5c16066855d0aae5a0cb628458addf0fbc7bf56ed875a3dbab73c77706895b8e27d8489090a5b6635a88ce9c6716ec71956d18ef64fb2b66c76d0add53ee22a844118a951c60df947097b72f6ca7d8d01087e33e2ae2c32f0d661d6aa99c08d2b893e0602e8f80a84707242bc52a18bd217742d64f85a54208127c0c5db072535e616c83488fdb1ae426345018b36164c30141cb8f02526c0e5426f8cea0a2a0e5c1cb0afe51643c0951f275a0c643228349039615fc9a396df29e6157c195826f0c5e17442a885011f0206c2280c5d10c5e13ec28084c30eb64e5c153940b0b2a1afa137c64503961e04a8f93ad18fa0c642bf87ed04de0c041298221046e35e42f494f30a2a3e149668c4d259a293c7e6835f149a2ba426d97189f0b31045218c67181e2b7c6c1c1330f62508ca994d7986920b64a7993ad06321e04a8f85510c8a094c11b92e90352072c2bf93472dbe1fb413782450abe194c199832b0c0659bc2e684f9098e3f34b668d7914ae24f47d78df515d23134527809b1f0935e658b8d391af22a946c1971b1ab95b369668c41149a5d4c62e8a432e36313a7e6cc3d259a30ca742c5b91d093f267e68fc9073a3f1ab59c981259a2592addd6b325d14b363418a4c84e7037413983d2a4bb19dc339875aa0771ad43ad867709913e16b1196d904123e123f6c3490c8a157c3c0832b2d721b647134273816a4b6a137c1cb0afe09cc3c086530f22117cb6f925d0fda09ba7c0c0b92da11fb68ac901d048a194c19985bb2db109be1228333248a208cb7390a500a200bc0629159042e09bc3f6879f00c909ceb6687810f22117c23083490c8a091432983332dda4b3489b96e310464cac06e96e720763e048a180c52b7609cc3f487a4addb1e04b66879108c2091432983330b6a5b64b73d6ed06da3fdab6cc0332db15b363c0879108be072cb66857aadbf57342e784bb00ba4ba2b6cc2172c47588c13756cdad9a1e043c88461275a0d24322831918fa547cb6f96e30442037484493ad06925b6416c8a4cadb31b04b6c56e384a64b6c02a821d0ba25adc1678202adbf17a411e822101ba4224b6cc515060230345268adb189a4aee3af86e30f624aec38656cda75a0d2432281cb2cda05e411b80a904a6010c3178122ad8b214440c56b98cda19ac3ad56b7843a502ab53c6d92e455a8e3bc87908d5f1abc35685acad430c049d65697a3ca47bc24c91c6ad27043c0e486b328260b4c09296132a4959ee1c2941d2cf306a4214565b8d665a7ab27c5e32c9d286e3b68a1aacab0f34215564f8bde1b9a5adc7710e412cb61c29502943706f422a857080df1ac4263406d80de00040364a0994122cb450d826116b52f465f38bd0ac970e3cbc096498bae1d6a5e9d3c502f918365e9860c941359241368263141159265938265141958eea4482570c9e5e025ccc77b0af504ee08080ff0662505c0d8813b299d2d765ae8a1d04da2e6212cc1d504b110e6b1d9649147a10e4520564988a61104618563badbe30e2b17c52108e24a2a97cc03d03be4be407955ed8b3a17f2aeac4cd13b157462ce84baab47018c527559d872a015c96c5537808e0dbaa96c619079d532618c94c8aa27177c2f586e6a9fb5cc498954dd8bd2177437354b3821e0adaa54c5e10bda1b9aa46c1c928ef1dec971479d8b76126c06a954681fb03143ce806481ef03f400280f6a8b7318c610826d1485513610b93b091670efc31a87610c4a1494370865b1166201c42584f52897063c2074b4f81aa034c8c94ac395862d7c1838b4e9947592465154438962170a9e8c0312cf54c0e2dc9302a62f16c498b53c98dd65bba9dbc0352cf14ec62da968a94531bac51453778d7a5b8a9afc5db2d714d6e30a96929b330454a9b4315862a3662276c55909d9323e06a87b896971594ae842bb96960aec6478cce85770aec1608c96991f0afc6424b499692323c15f82c1190517562ea96c4991f323c15d8cc0a58b1064b2e524ba6b6492c1f783f707ba41a282ad2c520aa0fbc1fb904ea0ab41541fe91c2a58b47848e583f120b94a361ee91c0a497492c1ef83f12449492e83983d9210d43e69c290d3094e123c87c4883910620628c1c5270a6635ea81fc08b0a0a052a5c1c03f008242aa5b7cb8316de1124b1748a1909e228431550138baa07fa5a4cb5316da0af45a44e518eda))))) (q (q (q (ReplayFast.packedGroup 6 0x1574036847d0ef61dd41b08d2f0efe21546b986831ae121561b0847d0eea1dec036855d089a21524d7c3dd07de3b9a42aca990d062a5a1b0c42d10aa0d84426c7450e8659ea1b0c42d06c2213442a874328c6236c23e877f0ef617f246dc59d0b420e346c3485588fa156c42a88db0ef61dfc6c88d41089a2ab246dc42d2d5611f242ac47d109a0d84036855d0ab610b44d78aaf0d06236c2bb92e30a86066c6b2885525b1236e0368aaf0d0611f42ad877f0eea236c6a1485590aa345a557c47d085a156c69896ab0efe35da4d7c6c108fa2134036855b085a1d142bb85432e0a358c3218d7711b71b043418aaf089a364a23ec55b0aae26bc46d847d070a31a223ec42d11b60eec4d788db109a0d842ad8557085a3484a3b8d6b06aa156c2ab8d7508fa274c6c354779a42236c1cc806d0aba156c1da94771ba63d54ab88f16a8ef156c2ab88db1a4201b41da83990aba51dc42c96c51b9a392478a54778ab6155c46d8d21073221bc26f4d6b870a35d2690cd2100da0d8442689af10aa0d5446d842d076a108c21287531ad606a4a0e89af0c86156c2ab97251b194d4e3a284229ad7156c2ab890315520e1423e8d869a4301b41b094491a4121561b9804710a6215427b8d219a4212a424e8f549a4338fc2488e3a9a3f214c42a4d179a2e129425084911dfe13dc7794d179df212642558f5509ee3d924d7c55d0aae315246dc55d0aae236c68689af1a2e0e841d68dc09a2f3c5c1d18dd2937b11f44de49af8b9e26ba4dec6b52e5126be2ab855d11b634341b08d6b0725236e426836100da15542ab842d137a0d6c68b847d11b626bc6898c051b0e12f41c696ed0b5a0f2c96c81af0eb629e468f8d1d089a340268fc5550aae4a5c3bc8d210d06347a6c3cc05084610a41e581a90fda16b2450c8a11df1236e1b0836d11b526f64de8d169ad700441b888da9a8f06840d496450a2526f6426842d1a2a26f43a9874d083a547426249bd822210b468a838d06ae21341b08557098a1d2c35a890125b20f2c2d689af085a34541b084c5109a0f2c1ab85572e324c1a480c1a3083e144a426c55d0ab2156c2ab842d120226f46c28d671a2a2134b9f4d15898613040d4875308512f3e2ac85570ab636143a993ca937b26f42ad85591a8e15642ad8bcf154e34542238d3a937b24049e5842d0e865aaa480c55b137a1564ba1842d12022f3c3bf8d87271a338c1368aa69a8f1dfc6c38d3b089a2a9a5e7c55b0ab215746438d5e937b10b4ba1890100da15742ac89bd070a314a549c7752d5526f60e4947725c61d0c3a28775098e59e46b54901ae861564480877f15652406ba19757085a4e341ad83610ab215542ad92e3156606745e78a930c86497496c84291202111c69d89bd1a8d24062aa925d06b615642ad8901154e351e25e838d26a61d6a5e7c55d0ab2342c65d8a770c864b64a99826118b22f3a68dd4dd0eb52a4e2ae85591a4e111c5494ab395665d7c68d4ab39a8e2acc2228a849a8f111c2298d46aeaf10b40cd92e30efe5d5a6b5c55d0ab235ac6ab57578ab25d5cbac975f99fe113453b57598ab211142298a84aeaf156468d8d47088e2acab9fd73f1a315d1e2ab85592e7d5d0e2ac855718dd5cfe558973b888e3512b98c1a909915cb65549725889a34f2ab2d565264d52960a494a4ae3b26bcb8cc903088e26fa6b1c55d0ab6358a2d3c7750b4d35de54d844d1aed5c166a08d430d0634c26b5c55d0ab235aa2d3c5430b4e4f22b77d70b08455bb637786f30b59358e6aa8d630d063592ab8c0512d8a55c41be54558b6e515268bc55b0aae34f468b844715512abe55786831559113e22789aea747189478253078b9a1ad42d64eb98ee61982697cd2f0d0634b26b5cd6b0d0635b2743c0451d0d000e2ae8559000522862508efe90ab39042548f6490a712842578e3e909f00ec40b930b06c9184e2ae855900f6184c1e4484d8aba15642ad85571b0a0e146b3481f87825c7429f4459896e3ae21b0c5bf06c1115e2a2966686c3164c0368361103e115c78283f707ba37f4773955d1de65bb443088570f7622d44294457903e0d8403688db0aba155c7828459109e213432c845690a7164c041955d1de65bbc98380a8909f164c96b885707823b9caae96ed1de511661b08dfd06c23c1446d855d0aae032422c88550fb24c9c72d481f86c201b446d8f051dfe0fcc381855d0aae1964450845687870fcc7824003904a208441a88150786000c1b248178aba1564b92436180da236c2ca93a3102a207c1b092d70fb2205c6ef8dad07de0f0402088131b8a373427b93e9116236a240bc817109e16bc2ae8557006a5154b8283ef10a55c1e25880f6a74716bcb8c803511b251549d19706ae33377c6d6804127450d8640d888506c2377c6ec83ef095614fa1b0c3612e1f12942558f6486c316bcb8783ef06c15c3e2d7803528aa5c1673c97072e090d8606683608a7f15642ab853eae0f0fb4b83545589325152b83c3f107b25c1aa2ac36728aa5b12b83c5931eea386c79b955d1eb55b162ac855b0cca11ca1b0c55d0aae1164b628360addf05d40bc8e2d262e3b42983c02d008638b424e9306addb19942ac855b08e63b362488ef891b7236c77c83ad1b79236e1d483a71ba5204e2ac855b0932199440988da8a7f1c0c29f4813a8aa11ca036d6ed00da) (ReplayFast.packedGroup 6 0x208c3ab87470cc1160e1a885bb1bb6338c2c185610aca4dec79983e31eed160e10b958686a3376c70b8039039a158c2b08d1d0b063dec2dc83511e6657ec7548073042e077c3e787d7103a32b4780834d19c60d9c3c3849901a212147ac4cad8072077c3eb87ab2bf63aa42b08565079e0f447bb859300264e741b883b91e95312e62588d886a3160c7bd85b91c2e085c03a83511a3a00e40e681df19d61f3c3eb8f010f0e1e7c6568e430b7e031469080688b07385c01c81cd0abe159410b80c50b063c741a785bd1a2a3ccc03a8ceb1e02351c04e83df1e960ee42324d479a3a1e8c3d287870f2a32b40348e431a430e649954d15abf6345475495890b6a3dda2c1c2171a3a00e42b1856528323a646908f332bf63aa412385829a43085c6908f0119d716ec6718cea9a4301d406280390b82348404e87ab0fae51347bb4d2187be586c1d98f4a9a3b158c2b2804f00a2585a68ac5610aca0f3c1e88f770b26004c1fb83fd1e964b3c7804ce38732158c2b2839f07863c72656c0d501a63aec9c48f589933496c24c9254979f1e248f791e5093212748e39449217111e606a849d0cca11e254cc045015127a62dd83ab2b0d160e03981ed93d2160c2c081ed044d27a60ef89d30f9e161c3f0822693a7379c0ef49018392048a47ac5350372530a432c5212645193635884c08aef21e44324555866219343ad43c38b9e0e3a0d7c9c10b8215e42bb81970ef65554480406d885a15544e98555085a2a4c1e1806d153215642ae81af0ab6357ca2284210aa10f0e4f481af0aba156469388f526f60f0a54cc42d284615524f4c42d0aaa274e4e0806d291a1a5a4e0c7751a41240628787410aed15562ab855d035e31521e1c55507863c1245ec31729c1192e2d1869a8c8f021c1e9455587ee0fbc6fe4421822250aa20ec13f038205f21c6d45d0e1906be32581af084210b4426841d0aae0e34b2b89e8871b06bc1c6806d0ef21dcc34944218ab6155c20e81af1ab636343b981af083a156c2ab864b071a356c6c687790d2a01b220ec1af0eea1dec68e438d835e0e343c187750ef6108403686710e8619fc39c855903161ccc2ad842d083a362c6718d89284614542aa847d05720af4a558c988aab15642ad830106120c1458c92a3195911f638688bd19e10e362ab84210ab210b40d787430e8a01b4337855b1b0a35941c6442180da19bc0d787450e821d0c2ad8557085a1554210850f2cd2068423e8647098a2a646ba8b1b0a723d5c249848f1c82511477f464788fa06bc3a0806d0cde108428781a10e86156c2ab84c51a7911f60d7842d0e8201b433784210a1e065c2bc4421835e01b438c8741083a11f421087790d2d1556211890125b110862ad85571b1a363c6ba866f1a7a56e431284210a2511f60d7806d0e321dec34b44218c8e3da47ad94450926391220ec1af00da19bc1e5c74327950e36b988428835f01b421684211ac606bc337866b071a0f2c6a384c4879701b43378555179e11f21c6c06d035e19bc6b18555085a11f420e8d14835f01b42de842d1ac635ac1e58421071a15542ab89d3035d0f2e1ad835906ae5bba0d7cc0511b6361cb7685ad07964b640d789c10eb535ae210838d0ab2155c6bd4d65870a5cfa6b1c421071a156c2ab8d749ab7155c2ad972c9a5f54d401e8e649a43150c2bb48df857a237a583c55b160d347634b806c9567555c7164aaf8aa6549a54bc1490dee0bea4d0c2d906890e36210838d0ab6155c634444f9eb6126c7824421885a5aaa1c6c42d089e066c0d4838d08424b8c2ac8557156236544d0973b1a312686358941c88430e3422781a900da15642ab86c10842268468c85bd101650724d0c38d2e8e1086227819b2d9d0e36227819b085a4b8c1c643c387e2386a1c6c44f08420e3454b842d1382108c27b83cb0d721ac40d7855500da5ae42ab83c30b7a26821e1c06d0786166434c43c386b201b421683c31b0d2a660368f6507da0fd477c8e0f0b82511a54bc421085a113c1c689c11a2927a66808a79089a34724e0c74b097a24021c6c1af03521554216875b13820d5c1c6838500da155cb8e85bd2dd9270626485030845215644f93208843113c0d487530842131a1e1c5c107863bfc1f78f7487870fb41e1444f80da113c4e0875310aa19bc9e548558ea6518c03688550b7a30124e0c44f085a10a41c28559085a4bb455948558ab2155c21696ab13d1114e2e0836c889f10b422792d908520e14325836d08a6191a23ed6b90cde2702229c44f085a192c229806d07de2152229c42d08520e341c292d907960d6403685550aae268422985ad08fa270633581ab0989114e2ab8453137e26be0e4934693430d6433784f70b5a15dc4df4855a5b210a41c2836d0aaa367477c88551de612f4281875a90ab15546ce96b9091a3bfc27e875b0d621a62325c5bd00d9191e7828f69091e127c7ad84f71ee9113e03685bd00da10b442a866f0ea6518c323864b089e16b247ac9af1e6e0f6478248558ea63454262841d1a8d113e3a9842d002e21541b9844f291e4b8cbcf8199098e1074925444f8c861d4c2ab920d089d21562ab842d10aa066497189be90ab190c3a9941d08a727044d0845311e911f6b76875b25b21ad41e585ac86c30ed41b6406d88fa10b4b55847d06c21dfc2ae806d1ab6348c2268a8e80db)) (q (ReplayFast.packedGroup 6 0x28403b86850ea21c842e08e6b0b6a09dc70682371d4a091c104800725ba511c79442779cd616d4114832b065a0674769814d063e09dc7b186fb07fe5212114c32b033a3b4c196814d063e1bec38f8f671eda16c40f38e0d045209dc3138d8b114d09de19683310c22183c75295831e5108a67b382290cb23d02114c0a100ee07a62df83b906d9079e195832d033a3b4c18f871f1eda3d9c2d886fb014201dc34282371d4a39ac3088209048e001c313865910463d020cec0a100ee067471e81e703d2053caab8e0c83d3079c0ce8e3d0602028403b832d0662555c7068f67006e39ac12093272b061f5c79487ab2b65079e0ce8e3d065a0cbc1988f6d1cd600f42dc81e71c461f3c3ea87d911523d9c3829317183225fc6038bb31ea6554c75b80d30cce0b840f441e786021d443a48722833b39ac0508077288a0c043a88749033a3db40f3857b1ec61c943838c6718f614ac62641e783ce3d4c0708f6d0b720cb419794d91d6e199c18087510e920cc4aa68f670e4638343828c1900722254114897f180e2ecc13b87cf0fb207a63e58ea483cf3db4196830103561d443a4875506620cac23784c51ece1c8c3828c19185a319c636830308e2079c5748c752b0656d20f3c0a100ee553c12040a19ece0cb419781e91eda028474a8eb6814339ac05087e10f9e16cc70440a19cd6079c0508ea50b660104aa0930f0faa201413d814d02e605d47698f6305c20c2a13dc0a11d4a16cc020930f0fa64c64aa081e91eda09ec2c183f91ec6088c11d427b8df60c8476982e10e1237cc9e18f631ea6566c794422984521f843e7932683cf383401d83fd01423a942d9827b029a08fc342832d06560c7c37d858303ce227a13dc6851d221e8c0f3c7e101e7091cb3f40a18142010473540a181e63b4c198832d2b063ca41f181e91eda16ccaa081e71c1a39ac03a860f264e52143e787d725ae1eac1e380a109d20c1caa18df31ea5079e198832d2b063ca41f1860f03d23db434281e32b1a39ac2cd859304121b2cad383990ca617f430086d9043d03ce198832d2b063ca41f181e91eda16cc1a68685039e0cbc11b8e0d007601d413d8e3d01a603cc190871f1ec605442568acf15d657fc0f3946481e70cc419695831e5208dc706827b1c7a0534069807500760f8c05087a90f6e03ca190c32d06560c7a13dcf2903d23db43a881a5044614447b195431ea613ac24a8bd683d316cc1a68685039e367c196832106622d1424c8f532aa63adc3338e6b008209ec76981e91d4a560c11b8f291c1a183c1f180750fd24c9ca4287cf0fae1bf438092d70f9a1eac1e285c90b8e171404e80ad09dd07a67358041168a12c471e84ab1ec612647a980e12aa63adc33385b3069a1a140e78611261e1f3c3f087ef0f9a07a4b1c800d048e089a0f4c68503d259fc6c8427b9cd601045a284991ea6554c75b86670cfe16cc1a68685039e1d44196874906620c0438281e10e461f3c3e987ef2632393c79495851d4a1844170827b0f9a07a45dd4d91aa9a38326c5c7d9264e39aa5a2d541168a0ff41f183f91c1a3ca47478f629b13168c2444b45abfa39aa372c59d0b2a180a27ac56329d506261df86e5026e51ac27a887b0312212420748bd838622f2340c685042236aa310c6810c421c2a27ac56f168a13d26c3c6f7294a0524a504d778f020d126b9c44b253935c618c96e69ad71d846e84d658b22167434d4d63817a4974b6a427b8cce0b8413d4d5b89f2120a3f4c5b50fd1351eb848b469a5731049668c4c87eb0fd41f990729a4317942f885ac8417082c6f54ce387de338a68ac3f107fa452a673c48f094a426264cd1c723ca126c85c4af1a6fa0fdc1f7906e8fd300e4ab246578cae339c93083eb2119195e93d909d07be49ba2d0c59b0b2617fa2cccc9924290b9e2cf85970bfd0a662d085990bfd09660eb8258844b0cc43bf86450eb507b635982b280f316fc2e783b50c0501de3428dbb0422013c3f480d71d6237ec7818af11d3e184468a8d9d065a0c84198832b1cb2550411d85b5000e00cc0b981ed03be274c18f807900ee1f3c2e385c50df61f843ed8627044a07ac32b82e705321cfc5668ba1036e1f1a3f4c6851a8e2bc474f8f031a2a59fc3f187e90fba1f943cf80910d0a574c76f8d211dca34ac1fb8eed082636ec6d0804f018a01a41388399261134ae5788e9f1e063454b3f87e50f563b140488dbb1b424c42690caf11d3e3c0c68a967f0fca1eac0488dbb1b4256f2578caf11bf634ac69086851a8f08446dd4d2b818a36ea690caf11bf60cc419695831dca3c0c72c93b100722edeb4d87d695e33c0c198832d2b063b94307823701023b3c72c954100862edc690868504123c0c2da81dd0fa64c64196832b2b4e18b413186fb0e123bf40ba8af1060e327a5dbc6851cb2082411b8ecf1e0616d40ee87d326320cc419695831dca183c6958bb70c5934ae781954100860204198832d2b063b94690c3e726663bf268ec03300c907b674f86851a2a08240f64d158d0a091c74f4ceb8ef21982671c35d269e0fc41f690a0995b32b487e923d09364a1a656d0f7094e124c91b45838c2218b21a8ce750b063c043ab83511e391d5e2b18565076a0f0a1a8c3510b063c04b068f3310463d2c7bb87570aca34ac1a885831e02208c7a586591eed1d5e1a885831e02) (q (ReplayFast.packedGroup 6 0x4ec43e788210b8a0e0a0e7c3fd07ee03d48c883eb231e08a420a84070126463402985c9069e073c01290b3006e01dc75a83ff232e01cc107865f01e61f944148793070603445a784b309ee0c82107c07307fa0fdc07a919107d6463c1148415080e024c8c680530b920d3c0e78025216600dc03b8eb507fe465c07982470fca1f8c41487930fba0e0c0688b4f2ba612cc27b8207041e122c30291890db64972190d25d091508a61fe83f701ea4644049918d08ce03d41fe83eb231e03748bd807300a60d3c0e78025216600dc1fb919100ee3ad41ff91970cba03cc12387e50fc61e4c3ee8b4f2ba613dc103820f079e54b48c493970a01024e0e780f507fa0094859803707ee46441ff919707d6463caaf84132b9a45ec025801b00e60f4427b8b4f23260d4c3c987e501e500961fe80f507ee46441f5918f0126456c01282290642463420995cd00360f421b8c087082e0f42190c0f507fa00948ad83ff07fa03d48cb83f7232201dc75a919507d6463c2b9822928ae0c848c984b52a6645ec7e383a5237a0dc4415422981ea0ff41fb919107fe465c8ca85750ae601dc75a83eb231e13dc27e84ff0a8a464c1148413082e0e02114c3fd01ea3ad403b9193232a08a48c68053096a118c0d484c31f8e00bc1d291bd160220ac04d8bd488c746548c98eb500ee08a41c0d18d096a06c408e8fc7231200bc1d28213237a587cac84229acde592cae684bb023206c2012c0f507fa456c1fb919100ee3ad41ff919707d6463c01284e909ee13f48c9822907024bcc8cd8665232a12442328407082646342e48053096a572c1c1438187fa03d41ff919707d6463c8ad802509ee464c27e838107ee464423184070826105c8c685c900a617141c1882b0fce1f6423b8605040e4ec4889447781ea0ff48ad83ff232e0fac8c792e901e645ecac182fb06220c4c2a9446387fa0fdc07a8465232108a632e841508c500960e783fd07ee03d48c883ff232e0fac8c795330a9645ec30880250452197c38c84632336101c20985b1231a172402984772326565c2c7c59d0b2a17f223bd18d069e199423b4229804a03d41fe83eb231e54cc8bd861107fe465c2a681770a960fdc8c89457039e01dc75a832123260d4c114875b0e2654b48cd8407082616c4332918d0b92014c23bd1950b1e12d43c5838284531d2c39185bd101500961ff83fd01ea465c2a681770a961dc4012874b0da21c8a012c3fd01ea0fac8c783ff232e3ad403b83f72322515c2a5877106b21d6c30c83d5004a08a42364321a4ba565a049c3fd01ea0fdc8c880771d6a0ffc8cb83eb231e07542e88093232613dcacb94570b2a4974339865f0ae617f49aa854a81270ff407a84770642024c2599489231a171625a91948b1b13f4a96438189fe057c2a6432181ea0ff41f5918f07fe465c75a807707ee46442e8858d0b8a0e041fe80f5064117161fe80f50642180a2c6c0f507fa1634190c5c50641163604883eb07fa03d48c783f723221bbc10e85d103aa0d641ff91970b1a17f4325874b0c321b9cb7685ad0a9619b4a92464b80ee3ad4979864a8ddf5a7411e458d87fa03d41f5918f1d6a01dc1fb91910ba207541ac865f0cba16342d696b90c97466c2e2c491232916361fe80f507d6463c048861d047911de1fe80f50ba207541f5918f06b201dc75a858b0b0a198c3328321233616b430a861922264bcc30185fd0d26081c32986fb296a4ec2049c0f507fa3f1c0178093040e444ca2680c50f9e1f5c42b879f08ee002c03240938ba20ff41fb80f5232201dc75a83ff232e0fac8c7809328160e06300865f0cba0e0430c861d2b8a13be10193db00aa4b6a1c0c65d0cbe17440ea83590d5e16b4114875b0dde222422f854a812703d41fe80931f8d0dc63f380f281270ff407a919507ee46441f5918f1cae444c049918c81eb03d4a2c4093874a085c04940f589de0fdc1dc95632169024e01c956f2761019e72b841306e2004400995770725003e06a8353006e01441d284b50b8a16342c4838110561eec3d0800f01ea024c03345c581aa00dc02884b508ee171443045c788260e4a2c1c35300a212d4007886108ed13be27780150b7e0dca277c58307ee13bc0f49115234a035497b45c58f761e8407a809b00cd13be2e284ef07ee0fac1e381e9233d17161fb83ff03d246a22c1c4ef07d60ffc2e285c707ee46b424e91b30b06114a2e3d1a1078e46c22e2c4ef07ee0fac1ff84a90926171c32583c7233e17148d1464ba36a17148d445c787ee46948d785c58772114a277c3f707d60ffc2d1859506e60db400985c509de124c1dc91a9233e59dc8d245c587ee160e1dc91a689df16541b9801306da168c07783f707d60ffc27785b5077246a48cf9677234a035446e92fb2356049cb53918a89df0ee488a44eb8cde0f1e27b8488864316f42df919a86170b541a1415782660c1c0ab427b8efa268213bca03262508a63b8865d1a35079e2c9864a833b067450f826d16bd0676134826b14dd02861f083e72479001e0f38f631ece39ac0ce8ed3000e383411b8ea5014201dc34288231e820fcc2da8209048e1964b6d41e7800e38340ce8ed302f2079a003cf671cd600e40038685065a0cc410493b10f9e1f5c3f087ab01e63a94ac195b31e51001e7b382291ec61d24195819d1da60cb40a6831f0df6) (ReplayFast.packedGroup 6 0x263447880ad131610d40de83530a2a02c44bd899306aa0d641ad809b122628a4ada899f131e1b7c3b1856f111a22dc20083fd018a3faa200c35906b61004385849924d102c641e884110862244058840e92f739d44c6898b06a6145447881bd0ace10d40c480ad06aa0d644bd924b08ca3a442b78cd711153a463b485f51339335e73a898d077e210c43b840f28d61cdc4c388cb133708acbd3891292f70d4c0c48331004e0064054817502de058c0918127035a06a4add43538ace39d44c6898b0312009c00c835906a611944bd80a91c9a264c28c83bf0bea267493684d319d226424bdc35506b2488a1a9c8f1131610d4013801906b254844c98e4d122602a4b7f4189933623c473a898d0c6a11044c58353132e11a40de876d19ae06244cf86250a6239420c4ce75131a0d6c95f897b1326261c28c818899af262c013835500320d64054924a86a7262c478898d13360d641ad835319ae3a7c4c986eb0a86142a66bc98b131a266c1aa8359133e1d843128e911d4a335c4c983bf24493a464c588f1004e00641ac835b122602a429e809b27d6421c4c383bf1d21335e4cd86250ec223c44c68441015a0d6475289930dc20efc292948b108a22dc937898f094a1c2a2d3c98b11e2009c00c835928f2169c48980a91326026c66b4353836a244c4be899f06a6264c752c5451c991c3e183870e9d3f23c4013835500320d641ad93f3131e15244c580a912260efc04d90812106123c8344e998d3e1a9446789909ceb193c73a4e91a94a264a73ac35706b202f421549239246099c12d88e69247239413089229cd70d541ad8e569ccb16a42cb869a9cb31ac4a314e57a50a48ec24c929099d30d5c1ad950e92330d6c26b84db099a27e4b8d89de922f02f4ac7457d92ca0d5c6c8857d2a5e24722becce9122a1dfc013835500320d5c1ac81c90afa117c48b80a912320d7c1bb9067242e0fa49084ce98efe33a2726c13f2931390e13689d69c7b02f494f4e23abee4f1c07392e49c2f0b3c35982b303324daa706c6b305621744b9c4e098cee120a6fdd2bd29290ba644587fb05d137ce0e095089bcf40cc81c4ddb8612552a6e8ce4d2a9536ee5408267198d36860e38781059a4d8a53eca8704ce332a26eca7d09ba2e5426d8b8689bb137426b8b8a978f0c149804b79978e2de26cfd71b278e504a6cecc15185231fc18294709b2b13746304d93a4ba12226c8c77f28c1362e18894289a370514bd24cf5a45649f425890ea99e713741d74b138a3214cc2958b1299a70ff41f28f34991f14d40dc943c85eb186c17a823497d314c42958b8c97af5d9cb894bd59666282c1308b24978f194c3c9826d14212eee59d8a4304ce3082501cbbb14052f06337869a940730a45018a4a97772eec51d826b16652eee134826d14152afe55f826719e92e463a1936294cb09a45324b8995162a0426c8a8696bf1d0433e4b5d82ea599a5a2cb45226a0f648a04b4587de0f748964acfa92a5db45674a8984d2099c544479394c21e4c5aa4b11839e2c0607592fe95d70f8c8ea4acf81ba094a55ec77b291d2a86899914f093642ba537c31f048529b6054824294d719bc2444a318d1e1a442d64a2b862e4f5a50fcc770896292a501c267168525fe4bf8b5c9343070409d812492ff25fc135826914d925fe55e826719e5229e55088a7171123be7f288ef2176129486548ef894e12a48fe48b3a92a0372453c26719b92226135826d16ad20a626c84cb1721045608a84c490171ddcad64805a38a12448e647e9a1b6128486b47e78fce43f425291028fcf129c25892928fc7339c84a8499213d1f7627b854e8f9b1f3412e825b14c91f365e0826714551f2e03a809c8f5310d466940f58b4603d2392c1a904ad1c267cb87250e111e8e4cc826b11dd1e4e1358ccc8e5b332c2698cc88e4b097412d8a6a8e1328c41338bc68dfb10d45c0438986ae0e2408a86fc8e032f7c39646fd898a11fc2d646ef8c8a028a325cbe9048517162498c8e88ef16ecac944638d6213121c0d32d2d050d4e21988b286430afc5fb421388be4bb2107c625183907b608796c0839f1af4b8040f5845e4e42012c0f507fa444c2da80f507fa3f1c01283992bd5024e0278092801f124c0074093842601aa012c0f507fa0fac8c783f72322024c8ad8229231a0ffc8cb8025039e17448598091064207b400d808d04021bbc96d41ed83da083a1a7c61909fa0f52107c3fd01ea0094859809322b60fac8c783f7232208a48c683210ba2080410781f6864300dc1038fc72226014407e422988263e020f6c0f507fa0094859803700963f1c0f6820701fa444a0f6c1ed01ea0ff4049915b00ba46341f5918f07fe465c01285d1216607fc0fb84f70452464a156c5e90d5d07dea998c5907a107b607a83fd0126456c02e805907d6463c1ff919707ee464401281cf0ba20d6403b81f7041e0f441ea85930c3214045a581ec841f0ff407a83eb231e0ffc8cb83f723220094049915b039e42cc03b8eb509ee464c1078413231a08a68ca8493001e3f1a107c4ff09fa174406e976d08ce119496d865f0aea3e143ad82ad0361073e85981a900aa105c1b895cd09ee46348c984650a8a465426184b509262c4404d8a9a81270ff407a8093231a014c11481cf22f60fac8c783ff232e187404696772326101c2e491130412)))) (q (q (ReplayFast.packedGroup 6 0x19fc18c93f885cf06cc173826704ba02c44a142e78366009c1aa801906b2099c135825d0162256c4a588bd0152243ca85809b20de0f8c84141b3924e18e40d9831b0162256c1738265297e251a173c31b12b619444938639036617ec21682e7120a116c1a4890b0b4e23ec15c863511590b9e1cc835706aa249c31c82e70bf60dfa18dc63907320d5c1aa892705ce09b42fd831b06ff188c1bf92151fe20144418913286ff16a42cb835706b20d6c1f1900124ce491c0288ec109321a64938431b8c720e641ab835504da405c92c923d00a200d403487950fa245542dd81de85cf23dc13680b104ca250a0d9c95f124e17ec0d986390ca210b4173894d04ca242a173c76d0ace0b9a0d9c6390eda249c328842d0366231c449856919125bc44ad85150a32526c1ac835b0e821ddc28589f2836706cc34f86a528c625aa0d9c6390eda194421686cd05720c6c2b48c892de65bc44ad81b30a564d8c3bb89da86370d5431c876d0d8e19fc366856706b6222c1bf852b1cd6434c27887310a9a152c0bb81750636256c19a97a120c91cc61aa835b0e76295a278c35506b20d6c910849924cd0dfe44888af111618e43b686cd05721b1c39884f10e7618e41ab83550ca210b41cc865b0c6a18cc80b9259247a014401a85b706fe1cfe99683668e770ae431c876d0aae0d541ac835b07c6195477b88990dbe4efc28944f186aa18e43b686c70d9a0ae43988891115e222c2ab835b0e760f8c77b92330caa226427889d08e7718e43b68651085a196c31b86390eda159c49385fb0ca210b417389448e6318e41ab83550732009c00c83592002488492380510b6e3b04062826d2106256c51580a88c73249c2fc89748b4f1a7c352946311fd0b9e058826d121624140df96f3111e230cb9382e711d915f63a587410db907be2e481ee881743fc24d9288868f1d2c39142e78b5200a416881f1224e0abc115828e84f31464a74410586ae0d64321845f084502c605882e711d6041413c8347122225d4205826b124d102e47589750386145418d95151302293435387611cea258431a855d18fa53c44a9896d2a7e222c9d34347917a244213cc27901610c9e153820284f316a40148c7d04f1041605882e7068e23ac73a8105015a2582082cc7d11d6145408285a9005209e61478951032b071c166810f17220aca082ce75032a31f4082813312a506561ab835b0ab61574a8789c4820b31f40da840b2bb204141938797032a1ef43ff89531302235c1938e75048a0d2c371830702ae1ec4175827912c229343af86a70e1e4ee439f86392751102e19381b50f8e0416084810512d60d5c1ad84c2868f532405842e781620d1c18b830b2a3e1df445e82e688030f8c9314347804e0064054834686a70d641ad95c6868f0d541ac922312bd065e18c824283131ddc187834727bd054e0a9853b0a6a27520a9c91b0a5a2482058c0b10c8a062209bd48b0fbe232a058ce75131a23c41ac835b0312262c21a80b1132e04dc4c394a513260efc0cb81530136266a0cbce75131a06240588997026e261c4c5835b06b252944c983bf11e210d4013835500320d5c05494a3097206a44c7874b09922644238921f24be0d7c230898882a70d541ab835920fe41dc834846113120e7484141378162265c73a898d031204dc0a9899f11e2262c21a85a70afa11844c4898b11e2009c1aa8019029a026c05496f7131d054e09b80b1132e23c473a898d13160624013801906b21b8c6c88913015206d404d853d060e15ac84287bd077e1feca3e9499132504de058899711e239d44c6898b03120d541ab835906b6054c4cf8137036a244c752971f1326263c4c483bf06be48441bb950f1321054e478898b086a009c1aa801906b2169c2a4854308c2244c0548993131e262404d83bf06be41a209bc515064a39d44c68435015a15741ab835906b61b8c09b8913013604cc1838d830ad608843de87c10ff621dc3cb87b328d60414067899328fa094c289874b09922644084898303e25c7c4948063131104de28a83250efe39d44c68435015a15741ab835b1d4a264c1df946b026e21ec43f87c710920414206879108c226242618377132102c64788e75131a262c21a85a90b2e0d541ab835906b606f41a9851512f6264ca5289870162054c4cf87630dc615bc44688b7032e102c200899d131e1a4c341870b07c6486a2b5c09b02ad10060588e75131a065c205856711e2262c21a818906ae17d42fb898908ca24a40318ff8832f0d4c28a88f11cea26344c58435037a054c4cf87630ade222c1ad835912f6264ca528987031202b42ae8a532a7e065c4ce840113220ddc2fa898888031a7ca31419786ae3a620a9c35b06b225ec4c994a5130e0c942b083530a2a23c40de8e75131a262c21a8189015a15741988773257e1bac489875b0a26263c04d8133032e0684200899d0ed251d40a94401ab8a1ac44c1899109960424a1d856a816325ec4c983530a2a23c40de8e75131a262c21a80ad004e00641ac835b01621004201873b0e621d8c207899f10864afc44580a9131e15ac24790808e7723c473a898d131610d41a98515015a06f40588401080625ec4c98189004e00641ac835b0ade299c44588432ca6103c1cf873b131220f44cf92bf0152263c840848f210520f628a898f0bea4e4c4ce44019cea) (q (ReplayFast.packedGroup 6 0x2844b584cb09a226a2050c02701620284674896b13ee04144fc84cf13a904162fd8105126902c60508ce912d6132c05889d6820b57643e340b199d225ac26980b1020a17ecaec87c711c904160138ce912d62414269890a8143009c674896b014227542fa883c8143009c674896b0996133c2fa89f8804f0d2cb8f84f106960414674896b004e006405080a91d4a19441ab89a313521e5c4d2435786ae33a43d8896a86af33a44b584cd06961dfc08284f10122009c00c80a902f205bc752948f29c219444e188fd085a256c1df80ad06ee06ec2d2840d07561eba1a5c02709e20064054834b0c7233a44b584f10b52165c1aa835b02ea25f434987a521f226a21a5c8550c720d2c674896b09e216a42cb802706aa00641ab835906b602a40ba897d0d2643e44eb89db0c4a17241df87871385215631c8ce912d613c4013801901523a944f884cf13a121263d289b5099e26a23d2c4d52ba918e62788027003202a4674896b0f4a0d2c278814d02ea3a943288849099a1e5c31c48498d82275c05888fc8f4b0d2c674896b09e2009c00c80a902f205d4752897d157a116c3d289d704f617ec4ad8269125d1e961aa835b195a1e943cb89f30c4a27ba3cbc35906b611c41df85a5094e438a1a5c4f10b52165c1aa835b069605d44be879713710d2e1a584f0900b2014252848f23d121060e093ef02f520f626584d313b11ffe4e784d913c91f7e1d58fdc8f8f09a44ad47c185b6049a3dec243047a0c3411a40b184da0994058895b2bb225323d8c4cd13711e964e68625139516961aa835706b20d6c2d24639935224544d2897d020a18e44db47978d3643e23c3cc8708b64d4a0d9c4d909ae27944d581b30bea17ec4f1826912611ceea52854e8e63278c4dd862514ad1a7e904848f23f918e61aa835b099a18e44d9465193a213344d646398c4a399452b45c986ae0d641ad9269096a49222d3cce720da124483a44f189e2090a2d2d21f096a48422cfc4b523e916661df940e8adb1acc36e45698d86414a278c96500520d5400c835b09e259d487c44f18b52165c44e41a7834e1d6a1bfc7e320dd0d1635982b085af234c1f187e110a90a562ad855908f5098e2dd953a83a7376c6e84065aa16019491083eb20dd06ceaec895a8143009c00c933280cb0f8c0e9402186aa0d640109221036601942cf923d0c1e165c2fe8653052a081c0508ff12266073601985b52b4a077a032c355004244cc14a85f7036601948e382d70db2256c91f895d0b7225d4131834480cb0d540109133057207348fd806520de52ec0b9834b804e0064054406586aa00847f88033052a081c0508357242a01441ac9221018a01d404e87a50f2a019214ac35500423fc414a821722650a5649580a186aa0d64010922106ae48540d985970b3e0a541a5978b07d641bc05086031cb20dfc1ab8355052a00847f882171f5d0dfe013801912620ddc4968e750152248c45e895a81430d5c1aa8295040e00841ac92212f160fac83780a12f1a0d6c9198027003202a40a6817521aa03547d785b525f10d2e1ab8355052a5ba40d985970b3e1804b31846d08ce5cac73a893e868b081c1ab835500423fc490a8051043a3ebc8b48033058b17244e94295836623cc1aa80211fe20d6491081b3004e006406680c5245641bc05482951cea25042b68265117a26ca14ac9a508ca0efc75289ac804300840d9895c83df449410b8fe283a70ff484141cd86020cd44ad877d068901ee2d980ae804300841ab83551f5e0dfc03d831b039a0e7c7de81ef0fb61f3c71941cd80f60c6c0e981cd043e249a0e9c07b06ae45bc1ac924706aa3ebc2dd837f0366165c2cf85fd0ca65e2c30783e32b4a38ca0e6c35506ae3ebc03d835b24aa0c6c1bf86d924b619940e6407b86fe0d541ab81b30b2e167c1ac835b00f60874b5b86010db2194cbc581d3073e491c2cc95da83a70d641ad901120022c8c80c40af8c1e0f8c314407b86aa0d5c7d785bb06fe00840d98359015e0e7c10b924723a2249c4a884f103be07c4b3187d512761fe403d40af86b240041aa83572f160f8c4af407b924e1b042fb82c504c625d2010c35706aa00842cf835b05263ebc0578ffb00f6080c102821d1cea02c47eb82bd12c229341bb971b12d501ee1ab83550b520a4c014828d1f5e02bc7e485bb06fe01ea057c35b06ae0e7c92a85a9052600a4146919d0cd200d41aa9661042e02bc14a81cd8b760d5c1ac924706aa06cc1ad84f103be598c3ea86c10db222a40e640af842e16ec1ad8357073e49542d4829300520a348ce80d903a60d64923803500420d2c2cf8203040a087473a80b123a20af4526896109e2077c4ba87cf2e3618d4057947b12d507362cc868924b501ee1ad901101b219a41ac900106ae3fec0e685a506960c6c7de81df00a61f3c3c387db0fde01ec03a95d304fe3f0c7c8824505be563214ac3570ad20e7c8ce91d1052a45ba2b4c35506ae3f247eb82951f7913c632992590c1e0f8cad3437f806a01047d942e78b665ac20d9c1b3040e0b9c05894150637442c1048e1e85cf19440d982e7063609a4484431b885a118422e85f51216169c48288fb0ed20c6c160940519110c6e3b485570b4e23dc013835500320d64058895b11ce0ca431e88bd0152238ca8581b90ae2223c44588c311322ef436386df121a) (ReplayFast.packedGroup 6 0x26a24d5c9ab0a5a145c6a549ab9a72146c699451d8a3a14d46a549a9924a31324d1c3db0ac258044d149a58f3e252a1f4c6650cce3bd49c48eb487b726941f483db104626a479c83e11e0d26a61fc83e71dd10f6e1ed83f307ce3c921edcf3907b63d3a1f4c9a91c3a0fa479c49a987fe0f9c70249a58ac215949bd95f5134a3c1c1ff8dfe934b0fe41fd8e1c9347157c2b089a3162a2c2428f8b1c9347157c2b09615100e34d24d0c4d92805267e32785650662358a4cec9150cc1266e35596fc933314c4a38499784c2099c5954971a6be532a2e5c5cb0b7e0ed4abd839292af16f436c9632924b5d44623852518dd23a6492825904ba23a2492c92504b223a4130826512e252c44ab49958d621b722b5c1b50a7a15aa4c9c90d024526462de869a931f30d461b84cb1865263602d9658931717bc2f185ac9313052437b9527090e0bea4c3c3d50c321c9a4c2c7710ad9260e15386be930302ec015497b837a4c024bcc2ff03620924a1f4975814e029446a496da6be109c7c0496b87de1b2a4b2c0c500662edca2649618b7a19bca7c40018002002c07c495fa02e48f41d4927a92bb1bac39141878ed61e8c15e86a7030d256e3b0862529d9254e18e818292a317440ea85bd0dae4bccb5c894d8c3616b24a5c03100d5251e2e996488aef15dc0824019803226824a2c0191461250e00c949e855b006415640f5803203d24a0c0191a4124fe00c96ec91b7006446d493b80324c1a49cc01912f124de00c94a8926b0064b27493380325372357c0190d5d04ee00c813a92630064a89492f80324a82496c019182d023e00c808e92570064602492980325cd2493c0192cc9248e00c934292430064a98491d8032533a48dc01927a5246600c938e922b0064a04491380324e42488c0192749243e00c9398830b00640c246e780321b9a089c0190225243600c92c091ab0064961402b803200aa2d6c0190b59009e2928026909b116c4268c86804f18d431287610dc2009c46a870a92171c0c3154909849608f2483c6671d0924161f583fd22c9069e0d281a68c73128431c45998a4a16620e9c33303a5240e18994d691ff10b4671484f87ca213a47ec59d137923ee0208e3291f32a545ed48658392219247bc0812f310d562688354850b16ac14248f38cee356a340cef10d01225601c889491e31e043c843618b7e0d82112c55f0449019e1d9806691db01b471b48eb80da3bba473c06d1b8d23960368f4891c701b473148d780da381a465c06d1e9922be0368f22915b01b479f48a780da3d4244cc06d1e21224e0368f42911300641228259282d21fe2e98a32832713540c9487b86ba2faa432c0b32de921563af96e0909314c4a2842858d6e0a12403c5392305017e05d805e8f471dacb9344ed98b25b22012d199004a412221ec54327d910463b1912886471dfcb554299822201ba12cc939100e0a6421e8259087e1e8c483429991d20a6449289390646255cb6e95388647201c14c893904da075c12c87a3126e0c8c180823a864702b40de81d503ae54e412887530c621d340d181a929ea2614ba4876f064621f4a38880f0a2a212c208840f06ea0ef4263851113c227b4355810909d9096612c81d503ae4f544e44807900e24e414c89330f4627d4a9c89030e8a09b4a4d89948f4707540eb93d4853324e40ea81d727aa081c14c95d90f46241c13389988f4709a43d1443d900e24e412c8849087a240a424c8071272096422a8441138d10f621e88f8907b1b8c29283bf2925096605e864f04b115de2bb932282a71aac0a94807927254e441e8806826f0efc09b483d8e8a5184bb581d72b15201ebcf976a8fff075c11d47c785b21a5a3d8c64f2ed91ebe50e8a1709a628623d2c0830f191e5ea0696348817434c9c290f908151c26b7486518e1219441d3839d1ff11e4e3c694348f0f5aa4054473180321bc437a92a08e1319447f483a11fd919461d283ad0756484a31cc4a5092248d22e4c4a1093e123491c45238a4614ec2978d968b530c1c61645a5837206dc0da8a688b2f06e4299844b0136299a285c709141113c6289850d0dd6154a206cc6706122b7a1adc8a71112299450a43598f262a245bc43578b6e0d9a1aac63d2e810416355810485d30c1417443538d660ad21a5c6ed06264fe213cd2752112489c1f5907483671b8c0df8bc682a704142bb8864820b11c4b7e40b1886209e2050c857116a2ee2014c2c12df5009e425880708660efca25948680430c1ca084019804233a400c80a100520d5401381052da22754058815313f502c61aa8027020a5b444ea80a1124200a400c835313d6148c058415382a602c2082c1b3020a133c1aa802706962122082c1b3014200a400c89d9020604121aac1b3099625920d9c9cf0142247401385a90b2e0d641ad81b313be53cc0e4857b12b62e643ae87410eea06dc4f2850b13ce1a4c4ee83090a761a0c65e94968163040c013835506b6407c86b849324690286050896b004e04c44b284cb12d9028605880a08697275447e94f32e3e390c4ad4105907a009c2d4859706aa0d6c26790f913f24fcc34940b1907a009c72685a90b2e0d6c34c8965099e27e44f893f313fa5accb1740a193ca009c2d4859706aa0d6c3ff89cf15de277c4d593f32e3e279c3498730804f009c05080b1136224644ea40b199d2))) (q (ReplayFast.packedGroup 6 0x1a5272ecd9322013966041842a9ca717444ec4e4d9f2251a483d4e4b87c249ba721c24b043d38de3a987450db92c0658093129c6758fc3d34e2f8b9e1fb235cc32d0aca1d5c35c4e258eaa06ac2634e1f8c3e24ea4afc95f1c3e3fd41d3900c9c3f0eac1d6922e9c3b1d2c70e439ba2660e6c89d4e1d8c3e1ada70bc6f72d7938464ef93dc9c0f26341ca40bf804602fa3cbc9db0d32164435f45638f2e158a702c9f703f9237e35388de9b7f1c5c6df4dff8d6e15926f9c74b05e20aca6f2c33104a64b6c02a8dce9bc301541014ddb82ca488a6eac77113a93746322824504b20cc43bc86af0ac9373e4888202954b0a9c2b246b98de216b227ac4f50d7216b24ccc53515b5063e0c7859692f710fc6624735837a25ec39a935c8e8f30846338c611332310228dc7470a2e146c5524dc98352066c0944dc78dea16b26e1c91d024d36fe38e85649b635e0c8724dafa04a40ac1f190269b4b12c4257923a9b27129c25484a3248535be4a383928d6f1aec35b85ac9ac718642b24d5b8fce48f26a5c4f527e934e68798a48980b301469c8fdd07363f6a69cc3a3075247d2690c9370e4d12fe02d84be99e7021405f4ce981ba492a673c0dd00c9338e3ff877312621c8a193c5d9064d13c6278854c99af1dc43914cbd98b2119a646c1a3033605fa644c16f02c606c2637c21d280131960e086a8982f037c55a4beb8662092c2e88bea980b47fc7f0839f23ed2fae2fe8bdd8d5e1e9a5edc42b08d12f5e2288c26927324e40d84bc981be00aa5e0c5c117812f1e3738720977b243498f4bb7857a29325ccd62b2a692e563a187530cc12e4601b93bb0f565a3a306c607155613543064b8b84ba099c5d04a2f945e096c5344b818b725a225bcd33712152d8e2da85b922052cae06480392da61f2a591c8d509851f2e01c87ca833f067c5264aef857a3232519c6a714652af630295d90a152ad633a828c953b18641eb45078a0e069a54aca0f087e2d8a544c93f0a2129fe19687310ac9067eaf3819e828b1594390832d063d05060a281410055299ebb1843b08a22e024b5c3a9042e25aa25fc4bf18c929967f1839f2401294e36092cd09b214b49484a3383ca0afc9734a31865e043c0d84a1d8ed206f40318cf2942f044400c48fd871e23f4afc42ef85de4f1a504c49f09bd27f63ba94b893f712f427c84fb0aca263496245618a7615824fcc5bb255127de02c8055036127d6075867b2b3d27ce2db943693e3273c0ad81b0929b02240d848f58dc60c1c47a42fd82920bf417d80dd118a5292349c32b1c2e275433a894c8cd71a4c4f8866b0cda197432f856493e357b43494979965e293415e8b32813b02744bc498d813a26324a8c09d12a1251e04e894684df027413749ef813a2f5a4f6c09d1b2527ae04e8df28033027400c4555813a15523ccc09d0f31279e04e903a93cb0274b26413b813a04ea4f1c09d2b75278604e976693bf027492e49db813a5ae24ecc09d1f09275604e95c4939f0274b3849cd813a59ba33ac09d0ce926ce04e950c93630274830424f813a093a4c7c09d252d244604e93e4921f02744884829813a4e5a3d3c09d121d1d6e04e92f28eaf02749a24689813a4b8232cc09d25bd036e04e80da8acb02743ad41b1813a06c22b1c829171515863af9714871b04cc371838c8abf1abc36e4409813a26341c943e98cb207321edc30928e10d466b78d2d151610fc6a741ada66e4c920cfcc3709a630d204ec19f0abe158c1f48efb1e8a06b46ea8e6f006615842b286890eae384406383511e5a0f447b58071013a1e9c9934351818e1a241ed83510aca578c53f8f71081216e44518e928eaf157c2b183e91df6263c3ab8f18931f158cb068f2d1baa3d1434485650812033453f46898d123844b068f2d07ba3daa344c3f71ed50fa67a281ad1baa39bc1ae85bb07760dd4749820d11461b2c06383e91c21158e2af81ad1baa39bc2b18f6b042e271c3658e1107c65834796456387723bea2afd6190abe159447c8f4487d315842b283d92c6d06b61cc89b12c3226cc78c419fabe60fa40cf8de50db2158a0cfc1ad033e048c6d785b90cfe57946e786650922273434488bb0fb227546df898f139d27566d783db06a258146d293271bc1273e6d78dbf0082273a4e6d5e51b9e12444ea498f86ba0e744e643e9abe6263c1f48563949a27542af856313af13642678c6893ab157c2b189b998c2134c62e474f8b2a17fa1f4c6c113aa1b642f7874f006626e44ec89db0b72275c1f4868911761f644eec21703bd276e4eb8f0c93b34f9c4ec8f0d1c96123caf28f6093b34f9c25284911c5e579477a49b9835a067c6d8474f93aa39fc3a795ef1c4a5794734849117ba26e24c7c9d50abe158c4c749d7842e11da4eac55f0aca0e641d283ad1362119478949d38b6e50924e8c59d0d31273e6df94271bc927361cc89b11b860eac77149cb80660834b0e49adac3e26b24e4c0332a2e4e1c4de49c787fa1b2a4e2c48f13870eac23b49bd8066013c106806a93770874ae749b9aac63972414c829172926de2e78396839b085c0e649b3936637541d18f44936b174430049b3874a0e846e449b18ac615941e149ad896a46f24d1c5b917911d3e33286671cd24e247294747953a14b455a43db8a2a1d3c3a389a30e4e0f6a4d1c9a3063a0f6e1ed855f0ac2) (q (ReplayFast.packedGroup 6 0x1fb41014b8fa10e10aa5c2c1d7206513462688b8f099a2e1a268c4d109ae2e123abc8e90ef2504c35986dd2c2619c43ab4bdb876e2f6a843c5cf1c0d0b061608c1a9ef74e5478849b99372293231dc63b1ef532ae77e8cab04363bf2842c3fd1fe13e9e2148f1d817650ca788cf1d1e223e9a841c9cd0b5942062df9400856b1adc15a4b6196c241fe507844b16d141ee1f1926c92ef25dc2d644ef8ba213ba83bc6b7056141d6b9c93daa0e316f42ff50619316412630b861b0eb540ee9af83ba8d1b5b0426346878d1a1614343503993ee50ca819c6d70da21e9c4ed8990a02f19b438989908bb34bfc95e84c109861764b604cf787560e747e94cab842a3eca652c5cf0c012efe071828e96af11342248a488a4724ac21145178a4614b428b4af795ee32941838cf695db2d5c3f44a6394c62bb45df8ce097bf405c1ca48ffaa7a30f21fad34f11fe0fd2534c4b12299298e5768309060632aa3d4c7a9089610c453147a98f5229a21fac3f524820fdc8384a2797be289a403c807162940ae89f83eb2295409e60e8adb06123132812d025226d407e80f91fca04b44cc2489130a03f129424891f89a2b5a5468a4af7825a2bda80bd3b3128d05ee0d0817aa00705c40b281b09c3b05bc99e4b7f8ea63872071c0e316fd40063bd87750d2d36c661e8c0b028e2b626d7cdaf1b620fac1fe90ce9ff708f45d782429d9f18946c043c78b460f3a145d6770b460f1a073c0e701c63b3c1454ff98c2a0f5268ad12f1a2a40d27f4ce372c8d3bd63bb8ef49ac70c34ac146158c2a358a7f2ca0b168611545a04a9d953a597c4ea4fe189ee12127eed2310d9645327e3cfc7089a10cc5204fc7949610d462b4d39ad7653ec69c424f8aaa5abc1274dcf93aa373a5d7c22b063d097e12f8b4314160994592425f84be09741358bae84bf292c12f8a209f874f3c1474fbf989228fc22a8c469dbf51fc76f4905a2d6241481e4fbd9c4a13d26ffc32f1bfd37ee6fd95029f6f4f742054f91845e3e421a9c1b104920d4a7dac08d047d3a6ea998a972b052f3674d968c8e9f16743a74b17892a4a22579cbcd16c92bb65768b17060a2bca7cbc91b04ad3e560fc89229f2307ec2d645dba6be176c276483991a620e4aad4b2b87fa45520bdc19902f523f62ce88fc87bf0f7c5954a7f8ef229fa7c6c3a52b213e1608797548277070409d40fd842e03f26d2c4a91b4928762288a1c8a3b14cc28e495b8a4a256a4a1d539128503d62c980f491b7164446d4ccb8a7a332a490c8e91241244e47489129ef706e4a0349a18ed226827bbc0412a2d3dc6220946c9cbb13dc2c983d500461654244491183c62442625c0351895278e19889e281fb00cc07e42d78b660b5a310c7670c41364e07496e29b070c1c95d4ccb860e360a5e9c1c117a525ee530897b19952bc6b408b7695d72bc491e909d07e249ea1ecc3d907de2baa1ecd1db07b247825abc49f16ad1fa672e8d930fd1397691d923f095e435230fc8e90c3d1cb63968cce96af129472e43f3a47a48ac1f9923a942b1f3450a4b29a67a08f250acb57142a09845944bcd979a096c65b4f6d84c648aa7b5c26719653d860e98f609ecf085c8044f63a016085c8a44f61aa7a330a732ce650c053d6659b82c118393d4e11e93cf04693d467ea8217223911f63af847c9e9f307ca738ba09e9b2fec5db8c1c9e974c6c3134f49874a46fa7a2c3130469384e1f191d896ff039c0d84b4d969a0fe41fd8e18969b3dcc1fe8e1286ab2e145bf8b4d06aa2ca27a1c7790db93d067e883fd1fb12576394895d0a991d1ebc4801b2eb916a62d48c08881b1d1c2068c208b333074616859918493cfe2d1861b1e733aa42b24f3391aa131230fc9150c3d3cb63ff89330db24fe2794cf291f1a0f8c7ca4f2987fa0f948014089811208d2561c1d315853c9649b856489eb13d42b24f23926620a278ecf111f5208448824f198ee61c9a0d6c3e303593c4e32290129e23082410b82151f6d3c36a6582dc87a3022c1e84f078bd616b2781c3dd1fd536666cc8fbf04123ed2780c2f113c93bf67eb8217223d1d5e3ab892e9df7276c71342c18582293277bc6ed27f13bd637585649de31d343934e1f8e96387a777c67112293bb6a5a930e9dd3078c0ff89118d0a2442772c59b0b461afc3ab4ddba6f2376a4b8c971039d3b8e243840a8417082caa04b13962658025e5cbcb158a14ac5634bcb8a5e5d82058cb3716622ce45a08b2501622cfa0f2cb6103ca2f2a76fc9e70fda16b2769c6b50d71120624092e49d9f0cb40d84ec58ffe25143914ec18086273a58fc0332a55145e28b8b1e872f016c08883969cc7398c4964ebb894a11da089c8d502263aa20f2c1e519150e9e486802b01b604921cdc39b07420e9c8954eb787a6492a2c1c4910b053ad659e8b2f164a2d041aa8b389d632d9c5b284cb16d125e60e78f8129950c864bc8a4d05820c82754c5cd0d7d3a963f682049b2b29346ca8c329d3f071cb434e998d6e52aa749c5d127793a460d4862f04ad3a1605e963b1cff11b4a8142b78d6e0ada729c1c706564d249df8e529ceb513c9744e6f897a159230fc61f0b5939ae729821e9b33085c108910c871359cc1c48d988deb1bd4378898a9cd327349b04e65a816548a731c043024d24f62db85bb127a45626e3c2ff0de2371a34ac5bd13b6) (ReplayFast.packedGroup 6 0x66c2bd4d979aa2149c6cb5105842208247d85101892e2f4287ec4d318d5406680c84992021353603b8477194134fe3968b8904da34fc6a648b39166560a681d7690c0e13645e84a7991120942290ca9f1576148455844499a064a9c226844914f143de809935ea1e728fc62482651749439684780c520151b263b486c8a1a7029c4c940bfa782273c05f81029557181c55584cf17a12c5e4ef8b16a03f4e0c12b4a7ba89e094252fd0fb28864a423f1d2030fc6407a507c0dd27fd09a650790d314f609a452f50e398b254cc71e41f583ae07d41258bdca1af309c1368c76a1ab31245f1ca3f04da3072589c0a5014e00aa35bc0a5014e1ada403cc39183609b451e46b7838224744c9451fa9124bfcab444259626147c40344238d6e3d7205dc425084602ec5f14a89a7c257842ce8a88a1a709ac1338cbea02731647c089132ba2094266dd3cb0eaa336a17bc3ab074a4632150c2a105460bdc0d381b0930717644c145a9a6be07f480980550855074e0e985a92a95260605b89809a07595c9568d029d0337d42dc930f1d02268a867ccb31a0609b45384f5da9660b72758d6411d612d5e5ab84c49c1305ac09147e38fc6123c25283e524d52cfe52c848f094a2cfa5dfd14f0932455a59fd177041a45420b5c16b02be06c258bd3e909f239bc2e44acb894a123c7ae4ac5a4f249f4255922a8cf3536495c86792a0d0bde0d882f7177d18e63758e08804f29345a38b4316722cdc59f9709004d17264ef93e08a77172429d853916f9172656585371589125e31c85c9162e12ac24b4b178b922c5c91f48079626201cb014e57ae364bfc16e4cdb8222131427ac74309e92c5666d8b150612360231cce570c72490c247928a8a3f580c28f85391639432e4928c7a8a1b04fc2864b219642148458e4d379a6e331c1368a8089eb1d2c3a984f4a07f4ae4146810b024503a6074903e9f7f00ec81a4b578e961d4c3aa84f481cf039c1464497892e48ca50fcfbf16ae287a00cc10f003118a60f1868502de058c4fb862893df400c2a9462982de058c4f7436586ca18a285cd3b51fea0ffc7c448419e92210285ac60f0509351e6a38a4ca16728441f9845116ed42860e4877f0af52be657c8bfa9803293461382bd180142566d390f49363293461082bd17f925de4d8909512ed427e01f80351f3142163738722a0df26340d88409016e00aa82ec98d03620214015505b991632cc15e8d04a07302947314ff38ee634827e7c21f04e13d2605380a517792536042894c9e2329345fc82bd183525de4d889769cab037c4f24a85871e0e442cd8e5494a32a345408a5b14a22a0c0a98a84988b2fec6068c43188a054c6264eef83762be2690c8e91a413b4e49b933897af2f5c51d4eb1882e06c272cc3fd1fe5384e03e8e58952b0ff454a4d9b9f4612c480c4d4b9fe203148374c99941a5ab450c4a2d945a28ea54ac03b1b350fce223844314310fb61f983ed07de4a3a533ca6715290d9698d83648b9b173464c83fb07fa47c264cd05d07f2416a579cc9915e60fe47094c99a39647c41f091da95e323a4ac18ed327e91bf6ac28d4a85231bf457841158522554408a4af3a3920f9c8e0497b93c202a22e6d1cb23920ffc827427184e217742f488e9213e078c3428eef0cba40cc7a4427184e21734b8f94588b9b173413883490fd74efc6e481c914620c822e6c2710fd6118422f85cd0b221e244bd8dc903924ba40f6812892f70d24b4293bf2a8a07241c7903915e5173613887eb08c21b94280845f0cba0d243bf88e90c06502c2e785cd12f637249748af39e2233dc5b68b67099e2bca4bdcfd7238e47441cf8c988b9b173c2e68e2f2df213047de819909f215ea3f5c32304e11d5e4029696850b16d4ad2930e84e3049c6e49545213e174413885e90eae3bbc0ff865d28be2e147a44271a13e17440f6812903823a7caa28dc9024e194c9e0943304060914322945f29460a142ca85bd0b7e17acb089313295652243a1874b12f60b047fe8faf033e32ac7588237063e393437d93b10fa61fac98c82710c5603148424eb18e462b0c532497ba13e174409381ed025207049e08203286619146e494a32a8a0a142ca9611262617ac74f897b09ba275c1338cd8850b517c1178645294608b474f88e91d623a64142867500861dcc5374ab9a94629ba4bdd09f0ba225ec3c4860294c7298c4eb8fcf019a46ea4ebd2b713ae2aa42678ab89d6323a47c8945e89a31344758509f9b924ba474f90999e222f52531ca63194613640965095846616b280bcb41168e2b040a38b309ddf17a447485dd0ef25a8c5ca866127b65ce477786dc9e931de4474857d0dba2754156901703fd33de67b8f491fa1299653291fa92f70e644bd845d077232668e391ed1956447c57b8477193252424bdd1ed1fae0e648ef80cd212a477c4bd91eca12b0ed48e88cab2f2e447a4bdd1c712d6447a3d4c7a912f532661f183f923ae47ac9bd8e8f09ee3262844c21504363ec27a5c5b31e960d9a80bc22f09dd1a36a65868c85830b0459a4b798b6a2de40ef4aadab3a0f0a4ebc4d909962ab24dcca4d13ae26e237ed6810dfa28625b5d4b503bd0f661ec91cb251a470a57bd1c70d96447a096c12d15ed2da63618a4c96a7405c3ad4a0f941e2d4c1368b6a897f12fc2154a95952a2da23f6c1112996)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x293426d869e920b081c4bb8c2f127a379c75d8f29120a0314512957c92ef369c87a86bf881630ca2b4c31f0aa2529406e8e168a93067ca2c877f039215ecb53817708161a7c52641ab8bee17e40cf877f039215ec17e81252d4e0b44a2c89af078652c447485ed0bc216b435f8ee50356048caa089f1131e185418f8179011d06ae304893d0ca64f840bb831f131e01dcab58acb0356152411e80dd1c32576c70141ab80ee2a546ee8ffd2bd639da092c5f90bee067c3bf81c911d217b42f085690b5a04a42fb81a1035206ac0878e6b13e2517a072d3dd27c2039409245698bf217dc0cf83230efe19742b4954513bd15a64bb85f90bee067c19194590efe1974a5889af0bda55142d188e913b619d474c8a4d19b22a8c11e80dd0ad233ec26a8d309547133c40284db15dd25de2fc85f705fa049c0cf81c90efe15ec0bc85499b4e4cfa17ec5f90bee067c0e4877f11d217b42f082fd0b5a1524121823b01024694aa08125021e27c22a4c5ed11d2178417e85ad0bee17e40cf877f05a2090c11d808113e24694aa042fd8bee17e40cf83230cba07243bf85ed0bc2168c17e82d1048608ecad58081234a048c9e28e9112ed0bf647485f70bf2067c3bf85e1064617b42a485a328b207242bd865d135e0f0ca58820705fa090c0ba9541149a277c205869f9866135462e42fda10a154417e893f03a637fc5268aa31e721a7c40291b7222e46e41ce84768d3f2934361869f13612a8e76e86c31d7d15262fc85f7033e0c8c3bf865d13b617dc2fc819f039206ac091877f0af61a5c2a48aa321ea090a551cda704852a6e66c8267153629d426a8aa2825b04b47b08a1d1945469e9e281c9131a117c0e49435072146963c6933528c1468e4fb8326954b52543278aa496bf1d0c5af51a1862e090a4bbc7ff13e225dcac64f3993be23cc79c519f87ce48828cec4bd0bae19cc35f519b8ffe264a32cc15d0cb1465e6318c670c4a3102812c91d289d32c63a78e268e9b1d143a68722977f32c45df9024a20b4414ba2519582521b644e89360a3270384aa6518f8dda1dd43914b6d93221c4c3ad4b6796ce133c5b64cb1996240928c6d52f1b26543a4a3c9470729462e6f382171e5146262488fee9f13163c713408f823a023a75dcde71d7609e2482c9051bce228c7944be197c244ba794cf291f1114263418b46834f10ac0458509034d0d561aa8b64927b24f49c54f099e124bf28bbc1d500ba00aa3cbc7970ac9456e2e0932a93b3078c342946f27e22762284c50907a90d561aa8b8693a316444e8408f8092023a896c91321c518b62d8862d26364c12884d5490e1126664cc9177225926666268999188d43f687e8a4c976f2edc6014e4ba21e091c8844b6987f2392a2b4c0650ad209e227fc06520a62da413c43d189fe0f428a8c5b9106144b6574853318f53ad675a8b34a20f08cc11d50cb8d7239525c5cb8b22a13fd68ad8a4c9f731d8c2b84f039e063fd2104d1071f5a08247dc4feb818a41b27c4cff51fd60fac7c4508983e25252291c3850a452ad68968ab49bc3517c6f082529f2f3e5c51f45198a32432a6b0c5570ab615746b04f51a1123d420c7c18f1ae545ee526856322f609745268bad09a62eaa543ca8709a62a0a8afd44f28bd42b680780c5212531d6b8185528aab25143578554952f244410249a9952e074a492c48f215914664d489250a3231d228ed15f184d145e28e8516a1374054062909aa30707044c9517b9492134c52251778a6214f45714bd584ba2eb25c5cb8b17a945465058a3b04b628827cbcf97183943960629028819303248724f9784c22e927b6c0ff121d31867b68c6118f614dc6234f6d9eda31042968c4c9edb14ac2988c6699e709246794f3f936e0eea780c17521293bd65988b47060a2cca6bec79f001601aa653c307194d14a628c85311af9147628e85289d8b23a47cb44818e823b120a1c1430901387e02a915090170cac77a430f861e202a07ac8e901e92f260ec8bc88b0719942c147978e861e5a1c4c59507112fae0ea8bea8d271df4349409d865a02726edc7531c3d27c630b8f3e82c305846ed42fd8dee0bf24c3c04313e119ae2de866a9193020c4c3439b87362322762c74d1e012f0e3b88ec496430ea45e14517abbe145c5904ac5958a3db28b7c05d043d2a262f385ac88532a242ca93e0870f0e1c21440c9819a03247c94cb1894a32c20bdc17b285545ae0f89376a2d3246c96d4bb989322ee2487c1e30d0a243a8b2cc4d183a0c14606515f837a28ea6cbc3b708552d5e0de971091ab3ccc46a8b5681c7038c14445298a52365a8aec0a900fe01f4344515b988e134c621473b8e760c7a5cdc24b286516a695e8e3d0b5102ee213935f01751126b2b8448957f0724a1a419d833a2afc5cd5159a89e4b6a2bbcc09184a2fdc2bb8c229513578409f8a88a2a309240fe452183e6248a28fcf81084e147a28dc51b0a41453e8ae84b522bd108e21182dca283567c2ce95b0a26b28f461c826517451ec6a4a87b088532604214512d865a0a22507c22d14f11ec650787b09edb3db48a34b578e862d5a588c9431622407a895cdff05b944a67e49195073e4672889c6a72ee1404e2ae95108f3731643cd4913ac7602e405e8390850f244c1438a788f37404c7c085912d8d0a762c0829d0f35443649d88cea217) (ReplayFast.packedGroup 6 0x4cf4a19470796fe52aa197c0af008645720c2d71b030902be057824685fb1294003424786620cac5f240d7893e001a057c681065e1d643a480910cc2208c03b8ca1127a0a5c3e787d30fc24c6417e80af0a2a035a057c6530d0a091c0578f73266a0204b108eaa848f1a1479a8f2f266a01c40408ea3048e59f217ec7a52b0a05cc11d40d78122328403b82970fa64c643ea88a9065e24f406b86531a9a3df475e95a1134625dc38383e11db20bf479a4d4d815e0fe448593211e765614757432f865e1b64aa2432f9a9a551419792b30d0a078c3aa832b1eb935366a687552b52001c36c89611f124f2c0924d4da88a024410383990d0a01dc6508d4d0b76001c24f848f1396372c8c98dd693d7306c51e826716691ade47486b6849b093411e498985b2280a36dc1c1090b23a405290d286ab070447493fb21a605ea17dc12705b21f04501413d827a0606a15810d038223a435b8d8a827b0c447a4832d226204744f5810101fe22248c1831111d2070409e905d00de260416c82db0302262424282fb0e62142a17dd6d10db61b6416d82d3065a381417d8829207e5cf42ca85f50cba4bc4701849706a9460e89882d3230544c689892b123070c4417c513183820404118867991d224b217cc13d0cf20be2895c9132a05445e81782171f0d039e33a80e68907120c9f49434a13b25f40988697259a4a42841c74305462ad22b6c77d059e15b283dcc1d15b60c0c6064f618f1a049a79cca7519f6112c68944f58556087a260c4f509813cce191819e9def0cc473d891313be1762778c5b5139527ce25889f29dbb0ff4b4c4ebf8732114a6dbc2171061365e76e860499bf16e4019821903bd32360668c8c991f0eac04941ad8b6a06b447d429d80ba13aa034c4b500a220c414e8068991b0e8c4184bed8f564cba5dec4f72a652bbe16e92d1278e073a550c7430f023d724ecc9f7272927463718307191d06165d88699030a19bc7994941981253fc61246e98dd252da492d07b251d245e4928aa081db0c74076891691ef0294053919a8e4f1ffc3b885e50be2421218acd9725b103b607695c0822f16cc55140ed8b7a0c743ff89d1022e179c393887f014a029c2fd81c1121a1a645d8866f0ce20c54076802b11ee087448781f313b123de05287ff014e2434076894317d903b607f80ec8e4f274408b85fb176205d4aa0831d047627440b180a5014e045c2f385bd0ffe16b41bc867111ee09344868c88822f16f44e8831d0ffe045c3b885e50db21b9c3938ebf022e0c743ff89d112821b6411f95452091045e08b8f8892831a3c4a049d1863a57045778167022e029c4e880a50ffe24348ca4aef863a570405389d1014a1ffc57786d917792bbe08b8cb113a30c7448bd5c1014e1ca40ba87ff014a460a1a3c743068d18a63ff8aee86f31c6438989db2105045e18e87ff022e24c49fc83790ad3555c1214379863a1ffc08b893127f217ac2fc85f5176222f43b9831d0ffe36dc778912a822f25f42b48465022e17dc3778eb8822f516448b897d0ad21194639831d0ba24f6ca198117003627443948ef727f218a4374837893a30c743ff85bd0c061b9c7788dd4922f0c747e78f2d0dca389c2b4831d12fa1194464d50527f115a618e824313a2190c3b9831d2a8223242b493f891932744464954102de058c0528643063a1ffc37686e9069e245c0d8842b12ea421a4a9ca8108a234d2464c6430ee6337c18e87ff0e521c9c4a985bd0dce23242e78c8d085527463b9831d0ffe3d8479c87271a4224cc4e84f61863a1ca47a4c17504853ce60ba95c093a316f44e886029de336dc45e831d0ffe1d6443f874d0c7e19044a282dd021e57040ba944f191136de6db831d0ffe1d3431f8641128a191411d864b046a0c54772c6711c4d36de3b9831d0ffe36dc75c82431a4224dc0ba95410b8e4fe26dbc773063a07046db85bd1dee4fe43a587511dca52ac0878e5502413b962c88fcf2d8204a26dbc773117a0c743ff8ef10dce3b946ff8db69dcb1dcc18e87ff1dca3bc484285a3176255145b64db78ee61ffc84289451df60c846db8fce9de317447e74ee58ee60c743ff87290e4e16f449989311dbb502c7e74ebf82ea3d225b5c5b516d526d62df89b49a77156c2ac8d3a9107220c1b445a780725584b4544bf835212fa1bfc5a706fd144626384c30e861d2c28889ec85434f7424b40e78542039a492cebf094e249275fd131092642a275dd3152a4e539273dd4952dbd380e88292ed11f1377610e832699af3ff479483a5075648441f590668af315e42bd877f08cd334e9788bd299470efc7b847978d2e1c543cb4c3b876e5732577c93519ad2b2e3ad8694954700ec61d94da952b334c73d8e0293e308f43258231063d25de03b8263194115262a49298920b48bc90e83e7245910061fc840090ff1d1477845498a925c3491e469fa6fe49ea2e3c65d0ad31d6c77d454987f60fe484e44eb8b9e0edc2e343cf8cbe197458b43c3823e21fa17ec083008605cc054426f8c863ae20d5c9b309d506962b282a304dd04962fb85f9033e1dfca5881c90af60bf409296a703560f0c3aa81a5065a1d44aa095af0cfa05dc07095e1063e3f849e443c38356168c2fb85f9033e1dfc0e4857b05fa0494b53821d06465164a58865d135e0f0c4ef86750a9215a44fe83cf120a)) (q (ReplayFast.packedGroup 6 0x42f4033956d217d169e3eb879f214e00e47c690c4865b3e6419690a687bf582c3e7432d842e0cb4862433189562d8a196c007075643244f489c5138e0fe41f183ef2186408c86390bf09124302195c39f2f290bf62df85cf076a1802143d457082a150c2324069806601a2123c22b050d088e189918e8417331c670862519b904de2938136828b1914b5240f38022006c4c940d78b722b82057c5b51b95001e6f7800680ef17e4a2c40758d4e1b22003c007174a090a003d541015e01dc198832b000e14545a68f96800f1a040578077065a0cc41238653047a0884ac18a95000e38646f597ab1be1001e03b80070d0202bc1968331065624f406b8177063e08f437d958301e639dc72f8e4f00ea22943d58b391b5503ce195832d02ee0c7c37d868511f6098c3e9931901e6393c17e8f7c81e70cc41958f350c56194c5f240d78ea20cb43ac87490eaa0cc419581451ce205342d3823d2b063cba003c681015e01dc342832d0eb20cc4111820b000e39c447d85bb0f9e1f4c3f092d726322d3436583991ee603cc75395831e5e0f7cab68f46800f01dc10586810d0a0fec06b8263000e36ac1d5952881af035c03b420b84162e9605795409747174483a4b9d8cf658a25c7c0c5019a42422edc5d90bb51a5632f865d0d2924a64b3867112ae5e74afb87190e2615944948e68970b1c7c4ab4b5b901641ea401c70510052d5e209936c96a70fac992480385c2200cb484b3d81aa3c22479c8f30815296e65b8b6504ce29d2345c7e91b4a2bb42569290827304e42828d89255518b6345858b0c5922e61338a5a8d1716c434588b925d52ce601793109357333485580311f6114a629489aa8e5f3fcc2f683790e5d0dce4549350851739741b98013002a0a2a592c5b510c22c7e3ec930e95c300f45c095471afa1f5a556c64b015129662e288b09467208442b837d077e11ca27cca331b4e29acaba84f90426066c2ba846d08ca190c737842a946715cc38c85528003000458f49e1963e002c5cc485f90be11e24c3c7d9116117163eb803d0b890e262d18388930702bc4c3497bab5e305a318c035191d10061f78400870f1d548d1401f803e0e1a294c52b0a51088e111863092d30ccc05843398eea0ce24b3c753210512fe3a984be8e8f092c3a340b7816e595202ac05519e512063a8848083fb080c2ce81d50b2245a40fe489b837e2d5a42ac5bd206507d619881f486cb16cc1b2482f83ae41721a9c33106a516ae7128ede871316ac1c4469383ae1a4a1c3c011070d1f1652c90188f27173c556472f8ffe421231ec5bd170918c65a997228b53075c7c844d5a05e1b2c8274411928a2d6a19cc6eb0671046e2f6832d06260d2c690910706f102c608d8a3c810b22f404280b10656071c109c11113c21e4a058cda128421e04a588e9f2bb2532418688bd0f8e021411b872f01220c0415c832b01625c7c109882f0822156c26a86310cc210b44118da721ea38442058c670c7a303a208cb3d148a09745d540b1949a194c05884110c62198421685a9182229145708c6912d2259ca6a45a9949a16a45a08bd5149116a642381b9037a27fa208ca4d222610442ad85a88e5f19147498de0882330445708c69064a1b8c09984108b5329343af85a916622fd46098b9f09a628ca2d4ca4d0ebe444ca9f88bf22f61b3226acda12bb2293488988bd28420c34a648e9f057252c43c0971f0396084c41785a909aa2cf46088bff148a314421d872e89ab1d7c26a86cd117e54fc5988bf514662e7a2d4cc07149e31b4bad8c5a81632ba463d8b47180e293c63681b50ed2134c4238a33085a1e445d94085917a508418694c90f0202c4216865d0b521f1411e8221010a1cd23e2c5a9016210b445e9421061a5324aec8e9f057252c46d081cb08be20bc3e2863d168e293c12e8bb28f8b2e7c598825d147118f6526875f064a1b8c42a8b39166e282c5978ac1164a15742b586a70c7a1f1242ac8550e5e28dc12e8b9c90ab290412e8ba68e5f21545108acd174a018c05681b501361cbc2b548558aba293435386e3064a1d7c31e889b04ba230c42a8a42905f2cd45d1825d14791cd66d88c368b5302c445e94c92bb22934a1083011d3e0ae4b8f83b908ba154c2d4922301ba08f22d4cc4d147e311c39a8c40816322f4a10830d299252c43c08da10cc21e4497695051e2616a4b8f823d105e358c2a98999293a366405845a99b4252c43c086611e264bb43c89421061a071c11e941f02220c8c7018eb4834f010c0b9897a8113011ca1c4085873211946d0832b2962576474f81c7047a14040d388b3292a022411a80850d522e3a0d3c3990a021b94232862f0ba24f6c4ec8e1f0b524af44a681f70a0a260c0d34a898be62a22752cdc90855175e26284c30bae0e4a666c033007a3e7a64acccd1aa60af464a4ea384863d1411e4b639f4a2d8c8584e478912102a5b1cea321fe440c5b190db1c8e25ac10b90f1138e1b2c23b902d07c6102c57690e70913557427b85a306e21224b3589b29d4743fc5b190db07563e925b1cea328b20ed486f83b921e23e94858805116c63232751cfa5042e42c2625c0091895375e02883a51b6d372e10c957c818f031c1d688309b175c2cada842b0e965cc26a6c1e30d0a4cf402a805919110956a2f82550bc20812650d5691d491ba632486e892ef) (q (ReplayFast.packedGroup 6 0x72410f81e30bee52c447484ef199235040c383010486192c73144efaa361fdc3f8886b117e52b466287a31a59122e00381c112710f6e0dd8af8870f008c50741cb870e049c0e5802907b6433c233821f1f0254dc38443db800e0f6c6e48387024e072c014820711f623a41cc84ef2946095c0f981f1123a1e3412185f30bf629bca24848b15ee1484b4287750f2e17244028d368a4311a48bc8b8889df0f6c093802911f6087c4848f6d0f19122e64a8c1d04da2fca1edc8fb045a008c093864b267e08f21c3c12711f6072c62c822d11d200a4a4a81f3123a1e341179089040e0e1c1cc83db08b60edc1dc85f30bf6443469f8f4d15ed0f6e47d8c59045608b401490892a06109c59681f7073200a41038a6f076a17ec4e08d3f15ee59445f94387824e23ec0e58c59045a23a4014949503e624743c6822b20f6433ca9b838708da433c01488fb045608bc10396bf1bea29bc37d8beb12be16bc0ef87d326322f8c3154387a92a07cc4748c59045a54dc48e822b03925a1448988cd07d227f418f43598a42250a0e5c8fb18fa57645268a2b0052526c3bb875d297e23ec1658c4917f6313450f8c47181a2b6c353855713a2534432a974e80532cdc0148c4904d628fa014c085005101562df83b9281500a61ac86c100520b741c340298052072c02a88fb07b611943c843db91f6525432281f906b22cdc01481cb0d02015453e838705720f6c53081bd143a114442383750fda33221edc267147d0e1e1c38b3680532cdc02a83590d8230741338b8914fa1dcc3a088fb04ce2a340148a05097222e40d98dba870f32ac02a8a7d06b213646dd42df8a6a0f6a15dc10104e7010c53741cb800e23ec32283590d8223a42f585df039603d47e785ad0cea108a0e5c8fb0f22117432283b9076e10b42ef85eb0732194c0e582df05760e1c8f68fd7238e00d41b286090c1e09cc8eb43878cee0d6215dc3590d823d6415d42df8c8a23a4a65868d1bc208bc49d42bb80aa0d64360872d150e06ec1338b77108e2dca127cefd15ed072e00388fb0c8a177c2f5879106b21b0447481cb13b616b41178de1054e263c34a41cb91f60ae43c883b7085a01541ac86c1039628445bb81bd108e3c345b941cb800e23ec32280550bbe17ac1ac86c111d229f46dd84d905ba0a9c2b28931127e34ac2a585292521015647d877f00aa052e230879080ab26bc47d83590d822cdc02a814b2dbe072c15d8681070e23ec1ac86c100aa072c16e414b8b7e4caca058e7480ab001c47d81cb049e1dfc32283590d822cdc340814b002a0dbc0e48efb00aa36ec26d831a80ab001c02a89b301b6102c620414b800e23ec47483590d82072c24582df0efe19147ac85012dbe2cdc34089e502960e1c2df940b20ed0e1e67b8efc8297001c47d86450efe122c16f89e5039613bc1ac86c10486093c11696df0dca2cdc7488e65039216f42df94cb0af218e40bb93e1063e0ce46df814b070e0c6c1048b3f153518e647d81cb1f6e36ea277c8fb0396093c116864506b21b043bf850104e6122c16f8b370ca652f411b84ef234a1bc483d86388de323ec0e5865301da459431ccfab1fb63f9c7ef909f216913be47d877f0c8a5b7c10b810f000e0724a5e8efb09de34ac4be878689df44f489b839f185d093e47d864506b21b042808273166e23a41228253281616f412784e913d234ac2778839200a085c8a144ef9f8a085c888424f91f619140fc800711f6517c0cd81a903961dfc32283590d82094ca05823b047a069c2df85bd03461404b6f86e509160b7c59b812711f6377412788cf0df218e4538448b800e2cdc47d81cb0efe191447488b90456528c129879b14a2068c0cd81a909de07ec532874b0de21ae42de85bf047a08ec0d383111b4e233c2458a71881636ea277c8fb039613bc45cc8b9193d13be47d8645045613bc1294a6583f60894155809c94a3094c37b8e1726820aac6f249e98efe0ce437585bd1bfd19de3608f5886b323ec47489e914ca0d6432285f5169a001c5458a650cee2d543b28a11037627a41ac85dd0bd21de447d864511d23784110863d045e08ac1568dd116a224fc1828b75285a1fec404833b05721b7233bc9e914ca0d642ee85f50bd223ec3228a8511d22a545388ae11bc208bc115892f1ba219dc49f971b15022a0c2668a5095c323ec53283590c8a27a42fa8ae111d21acc53f877916712d363598a7f0ef22b8459cc7912d261192570c5e911d217743bc864513aa24fc2fa8c59292a438c77b85a8952b29941338c1c951729945428cd1151a099c5be4a8594ca27a447d88e906b219142f485dd126637446ea822f1bc12996aec89e996f62a2c13582671aa6021466748fb9f2e021487947df862e0c2a3acc0070ee63c92397c0070bc223a43b9898f0e5d1d5632297888ea3104c5424749839211b2364c4a5094e2d8a342cb8b010a097a340cf6b14e118b6aec8a4c8b4f021416e440187fa1c1431643e1880249941f0927e87d329941eec3dd074a0e747ed43dd8fbe47d2196c6432a063e9a063c32d2176031c41190c12192169c85f83dd0c1e429c1f48f988b4f0cb485d80c70b7e511a063d0231f32429c864944d0fae1eac86485a72182429c99780090b6a1a0406390c48d03085c85345a7a14e085c19690bb07721f4c98c87cf25ae432485385b50b4e) (ReplayFast.packedGroup 6 0x516435f4261839604140e080ff020205d40bb953704c204744f6888912d10986082833312fa07040a688e9256224b40388261027a23fc8fd90652416045e1fe811684c33f3434b8f1123dd072e0e0826102be2544130953702ee04141f48577066a072a2bbd5370e1205d42a281c1023a27b41b8847180ca00a2130c1c10a8a2a34082833312fa049ca15944f021a5164884862f04c21b64205820b95024ba41054261a78a5164a278127066619ac205820b13c62ea41308a428417119ca4a8bd082a750ac08691090ae615144be818113190416a2c897d0a8a2a14a78820b0842049c15c942b021e04140e08a8d08e21b640a94471821a4424335815388163082082ccb71972330c65d8c83020a054c3558863193a22fc09e972f1981082e0e0897d0a8a2a14a789537151629f40948a8d2562082c541869708e2072c2bb89b088e332dc7888bce841707044be8545150a53c408081752a6e2a2c53e8751151a4ac42388ffd041615de60e817702ea151428a80652a660be42bb4471996e32e46618cbb196632fc2388625250d1d46094810d11d224b46e48a950ae61d4468d898c952b44245758cb29517151454a8a8b02d52a5607f8101038204744f688892a6e05d454294f10a8a2a543848c1a952b0dc40328f96950b53c4542416b838223a408e80ff0202057c0b589810f2e0e42546d5e1289e1cb2241c1c11516120a542c545151a2a1408884c72a1e108435a93e8950b2a1460d41e783ce14841204a8d8a8a25f40e08a8d19b21dec09e898d021a015c4f64a8d8a8a2a2e08888e9038250ac4f680ff0202057c02b8981131e175c2ce93e88907044426184c70d6a120a543cfb508552a1661184cd18412a0e7e785d10bee07b2540ca150bee2f4253ec1c126e129c615c8a2a94cb1e5cae64a61822207242098417231a06c2528d223005128761fe802894231d84a8c43f18ee62732109c21307e20ff48ba4213a08a0fbc8214007800e084a27cc00709f124a600389288d2b001c34a4489800e12220d3c007034d09560038254941f001c723494d800e25321bcc00706f1144600385108983001c26049d9800e2762506c00715950f3e00383ce940b001c8d341a5800e06924a3c007128d039e00380e68357001c0d549fb800e2a922e3c0070b8d1966003865893ef001c76049ef800e38ca4f6c0071c1127a60038b6c93cf001c73540e3800e038a4f2c0072195172600385c893bf001c58b49db800e27ba0b5c00702d502fe00380be93a3001c75849cf800e39524e6c0071df526ce0038c88905f001c417498f800e41ba4c6c00717bd2156003885492a3001c843463d800e18f249cc007209123ee0038ff8919b001c8014615800e1852463c0071b9d22e60038f22874f001c1d3484b800e36fa41cc0071c0d20a60038d6e900b001c70247ed800e31923d3c00713f51e8e0038bdc8f33001c4fb466b800e19aa204c00708111e5e003898c8ed7001c4a8475b800e27b2396c0070f311be600389e48de3001c4ef46cd800e276a354c007139d1a3600386a88d13001c4e64681800e2d2a33ac0070ce919de00388288c73001c3d3460b800e1d6a2b2c0070d11036e00380da886b001c2b241b1800e06c2217c7790bea4bb4305842f17b232d421a8cb28c171de4b5185f72a0a18e459386770c1518e631c825d0bee2cca33bc2d31ea118e62fb96a30ef22834a828f51141a0b4c305cee9220914a6372944083af001c0eb9060895b14d40dc94d126ea055a198c4ad0661050e0118bb10d32050c1eb4521800e253411a44efa8260b4c359877b2d261b741418990839707241cc87891fae049c0949685289204348e3839f2a9247420c9cced1491061e009802306b100a60c388fb0396064c01488e9070e4ba405c902480530874014438780260e1a0c9c19321a90f6e188822b0475072e0c990d5030e072c0c98773204e00a447d85f90bda087432f93d51cf608ac617831f04864bc460241cb800e00a40c381cb09de23ec322819311d217e42f085ed043a3a4407a93d51cf616b411589e720f604945268c1d07b628fa277c5f70051072e01482d1030d064e01482d5030f00a447d88e90396087c0f9852128be08b46e18127000e072c01485f911f6087c0f985210326244ca2f822d0c8a528c19b818703e217b42fb94b1040e4cac3c684ef04861dcc2e487971f5e3d345e78263238d148647480b5295e092448e94a68327064c01488fb043e07cc0e585ed0bee52c432288e92946248450b86b520f61d642a9831f0d2e34ac4cc920e89df1e345374337843e07cc2f694b10c8a23a40938dc928be528c490822d123a04943c686b5048607363ac831e830f064c0e580290bf217dc6828d01030e136467d4187839600a42fb85f9296223ec10f81f120b6322c6598d0503e6078c47487a3030e22fc18087f10476546c1158cfd142e41ea0c9c02911f6087c0f881e3039617e42fb94b12d0a07340c98d051966322c82d8cfd17261e8a0e6d6850249064e0e580290bee064c0e68a4d0052072ca5882bd1839073601488fb043e07c40e585f72962321464b8337066a2be20c9c8fb039600a43bf8791085a17e4b428913135e087c0f885f72962194c2778c85192e3244649876b0d4a0ddc36691d31fa6446c46381cd10d6212c305819289df072c0149685135e)))) (q (q (ReplayFast.packedGroup 6 0x161c6e28dd315464c7499884a5029a1bec6ec852908b61f721e3c4131a2e0f1cacb457785f6377a294c55d1a4513561cc8067007651547ad829d102a208426a83b71e29135617d8dcc89073a843098ee688ff3be422bc3a51b7910a6b18837c87bb0f9440b930b2bfd0f2e7668ef2872b265c5ac825d1789019e0338f7e87035c8406a960885f30f8c014406780ce39f214ec5b326b1019e6f180671e160be471083fd053a3c841cf838105f50a7617c8e2100ce3c2c6f185b5114e0e544e3884f041a3cf414e8e9c872b378c0338f0b07563dba17dc55d0ab601441cf837c85f3229c0338f0b05f61f3c96b836b1e7a378c2da821705f23c84209802926f60fe47bc84f71ede27147af436b87c60f0217dcde3006616d44ee4067914e019c4118e2080cf378c2ae855b00ce3c8402882fb0f9e20841be83a51edd0beea268de280cf378c453806712ca3cf217cc0410aba156c10b8051073e077cb16837c84832da48cf923c8463249491d416ba796233c0e4877b2da21e9ca4640e38e0612844d1406982d645e41cc80e3076a00a411880691fb23f541fb8f868463447481783f7224101a611891ed23a60144034915123ce1b3c8f94231806616d46db81df001201443eb91cf17da4142071c39920aa135407182310d9638ac8e54231a23a446489085b318962c820f3c051191905ae1cc83b9076e03960b590530b9a5244072904f205e3e1c4e189c5094a129c82b905f2b364082072cf4103ca031407285bb138e0cac8e941e5a2320ff4890416b849e135407180c502d6446488d91210303014476e416b8d9603968e591bf0b6a375a071cfd10d963ea205bc13f0382044434689d10836362a043c395083e1a32013c1c1016e060418b831101c6009c9b7854508ae04fc3a187410ef6116c677850f278e039404383d30b3605ac07f81010cf224647ae416b81ca06a448040e5804e04fc2a2936f0e82143c05b877b01c6060418b971f038228c43f682dd0e9e0392013c1810382009c088816b036205749e2416b83ca009c474859502d6168c66d416b8382068c01381110d6a131c0c0847f02d604040b9882f047907960138421004e06040e0817727d20f2c2bd416b8842009e0c0802702ee513c013818102ee049c013897d016e5c7c0c0817702d607940e0872d0816059451880e3062e0b741dc948c804f02dca11845b2da200a4071971f12fa079401382310a6e079a118cc7f041709ac52741e7949a25f434b92cd213a4a54267862518d5079605b80e303020c5cb8f835a81c70604188897d255e0794a1584210f82043435b8bd30a8a038c0f38c4081c707040f280b7278a50ac08686b708422f4c2a28a8d12fa5c7c0c0816b06224abca2780e30216082c082811700920dac4908b5f07725aaa105c0b72e3e25f40c081e508421f04a15810d0d6e2f4c10581c10a8a2a340b583170772102c5e8420b86220c5c08295831556195a0f2c0b7030205dca1183b903c9079e5268c43099e31120f2c181038205dc0b9810101fe0c440f28659111208f4ac18a5083cb06040bb81c10af64abc0ae81010cf21a744f341cb80ca09e41f583fd0922487a0c0c23b016e5c7c12180a706aa2d740ba81c1014a03fc474890d13062224a798153234a4004a97898101ba10a4ab3910082d70bec34b411791d22224116811682bf51cc4804105ab1608f205bc1c1020a02dc0af953708424f1466985911071057e0e081050af2508c05b841314a2054e0e088e90d6e0294053879702b6264a05bc105016e50ac5e9810d0d6d02de082952f038215e42bd87450e825b44a79897d11d203fc08095370d2e260421580b72cd2125ca9981530252260c32c824082a754dc08096d111d2043c08e890d1362384c2e68c40816f040447480ff130210ac0e095e1027202dc08bc90d036104162a28483020a06040e0810511d204040bb8117256224b411882f8822f05d40e085450396045ca2c811d02d627b4328837119ae00a2082c117039607042a28105066625f40a9817502ee54dc0af811d02d627b432883dd06e2335c8b2415f82be054ca9b817702ea040408b81cb020a0ccc2a2897d038223a46e48129256224b408691090ae6263467b81e71506079423341e79362136c52641e59c6e2a1a0afc1532a6e057c0bb81750202045c0e58105066625f40e088e91aca20e41ee916503ca24b47da8cd683cb25f40bb8175020203fc0e0811d13da22240f34153822e072c4be812728560434a2c910902a6119c0f281250db214a20f2d42b021a045c0e08545151a072c9e294592212054c233810f289e049c0828333081604944ec820b05b9054e0f289af022e07042a28a8d12fa054c34b840b232e3ff2130d42f285507964d7942b021a0414199854512fa1dec3e0898d21c6142a08bc261022e07040f28c330a8a2a3433541e592fa098409e81050666045c47f82db186a52342778c33039607042a28a8d01fe04040ba817702be54dc08e816b13da22241b88805229e07940f387e2822f30d4130897d027a1dec61981cb038215145468105066605344748127025204040ba81772a6e043447f890d131a01c408b848f0b3d045e90391f9022e418a130cc33039629342678c34839707042a28a8d039609840938577186619ae36c9459081515de13081cb03821514546897d0d2e) (q (ReplayFast.packedGroup 6 0x127c2ad855702c62824438881b1eee37b20b1c5911c1d03ee707859101f6380470780eb1bd2235c01e855b0aae16f41db85cf02c621d426f84e5091e1b0470583cf0bf9058e07d8e010b9e235c1db803d0b7a03ac6f481630c06180436c83cf0cba3f3c31e85da82c71f6410382971bd903ee6d18e0f073a00f42ad8557006a0bec41588270f4221c4ac884df091e382c6f6821912c237da06cc66901b20a52075c8d701d607a46fe40eb81d6129c70740eb9b4603ac6fe855b0aae383c1d584df10e2206c9e885b31c3503ae46b803d08a60ecc6d18e010aee383a01ec36903d200f2033c55d0ab65c5a01ec067007a03ac45080eb007a5c3c03340eb807a03ec0b1803501d6170c1d5806702de3d92075c0671ce603ac73c40fb807a0d5c03385590aae37f47828eff0e060be477380fb0f9e22042a0814d0f4a1aac71640fb86ae37f40338f05007a3bfc17c8ee70e0615642ab80fb0a8205343d28e2d079622ec4c38e5a81f7019c7828163110e1f6407d43cb80ce20841b48f05007a3bfc17c8ee70e06058c2ae85590aae38b41e58ee1082635646ab83391ab90f2e2ae855b00a20e0c2c4932882c7058c6de42f987ce207a0b1c03d00ce5c3c01e81631bb105be0758f6882c7377c03380eb008236b207dd3a11cb503ae2db83f9110614fa050cdd907f2377a01ec2f91cb600f41b483df267a019c17c8ef9014238b42548f050aba15642ad855711621f3c3eb92d7277621cc6de936709be00341d28ee109d63b9c30783c8814f020c0408482814302848c983de8143019c17c8f051de60f2c33296c510ae22d40508ed126a2396a050c3df05f20284716806707963bccb62885b106a08dc75086131d1e3b9a050c06705f20f2c77996c510c21eec77c80d526ce36f201ec2f91df2019c78285b107be15640ba81791c5a3b442548705007a3bcc0508478807b0be403383df02f23b440ba8e2d1e0a053477c84a9007a3a844018eb3014e02943ff816302de0da424480eb1dce00ac3098d4d0f2e20cc7448ee10f1619aa01ec7050aba156472d803d03c24c0c3e787d70faa3bcc96b93bb11522ef407d93511dce0034adf46ab9162396a1cbcda91c8a38d417d83e300050be61ef836900ce0be46e980350d7e38fc355839728aa27cc7aa881509ee20849bd82fb08263c5a1cbc399073e0e5c78b46bf9ba600d47b4806723263d5424c84a11d1e3caa214c035007e36a21e3c39907560e746e084130b9e0f442044397882613ac1e884650aea1e5a17cc067078e377c17c80670b6e129421483c71b820f7c1b4855d0aae3714747841316ae166c1cb89011ab10f1e25283c6885315742ad8557073a137c43688711042206c21446ab80ce3da471f8f2b007e12c425043df86ae0f7c6fe43c78ab6155c1e345918756368a250c36b26165b921efc3571c1e0d5c033855b0aae12946d183c7a76e0eacaf8436980ce0f1c1ef836911d90f7e254889286d30d5c46b83c706d2019c1ef919311590f7e2488892878f0f1c47583572a9e235a1eec55b0aae164429443c786d2019c465835711ae238c01483dd115a0f8c45784f72aba168c9f488ed28860f1c47343dd8ab25b14b03885f115e3a3c47643c78756224a1b4c067119623941b483c711d60fe429f8885103627e447143c791ca0da41ab88d70b7e4bc41cc855d0ab6155c1da889311ce392444c436980ce1284449435786ae019c465836911ca238c44984a107b90da61ab80671196224c2d883c711d600ec1fe84a506d2206c43884a50ab6155c26f83ab11cd0f1e1e388ad051622bc471855d078a20ec3ec87ad07d60f1c4568039116255641ef88ec878f0f1c475889309225b1442c886f0ab6155ca2c839909bd164669a884d1a610f1e01d86aa86af0d5c50e83c687bb164444387d911290f1e1ee83c68b3f34f458d809b155113562ae85571ab10f1e0338e5b06ae0f1c26a8ee70052167c77983ff1dfe02445de823c8b3f00e459296c489ab0d5c1f5802887bf053404443c789aa019c2cf83c72e1e347ca9b8efe878f0d5c26a80670d7e1d441ef953701c21f747739597078e3f8433988ce8fbb157472d83c52b8620ea1efc75107be12a40f48e2c87bf157477c9537051639b471f8f2b07be22c23a8c4a5096238fc07083fd00760d742d8855d0ea215cc3ee8df91e5613dca2b875a8fbb157437d87051daa05dc2a88e6d1a2e4c9c1ef8f2a8ea316c42ae85590aae351468b8f2b078a20ec3d68df92ab21becacc46bfa8b20f2c01d84a51eaa1aae1fe88128d3b156c2ab8d3c8cd715742ad8bb48b9b0fac1fe8ee68b3f019c26a84a10956214ca9b8ef88aef15742ad8557074a39221abc3571e0a0f7626a945886af135403385b700763da425283dd1e6e0d5c2bb8f1e86af019c252855b0aae0e74af883568aef15742098ddf0756341a26ac4d507723c1401d83b71e3e3da41cc8067094a0d5c40a88210aed13561dc84d48b230ffc29f44d580ce0e642ae855b076e135477c8dbd1dc201441be8827104a21c441a83c51dce161c25484911a2e38b477995e12db24fa22c3c55b0aae137a26ac3b700ce16c41cc85590aae00ec26a83fd053a213c40d88850b0e3c5c78784a50a5214fc22d8f1b09ee35122c3c39900760a7440c9319102a208403385b1109e0ff426a855d0ab60df41bd82fb0012) (ReplayFast.packedGroup 6 0x2a8c004837d1c620d8c78a406d816e00dc1ae803d0cfe01b439e87390e66155c722844f1afe360432d93ab0e15058605b803706ba03ac2ae85590aae359c0b08d2907fa071427b8d59089e39120b0c5570aba02dc01b80eb1a520f9471a8d59094e3caa05bc03701d605bc1e0803d016e19bc9f083cf02c205bc0b1855d0aae34a469a83df2906062ca338a290342068c1ab842b032212f45ad43578cde4f843a997328323068c2ae85571a5200f421584bd070a141c68087710e36353c26d8ed4831705842ab83cf02de0f7ca418ca91a6a03bc01e867f0e7206440c587331aa20d5c01e80b70cde4f8407081610aba155c69489bf079e04fc1f543df807a02dc33793e101c205842ae85571a5226fc1e784fb07be154c1f5c7ed020226021efc03d029f1c7c12140b7879e05840b780ef01d600f42ab869d1a6a0f7c05b87130a2606842ab855d1a52118c2618d4f070a053c68040b781de05bc0b083cf0aae34d41ef855d1a521a740b195b70aa61bcc05b43dfa94a155c654803d0cfe1ce40c8818b0e66571c2868d5106af0d5c58440d990ba03621e7c5590aae05840b783c51a8905ae96980d882c305840b7855d078a30fa0b0c16102c6116c0b783cf004e072401e89fd07be1a5c358816a87bf03bc01e867f0e7206440c587330ab656546988b071a8652946538154879f05bc1e2416182c6116c013816f006e03ac01e954302c25c6c1e085591a6633fc6a4814f89b6053c73643c5806e03ac1e0c3e507fa3cda1b4c02727810a1e764849f1d9505be0b7817d835e00a20b7c03d02c605f420a82870ae61b3422d816e850f00f4acd803701d6156c2ab828702c605f4209803d2b36543a0bec03d2b360da4a87817c86d30da40b183b708c90da60b183d10aea1e5c2754357860e05520bec163006e03ac2ae85590ab6357c6b08d551a4a15141af817d1a110a1e69e8d7507fa3d6c2478f68838b06bc2ae85571a5106be01b80eb07fa0fec7ba416f9322389c14389e882c703ac01b8a1d1195053e795816f1ed102ce2ac85571a8a2c7404d8ab0806f02cc01b8ebf007902ce1b48f0501d602cc72d814f02c636f20c1c5bd0cbe182c344860282c723ac2ae8557042e0314509845f1431053e07580b3030623ac01e85bd0bc2197432f86cd27ea08f2059c037016623ac1cc8466816723ac01b839908da053c07580b302c6060e77385cd1cb605be2ae83c525ae227c41d87d90f5a16d49d887cb04d64c920b1c54311d615cc01e841509fa2832059c8eb1df215cc01b80eb007a15642a8871302c2298405985cd086a34cc35884db1a9105862ac855b163234ec04d8aa6829f23ac1cc8139804e11b201bc1af1e0a06bc77c80eb035e058c71683df02de05840a78183038a11741ab80370b9a15642ab81391af635fc2a38ece827303ac0d781631c5a0f7c0b78161029e060c1ab8037007a114c249854b1de61c7c09c8ed6806f053401b85590aae351469a84931de60f0427b8ee686af06bc0c180eb02c638b42ab8eff1df2128c78283ff1a6907160c180eb02c606bc716855d0aae34a42ab855d0ab2359c78283ff0b9a3bfc27b8ef31ab2124c77c418381d6058c0b781af07be05840a7855d0ab22134230897d1e0a0fac6b48d270c4a35b20a7ce2d029e21341ab414f807a15742ab8183161e05440a78eff1da21c7c2a941838052155c571845d007a155c0a8814f01363bfc7688ab70e3e4e8c55d416187be05bc075855b0aae05842cf817d8aba156c22d8b0b1a4a026c548416187be06bc0b7855d0ab2156c0b0817d08b615146af417d8ab2156c2ab8d851ac2151c22e8d3d1b1e4e8c6c6416187be06bc0b781631dfe0f3c0c1855d0ab6116c0e28d2502c205f21f5c545027e07140be43df82c606bc71680eb07be11e477f815107d62bea23cc3df02c606bc71680eb1df230bc2ac847901362c0c2298afe88f3156453b845314e90f7e0b181af1c5a03ac2ac855707be009c68c8d011a263be4229c4931de613dc2e68f0487bf06bc77f816301d615641ef81c502fa04fc67f83eb87fe3c121efc1630ab2155c20e8d18879f14542ac855b0aae36146b0813f08ba05f46c68aa9038609b467241af835e05ba1e5c4c10c9a38e21e0c81725ea556217cc4a30aed06be1dc8453007905be0b180eb007a15642ab88eb11da05bc17c88e502a20f0458281af16050f0607588e502a200f42ae855907820f2c0d78b0c879703ac4728151007a15642ad884d035e2c621e0c1510aae2c241ff88ca85f300f42e088ed2596114c00a801711262144456866f051629acaba88af0a460be44e08bc085f315742ab8d2907d6232a0b7c89311da03ac01e85590aae05bc4728851115a0a2c5e088af119628a44be83eb1a8905be28a8bd282c700f40b780eb02c600f417c83cf07960f7c1e08e5a87bf15742ac85571a1634342a28cf915fa026c53943c1807a058c17c84131dce3c1401c85b50b9a0f0458f883a879703ac01e83cb02c50f3e07583b702c50f2e17c83699dfe03ac78283ff00510d5e2ae85590aae31546298a41187e026c56e85451e0a0ffc77f42f98766456a0b1c03d02c60a56a228ee082df5114475416381f605bc41587d902c63c120b7c0671b79058e07d8dbd01f6513472d40fba88a00f2075c03d01d637a407d94451bf903ee70780fb1c2a))) (q (ReplayFast.packedGroup 6 0x36f4761883b006608643ec81da812b00dc0b3878c80ff001404a803711d201fc059815b0f2e2472059c005006e1e3403fc037007a01f403f8a310d1a4accaca9557014e3bcc0b58eb2812b000c14a803c800b00dc01e80b30cde00149f08095039202dc01b804311d203841b4802a816f01f403f868c812b00dc07080b7012a059c87a40b7806e23a40708043000601f44c0802b09aa015c24f93351e35025601b8043012a01fc0ad80a8812b00f4337868d27c1001647680b31b520eac72280950a2a0584002409591da02dc0b18e4508b6025472083f90a51058e05b8e4511da02cc2ae855702c6135424f800507c634a20b1c0031c6223b42ad855708260e1471a83e31a7902de6d483ab000638c447680b3006e00f42ae8557016e058c68684131a26025421084f882c736a41d580b7000638c447680b30aba15640b18d0b1a0e02542ba85730f4d058e0018e3111da104c71a8e4502c30b9c985836a816f000c71888ed0aba156c68484131c6a33f41f18e44816702cc71d84291b520eac05b40d98b7a173c71440b381660e641d58dcd000600dc01e8dc102c2006c04180812a9237146d992ff0c264acc41b80d91b6905860018dc10b9e23a401b8043007a05842de81852a9105863c6805b003a010c0ad8167131d02ce0b08041006e02dc033849f1eae3a3c79380b31eb5019e2ad855700cd02de2ad8557091e02da0b0c55b0aae399c2478dad006a0eac05bc4df0ab2156c436887110ae206c239858506cd019eaf88f768007000c0368ddf1e0a0bec41587d92c1e39e2002c0371c6a1224720400380ce02dc0368005007a23ac44988ad11ce16cc001866f05f622bc410881511b24f441fc88ed2b2e2392033c0b7007a16f40368005006e05840b18ef31b7a19bc0338825106a05bc77f84891dce184c75081d70d3105be03680371df20014779802905f20f9c7168ee726b600f433785bd2a86140c305869882c7058405b80050006058c6e981ab093e0fe41ee4163816e000c2d98005006e0bec410881511b20fe40c8817d05f6208440a80b7006e05bc9e881630912464c1cb416382c600da0bec035016e0bec410881506ce20ac3d08037007a05f40b7818b091206ba0c5c2fb10561e8401e8e8d12c218c4763417d85f6208440a8005031600da0b0c005006e00a40b083e307f216cc0d582fb104220540be818b9eaa3d5c9e88f011c7505f600281ab006a02dc17d8821102a0d9c41587a1031600f40b793d102fa06be74b89610c620a1a0d5c0371b9a37642448dc483170bec4108815000a00dc0c581919eaa3c9c7ab93d11d1e38ea0c5c2fb1042205401b816f27a205f40b1cf311c82020c0b1417d816e00dc01e8489072e05d427c416f806e3d942448f2a82c302dc01e85bd00da001401b855b0aae3bcc77c8dbd00a2019c4158827104a1e844388835014e05840b18e2d1296081c27286c12815058e070890f0f19058603680b71b7a01b4744806710561f6472d80eb8b6a00cc10681de816f01b423f839f073a374a001c55d0ab616cc1f1836b00064b5c1be88152d8502ce1f1836b26165a0a036c03d0b824a6c01b4005806e00f4aab806d000a3be2036c005006e00f4059848d092601b4a228f011dfd02ce002855b0aae02cc42c886f016e115c26f40b7806e208c2bb88e68167001401e855d0ab2156cb90847508e6002c2c48383104e21c42c38399074a01b48ad8dbc80db00dc559803c800b15742ac855b00da123c1ce80b308ea11cc0028162816715742ad885910ba1e2c40d837b06fa1604b18406d806e01b424d84951c7e3c047b2406d80da2054410816080db15642ad816f08ea11cc002858506ce0e7c6e94037806e02dc0c580b300da03ac71f849b2e4205be42c878b02c30bec6e940eb80da062c05980eb006e00ec2ae85590ab6123c1ce816108ea11cc0b1c00b0b0a1cfc1be4161806e062c059839d00da123c075803b0aba156c42c885d0f16206caee837a80db062c059803d02c605bc0be806d0aea058405b80371c763d5425385771b99062e0b1816f02fa01b42ba857308260f442c68797076e20a2059c0b31e2d058627b8371035502ce01b80b71c62129c059816300da03ac01e85bd02c2116c78f83fd0a5105862ac8d1100da05f40b7803d0ab6150c27b89a70796343a059c16f02c605f40368575078e00da04ac4a7093e3902036c09500da02cc0754095805203ac04a809b006e0ff40b080b706ba155c1e28e4509ee113c54f409580da155c50380eb006e155c0368b0907fa1574587891f0ab62c6c0b080b702c600ec1ae834d012a062c23683c5070a13dc7228f5b1e3e113c1c080511bbd062e075803707fa0f9403685570aba2c3c0b1845d03222c120b0c18b00da155c0d781611611062e0758a1d006d058605b80eb1c8a05447ba406d816e15642ab806d035e10746a2406d82c201b40e28029016e058c01b835d01d6155c1f283fd1e6e391420984f71e3e113c0c58d12838b058c01b80eb0ab2155c6a28d1907ca0ff40c8cf3708263c7c0c5c39d1ed101b605b803706ba03ac01e85590aae01b46a283fd078a3914a998ead0a961cac38f8d7b195e3b6c22784a705c21162036c06d02df0f14014406d8a8e05840b1845d073214540a680b701d600dc01d855d0ab6104c27b806d0b660ff414e88151042) (q (ReplayFast.packedGroup 6 0x50aa050c1d9050603ec0bc80a081f7046c6d3933d0bf217b4978808503b201f410e82830bf203ec09281a59cea02c2092c5f70dde17b42fc85e111d215442a9893f0efe26bc21a839312ce26a41f440fb8bee1bbc11880fa82374cf42fc85ed25e2076403e821d050617dc37785e1040e23a43298301046e4f5417c808501621c247d78ffd039a197c2da96890f9e1f4c3f7931904c61bec49b811b0e3e189c0d2858b0c120bcc2d68fbd149a034c378812504fa102c6108eef1485098e2fc85ed25e201f410e93d501621c2432f8da70bee1bbc2f088e9063e1a5435c896704c50be62fc95cd135e154c2fc95490bee1bbc2f688e90eb23ae42758dda85ef26bc2a942638bf217b497881d9050617dc37785e1040e1c247d7865f039a098c69782f39f920bdc894426391d2102c50785510de224fc30f41cda1ba07341d583a52199076603e828303b205d419741d98bf217b4995807d043a0a0c2fb86ef0bc208f4121972302ee098c0ec84710c3a037408f811d13a107662f085ed00fa090c2fb86ef050608742fc932b2e4605dc131865f047a23a40ec80dd05e6335c17c8e9101ea16ac09242f9810a02c2179c24302ee4f04ae641d98bc217b403e82430bee1bbc141821d0bf24cacb91817704c6197c49e823d040e26bca4a82f30e960be46f38f2904f212fc6fa81df0fae20749db8085016207644ef8cd683b3081c2fc85ed265617dcb91893d03be1f5445485e103b205dc47486530e76047c37d811b129a08d43048b6b14ae268c8cc42f98dfa067a179c8e90eb210d449f854e84c708f45ca95051d7223449258ce913e22ef4a4a826285cf3a3c09342e1848608f45ca88d1175e0a72141c077050617dc3778230850701f410e85f70dde17b42fc85e105060fd491185490cbe0b84092944f25d22bc411e42e1823a047c9f68465082e06c411e824305e622ca141c07d043a17b42f082e7007a020c56782e1065e05cc11d953311663a6c9fa82831d750b86850809500fa0b9c01e88e91da617e403f869f08ca104c63082e124750b9e2fb86ef0bf20b9c1978d91065e056c0b988e9033e047407f815307d608ec06e851085cf02548508d9480fb049c03e8fce85c340548a9925714bd0a8e01483f907de45220ecc8e912f607644f2429d84c608f2066c0cd21c90a5633a8fc284c74fd430e8f530cf909061f08904839b3e6c1ce8f9c80fb17e412085f70bda5adc6e48085052a02142fc9537048201f42fb85ed2d6e073478885f90482098a0e6c243010a081c47480e50dde02c4a44805d045e08ac50b81cc852b517c05842879e22098e0f880b0848301f42fc82072a6e090412c847104aa08a47fe8faf1c9a00a46fa93b107fa1f5c7f892150f3e5baa120c5f70bda17e4b5b8dc9277e01f42f081250fda090c11e833704824f04102425995d600a212ad6511a9608a47fe8a1d1c99073649d81cc84834bfc177931280fb090499e82410f1a01f4040825504b20204041807d0bda23a45bf945f0bf209042fb96b70bc2394c38389e50e821dcc30f8283129109662fb86ee8483010c2fb85ed0bf25adc474817302ce056c3cc8241121e02944ba823b01c22c0446a822f194109060b381751b22010c2fb85ed0bf25adc474819f125a05d4041932b007a00a20c0c241206e3ecc8999155227603140c042418d963fc491e8d4b242a16d40288db684630fc434b420d8b6e33520edc22b17c9076615184f482870c4c10681db03b219c477286910e361c5411889d512561c7c0a18a5084630c4c74a42198a9200a20a1c71f0e3619c41478e23028508363388313051e005496541db862619c407697b083af2444100414380460f5c54e8593028507161ea8064835f10641c741ab91d224520c9c011003619e20c8c24504b2246a0c5c9311e31061608e813a8007000ca18417d800654fa0b7c0030f9105ae38d87150869058e32e846882c3340c2a440fb8e9a0d1c39740d9a49600a202fc05f091502de0b48658816724cc4ea40a79266231a050c1c111ed025657687e90d160cc487d407f9e72254c2218447153d01b6298802880cf175c1c8403f823a047c4c1403d848208c201bc78d289d00364d9933c800b16f436685ac800700340018005006e224c01e8f651ed200a41f18f2b09d6557c082933c807b00a400283f91ed1000e00280031e2d0036002803d1df217040028003006e3c5c44980951df1001601e80670db201fc2e785bd001a001403684a7007e156c2ab88e31b5a0edc1d58603014e137c103804b2afe21d2033d3af000900360028067014236e403f85cf007a16f447383b700da129c2ae85590ab6155c10a8d2f2a6a1e745cc8db50f9e1f5c6e6800d118a4b5c439860909c20f243608dc501b208a47e740a180fe019c2e7803d0b7a239c1db800500da129c01f80370db2180c1038ddf04c611dc25080a11b8a13ac70e83c680cf001403684a70756019a053c07f000a01b4253803f11c639e427584a11cc101fe0018dc10006001403684a7007e156c2ab83ab09be21c440d83670b663c7a036c003006e00f403695571dc101b6036803d0b7a01fc475800501de155ca2781270db20364b5b8a05010a4ba40c9407f80da0edc4754005800600dc01e800500fe23b47168e310b8202561d992f080ff001401b807f012a047c07d80a71cb6) (ReplayFast.packedGroup 6 0x15bc44693bf0f7e4f64a698c1485d334e463b813d149a1bec5258dc906ae30a41b48c4915ca14c417494c11b390d5e5258a2b18fa4dcc57290fd06ad0da64b9896f29aa0b7c60a82bd0456449c601413d827a31dc01381d915ca292c62480bd0c9e528c62c8c150442332a09ec13d06d22b9209ec2db02790da61b3965b05b6292c4b9896f06d60da4a6a8c1486d7159c50f436998520c2429a876514965344445888d03b6210c45b8c5918ae02b41b4870d0cfe38dc6e494a286d31cdc370840f18e20ef46c34367838e5452174c2b9145630a4525802718ee06f40768c7f06d204f452682bd180607c48b59127055e43f4110822b04ea3ee41748c14827b07044749039145630a40768c7f027a3054182802718ee292c1b38c630bf630e426b81272f7205dc84d4367804e0d9c63b4369857228ac5f243678a5a318a1b1c319061a0d5e63f896f182a25cc31d434d8d1207e2029c053074a26b44a540678836019a198c701144d0bc621a82f10df10c9e5f48b970a6e2e1a139c3f320fd07e630180770bf906160228aac8277522410f40558276006403b80fb0c8a23a411e8243045608b416e81f9030a0c7c104884b1bba2b3c02a847084134ce452886eb2a6504ee322801900ee03ec042823d048608bc115822d04c20b74a27831f03f24ba43b98327086a212c37583d514a1015632282570336006474881230412191412b80b927aa525400c8e9100ee03ec4748085030a0b7402a856309ba38bca658e57039e17ac61d84b70cf64f1c9fa8eb90aa6520a02ac07701f60064322808505ba095c0cd93d5292a15fc3bf857b0646037473d8331005207345b38a5a8033006403b80550f0204ec07d8320827704ec02a87730f021dfc32f874300ee03ec32280191b924efc97494a313b24af40e088cf063e298a00cc64503f223a400c80550e8652ac3b987811b92049ca5180df04e63e520d3cdc904ad04ee02a87730f02197c03b80fb0c8a3724974945f294617440f68129038204ec6e48ab8827708dc6558ac31fc6449490592050b6a25ac0f391fb00f2480202ac12702761e4403b80fb0c8a23a402a85eb0bbe0ee422e8fcf034e0374116822f000a4efc74c939513b200440e080a904ab13fc014405580ee049c3c880fb0c8a02146e492e928be528c2e8805503da502c116812903821e341a68cab0f1211c4160825514150d362e881ed025207040e493c1033e53f49ca41a7a8be08f411d819b0352069a09dc0770c8a04ec55a801d066f4e547e7413b9f9e191415482ab086a04ec1158df3047504ee4e7812681f75a8c01e864511d20cdc74888b90daa29fc0428a6f038203ec09d80b90cb2090a19bc5e90ef2191447483370d6602cc4ea8f430cda1a6a19bc5e90bba01dc3228de10c7a15f41178dd08663532c97f87a7096e25c44cf897885f7551c3eb800b13490be61fb802885e70e1c567418380ee060a177c1331ae600a20a0c625005102760a0809c85c33d9c8a342ad9d6e00a2141c6d302d61a3c348891a807700ec01a80411f0509f6674802884c7010c06d917684bb117432188d083b352342fd8466834b134c50d4171872a28bc50c416782ce4f8c7f784a72021059e7cd8fa3091e3e82098c3b70c0904160628ad0814f143c9728d65127d028606292ee810351042de8773133901be48480a280b70734014403d80ee19742f485dd0ef223a401e806f1f9e19dc45c8731127e029c02d8081234a0282053c8bd0aa253ca050ce7525a9016e02d823a80df00f432e88e90ef201bc9ca80a709dd01be6a681312679016e18f810528c100f62fa865d0bd2177402d877911d21194709803d02e2028435681a5055900f602d865d0bea11942ee88e910aa208ca4a8e130bea17a42ee877911d23f3c33b86d511721cc449f92d50142152c11d842b033606a40d3806f012a2ea40b384d1007a2dc20d2c1710c2a186420b93f50d664b6c7744171885638f478e41679b32097428d405b876e016c03b865d02360cbc02d85dd02ce056c4a8840908361a3208dc7791f9e046c02e874b118d016e02d8da7003a1ada02dc77911d2016c2ee85e9076e1974aa48171086a24fc3ad93ca80b7016ca15933c82e31d2c358894682cb05947c783a11f1505961d683a520f1049632185ca823717a403b87791f9e1b743b590f6823342bc2589156801b0e4c25d8119001901de03b8028814310d449f88fa80fb42dc8f18a5923b901de03e821d0bf2059473d80a1048608f408d82830bee1bbc2f685e111d201dc30e9533177a0234aaf8ea3127e5c8c170407780ee05c40b280a1047a076403e85f70dde17b42f088e908e2492c6d78de71e52197c09286f10b5a186c21a82d12339049609283ab03b217dc3778207169e2e6411890f882e301f40508243047a04940ec8283040e2e14177807708e236bc6f38f2904f2102c49e88dd13c20eac7f54165814208f408d807d03b20874141944f25d2059430e953301ba2ef404688b31d4626bc55741658142049403b81cc824b076403e821d0bf252c40d2411b83b201f42fb86ef0bf222f408d80a1047a01f410e8243062222cc141816502e217e42f08125135e1024a2c81cd99ae11c2092c0a1047a01f410e8243062222cc0ec82830bee1bbc2fc85e102ca05c4210944f107210ac232819f0cad046e05880fb9d22))))) (q (q (q (ReplayFast.packedGroup 6 0x3940218011020252fc03782db0bee0e8c2fd81e680df01a407294bf0202011c0218011034e087c2e88077040a01bc0f3c3a11ff501be10f81c9297e17cc11e806f1ff63724490877513fa1b34014953309fd069e0218283047a090c1cc8069020203941038047002208740f3831327e61dd45499723190e00a44598c3b127a069a0f3c5f9297e079a141c06901ca52fc0808043002601dc10e82bd0262079e7fd8be482633a8ca7b8a9280d3010c023806901ca01dc11e821d026252541b4413180d2039403b8c9a80d304c400880e5043e17441028043050601a411e822b05122fcc0e381011ae24dc44eb8a4303ce2922144c0e5050617cc008821f0ba20814021823d049224844848069048604c40238289032e30044d882ad09b22932156c399040e0b64528837709d60ab216cc399040e1c7c4258673177e295c1bf89c71a950a2607282830be6004410f85d1040a010c11e824912422424121813100ee0a243788785068228ac2a9801101ca010c14183990262081c0238a5106ee13ac9b889b9055b15240c0428981ca04c414180430486004410f85d1040a08f411582490be6248400a8289045e0e641038047002e0ab4528837709d6130434b89b9092e352c1748180855b05dcb91831f16be526a141c0e500ee11b402180e50262087c2e8804706ee0b640088205047a092412182bd05060ab489542d981ca01dc021819707410ab608889da8507004c156413181ca004410f85d1040a010c098822b047904c607285fb00ee1124021945302610936469921c826303942fd80770022087c2e88205040e011c021813118b21e6c235910f22fa411c7e0917f0b760314195413181ca004410f85d1040a010c12185f1002e08bc357821f03ea390c08085d1063e1df41b540e5849a004402180e502620cdc121830d047a08846b88f7b069228ac342949516de405a126c011272904c6072804304860c3411e801302621ef417a97890b36164c33b85a70bfd069e79481a71bcd04c60089395292a010c11e822f008e004c156804701ca010c0cb87c7127a0214964839905b200449ca823d026200a406e8f291bce462c0d3d57d2bd62892072c0470086005c00a8011048608f41d480e505ba040408e811f0a1608ac144831f05061b549ca823d292a09f461d81a70bde119a0d3c23d292a09f411784670bc6262c49a89ef0f4619f41268d93036103961d4850b00223dec021823d0486011c115822f076603941d69395034d0ece021823d045e08ac1218047257a069c0cc83ad802e0c84080831f0ee21c543488554834f0eb41908e37034d0eb60238043033208f21d4c011066e010c11e8243008e004c00882dd01f60bd41d486770bea190cb2e43a9853219dc2fa865d221202c2072c0e5023506660cc811a8747142c10f85d104090e86008821f0ba2081402183a10be208f40fac22f03e90e8600885d1040a011c021823d07420af47c483a3008e010c009802908da492c1fa90552cee26c45f98f1118020dfc06284d70f8a3fc21d1c3392d0a44b21d0c46704f90e7635985f10c710e5e11580b0872b4f0406f88e1228204a205fd765017d0e462ef8f06870743ec94891532d9648ea1c0cd5b0fce43642549244807700ec020803920d500ee7df912e805f00ec6fa8fad005e40c2045c9810056022c96c437d8bca21521bdc3ed0d3d022e04581b086ef0fd4014436b8c7a1b721b4c46904f90d8e3af88c10e190d662c7944085fb16f40fc42f98ce2050c34d41ff83fe23c416e42ed8b721b0c7418cde85cf050c4ab424f8b9e07e20f3c9ff149e28e496688f4824b226c2d28af482373f5c01481e7238e47b408d83e307f2475c17391ea823741648f6812523da52448e3911f0b6a416410b80c512ca093c4b5832b23ae046c8ef91d122de13aa15dc8fd27e9079e15d905905da0ed48e8882323be47b47eb911f0b6a32ac0f342ed85760bb482c42bba3da04960f482f923bd046e7eb811b0576477c1d191d105fa01e40928cea857707a408dc3991fae1e248e383a9073e0aec8ef91d10cba046c6cb42ed8f124bc215dc789073e32948e841e5803250ca0d0c4691e7d0666014905320aa557c07291171e82085c0f240598c5e17440f681a10332043c4f381a9021601640ea82bb04960d8c09342bb857618bc2e881ed0342066408789e7035216f4490866d00ee07540c3860b0bfa398c03442bb8c5e17440f681a10332043c4f381d505da17c43e081a91242168caec810b1c6e0d64a5187a305750bb631781270ba207b4103811100b218bc17680692a9207e42df80e50f110bb60cc810b00b206a40ea82ec86c708f4176cb1313ed039667b80e480d3081c2f985fb00d10ba62e18b2b206d0af62cd859303f104f6474813d18fe1dc42fd82bd18d60a644ca85cf0f3624e44a242bd827a31fc0768ae50bf6292c0dd83571806087c0f182bd2a360da43f987f10c9e31643fe88091206088460a973702660bb419d42bd86c630a41ab8c0305d2316411782bd149a04f463f85f103e90d8e52595d9145652fc1a18a4d15ca31dc269836285d30d5c60182e9069230a415e81d914990da65258c57096630e4489843b06ee119c8e7435783e25a7c8b09127055e1d4c1158257139e52ba174ca4b18ee06f469c82e918fe35c40768c4918522b94299876f0136) (ReplayFast.packedGroup 6 0x1a178c44d00510a361468e1682d3026c0b44089807e0222174c6c919e9093e2df83b5049d001600286d705f9021e3cb808685b334e412a42bb8b9e0aea162c5b505f6288a15ac2ad00510ac62378aae855f18d43b694e2855b33a411e42638dce1ddc9a54255848200a20f7c07703a74d7c12a418982a601dc2d3810f0392009c32587870485054e00b812d80ee1a12074c0951675005e04286451d2208e40408189002e090c41180e9085a0ae42a98095081903a6121864b017700fc3c640178c8a3a4411c8243030a23a400b823b045e0e4432582430f2253142ef88f10312191404083bb01d2074c47780ba81d300541189383203e047c13140bb80ee2eea00bc2ad292a03ec121807704aa01e41ba8791298a44ac6fd80bb18b22e5415e88f1031219147488081098a55740a980e9025a005c08f80951b2904b61bd82af03de04b450042af839e2b12156cb9501f601dc0c486451d220914b6f84c7055a067c18d8a6724fa451c8049171249a49ec2d8803327360b12156d6df01f65adc2df870900ee23c44f54189810203ec34b408191d21dcc04085df19c608ec0c48645045e00120c4c18901da090c155c07712ed06260408ce30bbe1dcc0c488e901ea19140024189848603b46d3823b0c9623a4040818b19c617ac796807705563ae45ca9789125206247ae42ab91d2020449881fb19c5020679680770dca02041558464810323a404088c8855703b4121823b1e5a1dcc15585bd12b90aae15e834d2d6e1bb4a4a958c854b23a436a8a7e8543070c0144295a86655e481d428985264af20d3c1b50136069a0e1c27d01da09f4013832682ff00fc130413f838604fc01f817e84fb09f429d8ac70a7a2e3213ec27d17960a2429c8b8685132f2c564827d8a2a4fca139c2b9007e210211cc03f2855064e0138c2682f700fc5e94177807e049a0b9c03f02f505a629e96d706122b9a0aec32f07e9040685c810082b700fc19741398f8a05a2080cf931cb2406a079c8e901e503fe18b80b786aa00fe01f823b02e608f201fc0ff0202070401f815b022d00fe01f868480bf30a41828c14807f1f7c09c80ff02020704474803f1302017c33c806f18b2193c046831480bf04e408e821d00bd00fe03b802708d204e42f981c100de00fc0c9937128923cfa01fc0ff0202222405b803f0485017e07f810111d2260402f413991d203fc0bb80a502b60704080815d13022994444813906de19e438482d5016105de0bb824282bb05dc09c815b01fe04042b281c10cf202941a1836f02ba02c408b823882ef05cc0bb813902020dbc1bb415d8d1a2544384413980ee04e20adc15d02b6090a015c02b03e6250a12ac077065908d62da932084631ad41c441af8ba606ba0a1c1432c6508a62e086ce803f007400f42018b7a0de20fdc65f0b8d079e1cc910883cb2ad415582f0839f2d8413990b2838b127459e414b8efe052a0dbc5b90b6a4a0a0d3c6251421068e8ba91872c4249920c1c65d030505a67f891891fed04c65db8c2881cb06dc0dd89fe80d307947e740558c2e186c33b4017854a09240d8401581ca01a416980e500d20b4400a805500d2010c00b823d045e069c0808ffb140619143b989310bd637fa00ac0e500d20b44072801500d20b34285401580aa03940348047008600540098011048608f40e782f5026205a45ca86bd0bf2118422e802901ba339c8c5856282d308f421a86170c821bbc3de82011eb904c60098015008603940e7806902d201dc550405581ca01a402a813102d30b44008943282630394098805500d20a9c021823d0486069c023864502023fec0b5884b041101560808055026201dc02181a71ff62e2a02ac043047a090c0988069002e004c3b9831300aa1d540594055808604c403b81a701ca01a40238015002601542808ea280ab01dc1218313047a08bc32292e91cf61b9411881a315de3e149ee80550e962b3c289802904f207148c581cd094a2d92098c1a702d2010c11e810103ce08bc7fd81fb292a010c009813108d507ee0218101034e011c07281e71ff608f4121816900d2005c00a82a703e224240b5884b14a208a40fd8595299608ce150835a83f707ec124829f04562f1c2d48b5f023e03a451841e781ca01a40d382d10a15073e7e185a31ea5069e07282cd00d105a602180e500d2011c009801104860ddc0bb82cd047a090c0b493cf0456069c0589109043a073a0d3c39712e244220b4c1e706ee0c7c11a827d0e2e1c744fd40e581ca010c03480150b3a1aec7e185d10561039602180e500d200540098011034e08cc00c825502d206540088013008601a40728015034e08cc00c8a0285071d5c1ad416980220394021823d173608ac1218069002a584415482950e9e1dc43be8ffb02ba05a41a942558032010c11e822b01ca01a400b8015055e57dcb088595056a3fa4392423384021ef484c41a7847a168c1178fc304023f3c1a285a081cb01a40238043002e004c10f81f100ee03942fd85f30146069c121823d04661874528972304a908ce121823d05ea1ef46ff8ea30f09079e30e80d8834f4abc03440e580ee0404034821f03e2010c00980e5057a1ef45f240e5808608f4121821f0ba201a400b85f101ca185c1198693073a0c7a072c5f100d2010c10f81f10026005c7a98e9880df01dc5f2406980d2)) (q (ReplayFast.packedGroup 6 0x9348be406ba25e484c91785b51fda00cc10b8051273e1f5c3cf806a84470a4c14f968d232101ae384806a841316d49174203842e0e64af44201802a049a0d0c4b10801065e7b894df274d061636490a9095244da0c0c65d082a119a0b3c22b1c2d058667a82e9246212a4868415d830a090a053c02d024d028e2e7838503f1014e03b802d1f9e00645d1402d80a6060438f8569030203b4029871f005a0cbc121402d8db207ec2de815d2c8e028c36c81fb0b7a0574b23944f278a0b5410380a7073231bca4a8ec504a219bc0b083b702c61ec448081c90216045c016802928b6059c48b8cad0b6a080c778957d07c601448b6416183021b640fd85bd02ba014c38f944f18de3b1433788e90c92336ca4a8745014e5aac0b041818db21a5a0b0c1a10022006c05b8a6c82bb1b6434b80530db21c644e640a780a607ec47486d90b7a0af41ac92730401014e36c81fb1f1216f436c81fb18de23a40298961007e32c45d88697040e0b5466d93f3014e05741db84690732525419781611fea06020aec03f02ba00a2053d44500a716f436c81fb18de23a40cb83b507724f14a118209040e1a5c11480ed014e088ca4a84251a72493c93b90ed22e6402c02992788447082416a81fb17c9082636c81fb1961065e36c85bd03f6065c3a78698832f07eca2786d90b7a31bc16a869727e62f94a4a819704a107ee36c81fb05ce06220fdc6d90d2e16f404280770db20b740878e6511d224c43b989cd176207ec3228295056d08162da8eec8407288c3eb879f1de256448b141f59a724db412041c5a56a4032054cd71015217ec2fa850a815335c405480b0830f17440fc802b81da164c015821d030e50cc00d933d1d45061e0fa802b043a0c640c3805a83330054354419781ba04a623482d880b7065c02d802b043a07d40948c59054e1dcc322879110964fcc23241978056016c15381f50b7e08dc125884b041200ac10e812985a6181202dc1f50056087418c85bf0b2a0b749ca92bd053217a436a801d00b6092c425823280b700ac10e939501da2ca2015c1f50b7e164c02d802b00ee17cc09481f1032e08dc0148c5926da2bcc10183d8832f08f42df805b033104a6094802b83ea049c01585eb00b60c642df80ed05060054a1c40fd8632280a015c02b016607d418c80190161016699e8068805701640fa831908da00ac134405980b60164a0d405b83ea0c6402d802b01fa065c2f485ef04d1065e07e82c1030f17ac50140fd8be617c4143405b81fa016c0f8812983ea17cc18c826280b703f40cb81f5063207142df85950b5e04a402d83990bd60edc13b812727c20d6c09cc37f177e57ac09c4129930a03f60fa83190ba203f419096c10bd217bc3a4812881fb17c40fa83190be63c4403b8197047a07143a381d501fa372409381f3030e00543a483a6832f07d418c81c501da0814111819703e2098e07e80b0832f03b40e281f506320814111823700b600f465e819680b7181402d82c0844716542c985d103aa262c54485eb0fd6372409381ed2c221e94159875317b508160fa83190b2a164c0ea820513162a24190420583ea0c64102807700b617a45a4420583ea08dc2e880ed267a119c62c820484071c7438b8d4d08ce316454b41f581da07d410e82430c963d820fac1f5038a090c07682230e520d1c2ca85d11a9a369c40082028447090c39480ed068e1d34317832f024615d4040854d1016280a0fac74d1d72532450141c5838a0a040ea85930b2a2a24a1983130486353439441c58502071418780b0838b088c1a5839908da00aa0cbc5950ee217c4a1993db1c1a007414786ed06261c8a07ec399016602a410e860505a64f6a054cd7101662f92015c5d1073202cc0ea802b0b7e26d40fc8263297a08f40fa8be480570e640598197043a1c241558f81084e1e6c117808d1ae203b401582370e52557474781f7015213a419c802d089200a4a2d835f21a248a40e292308057065c10e8127073202cc0cb821d0e120aac0f88f81084e193c3cd822f17d617c40468d7103aa005401580e101665afca2d875702720dfc5f9806101f90aae0cb80b3043a35c45f24197873202cc30287710e12522495e805d0baa231c3768d9f0c0902ce0cb807700b60e64639935f0166502c2df870883574d9443d8f02832f016c03b839901661b9415587530c8619040d582fd0b7e23247e787090dfe0d2c18c81968557016c75c40b380b61dcc33088e9126617742f4805b0ee60e6431f80b30abe10445e182b90a2a0c0403b95d9085e1914321948d02e24d34a38843709ae114454742538ee616f412987150699094e47489330c15065e9e38f5c8307273c21140b3928a0bf202dc0b300ee1974076805b0306065c99e94332cda1e340c4823722b1065e0c180b30312016c32e8077046e0c641298b8a83073f3c02d801901da0aaa02dc39901660af403b805b0032060ca19801b1d45060e7e7805b8732060c0f4823d04120bec1cc81830696065c059818900ee169c0f4865d0ee61c5c42586890d7a0a9c03b823d0b4e0e6415e805b00ee057c0cf405b9166043c08f801500b62c4429042fb847a0e640c1834b0166062403b85a703d21974104884b054e00a44598064830702cc0c18715031202cc03b85bd1b2d02ce32e88e90ee601dc05980fb11724f6c7e740078392) (q (ReplayFast.packedGroup 6 0x36401b82bb0e11038e2de88e9047a090c0298671028624e44974053972a014a070c1e101261f542c58372819740d47c7908d042e032a06bc3bb006d032e06583ab206a0d7423b86cb138a1294253936907ea422c849959b2051032e81a908d006640a406590930952003483580e10d82093c7c7816501ad038684880332052032c849800d206a2e043eb93bb211a12a4b1280d3209a03dc0a687d5115221cc2e2908b0d0e1bec381908f090e12ccae484e0819740d4121906b0b8200cc814908d05f2413406980cb0926128c845908f0cde2272065c00d173103263718560818718cc9d440bb8192282a058c083017502be25284e680e716fc1b680730bea0b6c4c44073aac6049a01bc073010a01cc05880fb006e01cc0c480ae806f02c403980fb015e01dc01b9473047100de058807301f602bc322807711d200dc3b9890304a60af40c392e927aa39ec577944f046e060c2e4953714b616bc09c403780e602c43228ffb063e59b401b94a2815f02c400c8073900e01cc59a8c3904d628f204ec27502cd01cea58807329361ddc18594bf05aa28ac186913518b20884224873480e7526ca5f830b2bb244d495282d514561ddc1868a4d0eba0b2c56c8c3700e630f40dc8bf90ae2222c3538c311872404c605407389b230ca035c06b042e01cc7fb8f9b09523fc2049c705040901ce3648d9a80d7061408c913280bb40d48a583ff2291016ebbf967721d9013e00a8048809b0dfc0e58a56809716fc2e881f8808f55f4028924e8067558c002401187325162006c005001a00448828f51011200b42df8047040e07542e8862f006642040ff829f124e1984a828eb9067e00fc08f831f27820272019cf512bb2081c169803327b500460068005007e0572006c011000a3d4488289ab005a0b84025800d042e3e7c80788b109521f5c2e293bb200e27d4ac08fca8097081c47895d9210100361038f511356441417090ab005a453400682dd006703ec50140118022007610b82071ea244147cf802d27b6403c149829f11622f347e54011840e42ac7a89105135600b49ed914d05c20036149829f0f6a4452005c073185659fa002c17100160064016923118e603ec0028fed225e085c6a3400b80d6002c1cc80051fda173c0069071225e04ac00889cb22cd0046035922b000a173c006907124623fb48978217149a1b0c8e1812b0066077c3e787ef0fc205c402e92bd27020a4c111919121a24c3400a80d1124645dc1148908801b05c4006801d29290036360806b001605c4474800d136e004400a801d070e03d4118898a803b1b04897800500d63fb410b8b43003a470c95e82cf1405007603580051fda085c005922f0b6a00cc0ef87d50ff21f5c3cf83990406024c136916705120b1a008c4b300d6002c915922f073200147f690d1225e085c2da96891c562d0c4e587d70faa09b48b388730ff24af4271829302c20b1c01691c2801b002c035922f07323fb4025805d22ce084400690d112961e543e880eb225d0036025800b245e0e647f6800d246200b48e180af225d003603580051fda01748b3821102e2004400e8a79001617bc123804b245e0e6433f85b1225e20c4062906b046e00fc8fb827b0c522b0a005c06b000a3fb40b882450b9e1e6c489822b2456002c2d785950b7a48c4917912f0066085c9cf87cf0faa1f6c454800d0c0a1b04358804d1f020e4c25d91670096095c0f58e37052604548c880e3120e48b41e18160809b00140358fed0b9e05c4005912f042e00345a18605245e16f46fd94950ada016c0a0819c801b01ac0028fed02e244bc10b922b2dbe03ec4d784dc8017180407d81f8801300545e44005800a470c10e817100d6173ca4a800b0976095c3cd822b0012459c7f6804f048a081c016812b225e4e7c3e787db03d60a4c3ea88a9246248bc91586ff2aa24644071922d020a0034835400b9fda00148e1802d02560904897400982e200148e1821d22ce00b4095912f00d63fb49cf87d70f3e52542e7838f073226f2002c06b02e23fb4103824511d23bac15c912f041200cc9cf87cf0faa1fbc3fc800918b208bc002813b0732080c544922f2456031406580c30cc6372c835800b009a08dc8fb833505860b24b1186a70d861b1432a92310ce2464413f82e505c6000a002c17100123164116822f084e193c0358fed0572087c8978209273e1f3c42b85cf11d212cc1c28005246207748bb80d10402037c07091912452199c23d84e903ed080615c821f02e2002462c822d00d607748bb80d1225e173c474864f045e0e14002820721a205845cc41dd85720802004c06b02e23fb415c821f225e08249cf87d727761f3c3f08033040e3e04a0c83990be6080c91580c51b9641ac004800b04520774118801521a2589caa392290cde05820eec06b02e23fb48978209273e1f3c3f082450b9e23a449085ad04921824113917c82e301ac0b882b903ba01bc9af909883bb05c415c806b049644bc0b88215041207743ea87f906660ae4035821f2ad20a4c161424ba6be3f3c12f4171a45644bc8e1802d025605c47f6939f0fae1e7c10e9167009e01dc10382d505b6272c68e860709b62f9a120c21d22ce0e644e54171a38648ac035935f22ce44bc7f6802d0256272c1cc8abd010a0c8c0b884d7142908ce6b1823701b108a6122822d0106) (ReplayFast.packedGroup 6 0x14e4748dc6809723a4591404791d237fa020c8e9022500ee4748a1680732d0c59b8b4714162b040d38b30802300e400883191ae24eb4040403983f601dc076805880230044b8f8033816600da008c01119c62324040803d030e3f3a008c0ed267a01dc00887730e2e08dc019864527aa10d46ee806880671dcc00880ed01661c5c11b8032806b0a44000403380ee1a246d3954d2a9e00d401985a30c7e187c330848908162852019d33d00ee50cc344803301060f4c7e792ed08ba1a0201ac5eb006d00ce6d3954d0d12187c01993c509e100ce03b86f10c86058c00083310522096c3d44011806601dc00887291e3223a40c585bd1266365a019c01103f61ca2008c07711d200cc0768da7267a0c64008803526724ff449984811eb900d60fd803381da4cf47e780118ee600cc38a801103ad00ce4749339126224cc0c3401183f60062007c6830d4a133cab9400d91f21194000c00d0022000403b9505172a090c7a89105002e25da006c011001a00b47a8400d807e0534008800d06ba00d4b0787d72776003c5b1816101ed003e008800d007e000401a960f0fae4eec0a68033001e5c1c06340338022003401f80352c1e1f5c9dd814d2e0e43ba007c011001a00fc01980352c1e1f4c98c87d511520d740958b83014a003c32980930e0a03843048bb90c5612c402d90e8806b00fc0008011001a03b48a6914b224600d43828c668067004400680010196038c01d914d2296448c0d090aa802300040208011297a090a008c041172a541401480010066004411d8039002e563402a82bc802f089400b4039800208ec1158077000250845c54011805200cca828047002212e401c4011805200cc0008011008e508403b88e904e63bd48dd404780ee0162020cb952a0a000402082250087005c00c4041807217d400081888023000400888c8807300046bb80771715004600880a6806b29a48554011800200441214033800a00ec68a4011802205d4021800115590046ab18005001e194c8a4927f052e1f4c98c807b0162498a007c02900ee070c00683f9229601dc0e1800d07f2145401a40018ca6000400880cb01c600cc8a5805d22923ec48a692c7121622943d5881d041a028400740338022038c0658077007606dc006968b0fae1eac01981c3001e054404f90ad095e2e42019c01100760034008800100ee02ea008c00100220d7401481c5006600dc1d5837a806700040198029006a08dc00883f9230a184402086531ec62dac1cc85f50bd611dc526868325020be4029403580ee49fc0e18217201900ce00880010546452a008c00100ee003400882a12291004603b8005001a000401481c3297a49fc8058399076a16d4023400f806626ac00680010ca643b485590ef16f22d8a000c001006a003c01990ea801f00d40088237001e00042dd8039042e4e7c3e787d30fc24c64875835d1d1e5e1c2dd835d00ee194c36580d1073249444b681a28073402401ac011046e003c0008653006a40347cf8fc100663a3c308835d008206ac7ff8365035a0e643288fbb2326147a01ac01102f201dc01a954f000a4cf46d38069005a43d43644035801e004410b89c3003b553c0024011801e000432980cb0096038c01d8039036e001400680330b7e077c8778f9f16c61f4c98c8b5321c20a2c87490eb09221994176807d047a01dcac1808d01ba54cca828b95019a0a7432189af054a236c3d7400f800201dc855803306ba003c02580e3229a08f41199147094a2852007c001215600cc8a582371d1e443c1ae861100ee194c7d8913f17c200d416b8365048a392c9af839a800300a4007900d0022032c071914b250606dc01d88b1001a1f5c9dd927b095203dc04d80008023003c806914b042e01c2007c0ef001e08dc0bc9505172a0044038801d18e608942a9407181de05e499e8127005a553c00282e908ee0e6405987090b9e0bdc1c94011a21e0744308933d00ee004401680688023451c07789ab0ca6453425480112a9e00145f096bf1e9613dc99d4011a29a451c7d8933d01de26ac8a280d5002252f454c83b500e2160c89c4011a28e453425480ef135601dc32980052d7e01a47a5803701d61bec2fa89bb220a351a007c0cb07fa00140088fb12056451c1459145001e0d8489c401181960ff4002801100f103ae8a690ab13a64452068d325046a460203cc0f501d601e4804803b001a032c9d885c50952401c69792f71f96034433d8fc280f303ac01d800d019600e403c84a9058901e601d8005001a01dc03c85b5249a0144b28883081d7038c03b803b001a16d4002900f01d601dc2fa8b3481eb17d401b40eb80f2494c02890ad106100ee065803b01c6403c07583ab24f903ae941900f042e271a01dc07706ba00ec2fa80ea80770d7406580f500760ff44af403b81ea0e6437280b30cfe0d74afe803b259a568c6a340f597de16ec1ae80cb26ae0ff407a8213171e228a07ac04b03de0ab2025c64511e2012c2fa807701ea0d741da800d0296090c00c8b951d220c0415c84c70ac6594464c40f598e61914a828b9506ee089412180191d220ad405e89da809700a407a95372d46012c73a40f580ee492c1fa823d055a0bcc5de85d9225500ee01d80050ca64d5c8068fb1201e0a14afe96cb0c1e12642558f9f1ffe401cacb900a81d717a43bc92ed047a)))) (q (q (ReplayFast.packedGroup 6 0x1e3c59987b70bee03e496685530d2e428a034c0b318365c7c61380190ed2028c52640198ace006c56b8a3b037a005c60e8c1f015a165c0348019014717dc0224069814a28ec0de856700362b5c60e85330ade22343df888b10ee210c00b8c1f0002004461685990ad630240a486f71ff63d3c1de949c80330294000807700d21a146118019076e3c32034ca4d00ee2ccc342821b0c8a01a2015c0bb01221dd464380bb0122306c0398be5292a438c896802b014502ee0488c1d147630a461680a915ae00ee13281a7007502de63c8c0881632b5c054c1930ace006a048cc1d147630a46128c1f1946211443c88b7012202a4616883d12b6302418081db047d02a651d8c251852307460f8ca31086222cb1e8c27108a21e41df80b0812328ec6128c29183a307c6518843111658f4613884510f220fc1df844d012202a461680b192fa2b5c293894105022f92054c6250a4a1012037c0ad00dd004600880a1825a2f92008c14d028a59b43c6801108d2280ca4a821d024d00460a2814d2cda1e34613842d12aa256451d8653002230b4a6a8c090456528c11d819b035201e4090401b803600fc36d401b984e006c60d80a50a3a05cc0bd8515063a30b43b194cd111a22dc05480a1184102a628a83010e1a1b8c1888c08814305cc18e8c2d007e028496640a5947610fc22a8c1f002e30a200dc01b02ed00ee6048c7917410076613876d1476027c180831305de3022006cc29184e02945eb851d073228ec5018be5015215c4006888f111603144618843003a0dd43cd96430456307c6049089292a00ec5fb8ad7095a30b40398a4d0d4e1b1c33f8186803b30a451d8c2717ca02a400680a517ae14742b8888b108603141cc8e7f183e11acb2180cb073e0072054c4d7184100365f28c27014a2f5c28e8399001a307c236950306ea0eba01dca0317ca52540f98399003600ec742400d984e02945eb851d0ae222443d9888f105a0e6451d8407015a033c048800d185211ac15783bd01b20d741d8400d8732101c00640a58ed21d8c5268c2d00e7010c02e87710afa1c8403980b3132a0e6407681271b924f040f3846d0aea066204fc05d0e4e011202ec09f014a21fc02e8044814b1a3c34886d102d6064401680a881431f04022409f814e3c040a74095833602fa049d0d71491022e18380c880af06a402b4007804e001a015c5bd0055021e022897e81070b6c09e4067860e0e3202bc05700cd0206043840880df10cc09b405b91e6025202cc03f04c2006c10e8077040e00fc2108027038203cc5f2949508d234e44db89b914a9006e1cc801f00360e6400f81c1007e0b6c10e8123278a513c085810d00de01645f28e91022e5e14024404385b6011200fc03f010a007c03b8260803f0b6c00f403581da0056a0d81270216005408140238b4a226c040812480271a1400982210456016c0098023046e010c34240238d0a008c01a88f11ff500d634280130456088402d4023802610b4342822b0442405a009c23d0d0a004c62c80350d0a004c9ea86451b4e08ec32f81e480271a1462c801300360e6411e8a9908d2011434b868518b22dbc002823d008a2934011850908ee1684014936d0115008e5b78b431fba4a0c3128b468037011430240138d0a006c05a8387045a07f415480930d0a02d4116945f18b2004c00d802312460e1c484823b0106276c09440938d0a02d4116945f070e0114840401788ba005a034ceb9085a211a02dcfe5202d0116aec8a03003f03ecaec8b8a802f5c7c02d85f5000201dc12e806904de024c00b8fcf003e275c2b18ff508960984016855313320fd404a8045162a3202049c111289e520200fc093002f177c12e807700b6190c00f943303da02f4a518b952a0a049c11c831f002d024e0348fcf005a5c7c02d8093016e154c4cc837b0705024e03c825880d3016c2fa944f049e575a02dc643003e01dc03492ed0bea190c00f811d023e01dc00a805b0126037c05e81d31541024e06d805a811f3fec466817a81172d145f040818376281a03cc045007e05b42424053836628e2022c053002208dc19780450632087453d8be480a701e4029407b888e11145254053aa9e00a4022832f046e4cf403d831f011600b403b8053006e0d7c0f3808108cd022e016805300ee2f9462c843908ce0012029c5f9043a17cc2f3944f278a09440298ee317a1020662c8bd080f7011403b8da7046e01140038553063e0b44aa7802900f631645f2407b9a7211a40fa82550b460a349bd406f84a201ba03cc2d5008b553c03c804500f601f463a8237065e01ec99e944f26924e54128825e80fb0214964407b80f606740168029065e02041ad407b80f60114197807d007a057c2a9407d8e12035a03dc045065e01ec03e80110bea154cb81815e80fb011403d83b70b9e08dc03e84ed00f2001c2a94081870201ac3128b4280fb142c18c938d0aa501ee11b933d2b9a1e6c12f801105ed01e600880fc808b553c0168045065e08dc99e809501d236649ca82cd142a457c1ad4045805a0114a79831913310116014827d046e0cbc022806b00f200441ad4045865e369c99e8e87008a01ec008963f1246142a03dc31f2906145cb68815e80f300a413e806b06b626643e6945f0efe442a038c8e90de90176474837c80b723a4045405991d22c4a02ac8e9011d) (q (ReplayFast.packedGroup 6 0x3aa44a185950082012a00eca9327e60074001871f0a8615d40128319024e513ca1a8123278a01e402a872d0216012408b840b009500960f48a92800725f40ae800315264fcc2a1857500b60094a1a912c80b7029c54993f308b6150c3ba897d0e4601ac55f805a80d700a403187230dbe2b7c5218c5f00de313a001ca9303d2027c54993f30a8615d43ba897d014e1c8ca1a81230dbe016c0878063175218dc1948a4d17fa444c56f8a4318ba317c3b381b50156042409a800280d31a5c966929480830b543bb86890081019600d802e8003000403d4039800200e2031c00118c5017e000805e80c3000409840598002020a02bc00103b501460008092809f000450f404d80023f1a025c00117a1011e000979a808300042ff403d80022b9201dc001180500de0008c14806700045254031800231da017c00118fd00b6000896e805700044b940258002119a011c0011891007e0008c70803b000420a94570a8611a200dc26d149d00660008a02802f0c7404f4001804a006c00c80770052007c2f585f50002492c911865f0cba1a142d38189010a016400e87170dd2011a000c01f0bea005c01480250572006c00c807703d20ed411e824300022e5432b802d04420c04342864511e21e44639814b1d2208ac011875d05221ea41a884c704ce0cec0158a0710122974a808aba805b006403b91a102fd007e012801f010a0064121823d00ee1a1401b822b01660c7a008c011024d006e00d802580ee09c200dc01b03d2009400b802f006600b2017c019009d00b600d8025082601dc01690e30d0900b601780190036090c03b8025002e028c37281e9082e104c22f83cd008200c401d833d03621414025802c8077009400d80190486105c03b808f0d0900c620b89da805f006400d8243014607a432f80250826117c3218017086a08f4046953305ea0d3c2818e91099200b600c819f0431006e012801b0ef24bb200dc025002e516400c8025002e00040178077039e1b9415e802d06ee009400b80192c82565c2b2841f2a1e006a016c02d00d601fa017c9af004900ae218844b09a62a42012c0dd003208f200ed71f0aa5006e79982588033006403c801b007a062400c401b803201e400c832302a50066093803f212900560ad80070732006400a9563005a24f4af58de6802b558c0ad801b000e41cc9258019002a5c7c1cc85671bce0edc016907d04f212949db89c910364114438821d015e137c36084b3096a1d3c9f0909680370064003801502b6558c925971f073207240138567076e00b413c893d1bce006c252906700a2379c016893d231655f200dcc630c4a3a044e5801d003600945ce903c803b0f8c23b90412096081c1ca401ba0d2419c8368051096a199426f8a3310d900660ad95631e5100560ad80650772195a003c011005200dc00a800702b654dc0328f2907560734911802f003221940d7401980fa15cc4ef80570032395c03b821d04ae2f9200cc5730392277c02b80e7004a00b40268de704f2173c03e8065071e26bc00c86c1120d0066489860c800f005401b80292d561d14a9b87092496001c3c94015806e072400a948d284654dc38485cf057a590404040158022047401387a5006e00a4a9b80190392006c00a85790a92040420983ab074a486490b83ff20cd006e0c08676802b0af400a401983921d0430c96ab27da0056b2089d10c8e06c2008c1c91b92009c0cc4009909a05240e48027157e1a3404a80b5017200240b3400d8d825c7c64381d9010d001600a800d184e001461080a915ae00446148a3b149a00642678c2d0d2e308c9668c1d000e026c31290a4802b003400a8c26801b00146108a3b01522b5c0da80111852003431a8441015a1db426c852f29de132c52683750532308a002c0a915ae308400d8c270a5e0044614800d0c6a28ec22081b5032e101c60e84690136032caa78e5107c6001200dcc21002230a400a8019185a1a5c966820f252500663ba800d080e004421e8090802b0034203801103b2280a006c011185228ec006844d1839003660f800d002a006422d948c803300445f280b1002230a400e8011185228ec6168c1d034e02da00aca3b01522b5c60d8073185a0044614803b1839003660f800d0032307c15c8a4d147602a456b801518460e14426920d2a1e309c3a986b51d4a049cacb80890f4a30742a4809b0a661b0c74590a2802b29340088be5147602a415c801118521d9c00a8c27034a134c447888d10ce20fc50180a915ae0e640088c29147642245fb899b27ee0dd471e8c1d077a026c29984050806188c5f88c792e9604cc6044019949a307c008800d0036116c4268c2314062f9484494952a062fdc0f183752a361fdc435801927ed006e60f800d149a006c62c94951842078c0548ad70a3a309c4d084d9111e1fd4461802b03e22fdcb5a951b00ea30b4611867f070a4834a878e3d177a4ff2015c011140500664268c23099e3082006cc1b00220064006401b802230a41c58a3a803300445f28c79181230740e480a915ae00446148a3b034e00ac4fe8c2c8023004403b8045149a01a4616971f18363074610835f0d2e4b34a2c84db247d004600d8ad7184e01a461687630032306c5eb94d1111a1efc51d895912aa000429a851d183a026c0088243060205646b9818f012e00c4097806100c6) (ReplayFast.packedGroup 5 0x74012803f000a00d400d83db003603b400b8a4d007e0014003804100a6293a00bc01b002e01045278031000e0094000803f000a06fcb66888d116e00a41808311147235ac51f4029803a0104510801b002e293c0188007004a000401f8005037e5b3444688b7047608ac51c83051ad600a2020c025007e005200dc01b007e0014012826d13fd00fe00e801b004a001c07f89ff159a06f463e8ad52bb253245268ae92ea61b8ca63830106860ae416697748063001c2958028803b0914050801b003a03fc4ff401d84ca009200dc01b149a0074aec82450141007600381b9004a000429796cd112e2044018803f000a0b7c43e826d003a019201fc01b0c5900c600d8a4d2bb20ae40028031004a00d61368a2080630014012826d0036293451f8031149e1dc402e86dd0d5a00646e485f1124100c6002800703720094000852f2d9a223445b86fb061235ac00c8a3900362934b2d8a37045600c4b8d8299262a1e6c03893bf05fd00c6527800703720094000852f2d9a222c43b888f10ce053452284cb09e6266c1588a468027004c0ca401b800e06e401280010a5e5b3444b8811003600c4002803f006a33c201fc031003200c436080a10572001401f835717e500fe13680248063532400dc03100520014003802500361a0c1848848806305342a9800709b21b042978025005200fc018862500d100c61038030807f009401f820b168d00fe360869714a6001a01ac26d003900c60128001000e2d1c6268a4f01360c2c180830d10d2306200ec01d060628e2012c04f004a00140038031005e00d4016802b00660c3418b803729aa00f201ac007004a0014018802f061600b401580330d0a31f401b94d501fe00f2018c02529920012012c033000e0ccc3b78025005e03b401e801d008e0bbc01b401d86260072012c333004a00f40188301003a017a012c33300320284012802d005600cc00382df29aa0ae4030803700ae449a018c333004a001c01f81c100da51c415c946f00c10096199804500b2028200ec0570475001e00382b900a200746b88c7a803b014400e8ae3188e00c45248265034e2eb463e8c12803b29c4003c007003a0b54028401d806229241358b40800f01440e39371000e26e408d401584da0012003c0072bb20012003c03104da2922000c001149a10b4a46804e80030bc40008a45009e000c5278a3f0c4a290c36092cd099e5d32000c04f05e228fc000804d109a28f2001d3f3006a000c5498543000e116c00e8015005100761b883d10ac9000e54981e915264fcc2ba812300060074425810f021650d42a1944f0e5a049c03c871f0e2e102c02486d50c5e))) (q (ReplayFast.packedGroup 4 0x22ac3888a428013001452680070006293c00989ff145a039452192cd0032005416882b9146e003c23e88df148a1b8437184db148e28e40048a3c802b293400280e5000e000c5278019145a4abc5f99685001e2912009c027000f001c00b8a42800f004c050802504ca004c00394c91765001e009868501fe0c2c1868013000e005c012800104ca2b345cf85350041004e00980290a2a005418b80ed027e146200ac515133210943758a348027009400a8031003a006c01a80ff002500d61358024803b006c01282cb0029006e00e801b180e00c6a648029802a009200dc01d004a006c56980ff0029006e0038025274e0074014894f111a22dc3df888b048a06f43b6800104da001463e95d906162fd452683010dc6006c0ab870f028e4ee435186a1275100a6012826b165d00760128015003a00a4a64802504d62d1a014c01d01fe0094014826b158100a600e8c7d000e00941228017000200841358b3080434e9c44688b70f7e222c3fd81bd0eda055c3878021028e0bac04c80d32cfe1ee43f2401b8ff61db40ab86e305d61c3c0be83070035007663e8007004a4e9c44688b70f7e222c12281bd01fe53241b3830b149a0c0435387fb002e001c012876d0002319c4b18adf181e055c37182eb0e1e05f400dc1470c424f3433380c2802f) (q (ReplayFast.packedGroup 3 0x413593ad000652fc1868038801300041368023000209b419980190142016400392af00c2000c03287650376004c01e83090676203c3e1880d0fea293401d86a702d215ac0c68135006e0a6c04e801e800300040218009000e046c0069685148900365218007000235e43bd84cd001a28f2004c00705720042000c0070006293c000802713fe14f451f40018002002416680148003002400393ad149a005c5058a37057e1a9c007800700121e0c0018a4f00020c3451e8a390dc6290c96684db06c5005e00482d5002b00241a48006801f0024b508006800300cc0038003149e1d840008c87147e290431286350cb6) (ReplayFast.packedGroup 2 0x1a018c0038009000a35e40018697149a00049d68349060253cc28a800d005600b4017875f259a0c5c186803d006e06d4a5f82cd064a1b8c099808b00ce360c342803b02aa22dc06280c101320914078816f203a041c005400d800e009c0038009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36284 : (runProg 6 (evenMask 217) (s36284,get4 s36284 0) p36284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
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
  intro h24 h26 h68 h72 h76 h82 h86 h88 h90 h102 h106 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36284 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R (R Z6858 u68 68) u108 108),(R u1 Z3 1)⟩,⟨Z966,(R Z4756 u72 72),(R Z7700 u108 108),Z966⟩,⟨Z1945,(R (R Z5517 u26 26) u90 90),Z1945,Z1945⟩,⟨(R u116 Z2696 116),Z6067,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u65 Z226 65),Z3742,Z7010,(R u65 Z226 65)⟩,⟨Z1273,(R (R (R Z4869 u72 72) u102 102) u106 106),Z7829,Z1273⟩,⟨Z2128,(R (R Z5586 u26 26) u90 90),Z2128,Z2128⟩,⟨Z2976,Z6242,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z496 76),(R Z4030 u72 72),Z7169,(R u76 Z496 76)⟩,⟨Z1500,Z5151,Z1500,Z1500⟩,⟨Z2331,(R Z5757 u102 102),Z2331,Z2331⟩,⟨Z3188,Z6556,Z3188,Z3188⟩⟩,⟨⟨Z721,(R (R Z4420 u26 26) u90 90),Z7461,Z721⟩,⟨Z1789,Z5288,Z1789,Z1789⟩,⟨(R u49 Z2509 49),(R Z5849 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),(R Z6713 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,Z6889,(R u65 Z27 65)⟩,⟨Z1023,(R (R (R Z4799 u26 26) u72 72) u90 90),(R Z7743 u108 108),Z1023⟩,⟨Z2022,(R (R (R Z5535 u26 26) u90 90) u106 106),Z2022,Z2022⟩,⟨Z2764,Z6099,Z2764,Z2764⟩⟩,⟨⟨(R Z272 u22 22),Z3811,(R Z7032 u118 118),(R Z272 u22 22)⟩,⟨Z1370,(R (R Z4886 u72 72) u106 106),Z1370,Z1370⟩,⟨Z2148,(R Z5656 u106 106),Z2148,Z2148⟩,⟨(R u63 Z3019 63),Z6311,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4176,(R (R Z7236 u82 82) u118 118),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1553,Z5189,Z1553,Z1553⟩,⟨Z2354,Z5785,Z2354,Z2354⟩,⟨(R Z3224 u118 118),Z6599,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4554 u102 102),(R Z7607 u108 108),(R u79 Z747 79)⟩,⟨Z1823,(R (R Z5420 u26 26) u90 90),Z1823,Z1823⟩,⟨(R u113 Z2533 113),(R Z5954 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,(R Z6742 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,Z6924,(R u1 Z45 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R (R Z4818 u26 26) u72 72) u90 90),(R Z7764 u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2040,(R (R (R (R Z5552 u26 26) u90 90) u102 102) u106 106),Z2040,Z2040⟩,⟨(R u127 Z2837 127),Z6155,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u24 Z356 24),Z3859,Z7121,(R u24 Z356 24)⟩,⟨Z1412,(R (R Z5059 u26 26) u90 90),Z1412,Z1412⟩,⟨(R Z2236 u108 108),Z5715,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3071,Z6454,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z656 79),Z4332,(R (R Z7270 u82 82) u118 118),(R u79 Z656 79)⟩,⟨Z1648,(R (R Z5231 u26 26) u90 90),Z1648,Z1648⟩,⟨Z2371,(R Z5805 u102 102),Z2371,Z2371⟩,⟨(R u127 Z3248 127),(R Z6634 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4610 u102 102),Z7644,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1892,(R Z5457 u106 106),Z1892,Z1892⟩,⟨(R u113 Z2575 113),(R Z5995 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3455,(R Z6786 u68 68),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z148,Z3706,Z6985,Z148⟩,⟨(R u24 Z1190 24),(R (R Z4850 u72 72) u102 102),(R Z7798 u108 108),(R u24 Z1190 24)⟩,⟨Z2073,(R (R (R Z5568 u26 26) u90 90) u106 106),Z2073,Z2073⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6203 u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3886,Z7145,(R u65 Z441 65)⟩,⟨Z1452,(R (R Z5109 u26 26) u90 90),Z1452,Z1452⟩,⟨(R Z2265 u12 12),(R Z5737 u106 106),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u63 Z3127 63),Z6535,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z705,(R (R Z4392 u26 26) u90 90),Z7349,Z705⟩,⟨Z1733,(R Z5268 u102 102),Z1733,Z1733⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5824,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z6672,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z4682,(R Z7671 u118 118),(R (R Z889 u22 22) u26 26)⟩,⟨Z1929,Z5485,Z1929,Z1929⟩,⟨(R u116 Z2680 116),(R (R Z6024 u68 68) u118 118),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3517,(R Z6832 u68 68),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R (R Z6864 u68 68) u108 108),(R u1 Z8 1)⟩,⟨(R u24 Z971 24),(R Z4769 u72 72),Z7722,(R u24 Z971 24)⟩,⟨Z1978,(R (R Z5521 u26 26) u90 90),Z1978,Z1978⟩,⟨Z2700,Z6078,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z237 65),Z3756,Z7015,(R u65 Z237 65)⟩,⟨(R Z1282 u90 90),(R (R Z4873 u72 72) u102 102),(R Z7836 u108 108),(R Z1282 u90 90)⟩,⟨(R Z2134 u106 106),Z5606,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2989 u26 26),Z6255,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4040 u72 72),(R Z7181 u82 82),(R u15 Z531 15)⟩,⟨Z1516,(R Z5161 u102 102),Z1516,Z1516⟩,⟨Z2341,Z5762,Z2341,Z2341⟩,⟨Z3197,Z6566,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z728 15),Z4516,Z7568,(R u15 Z728 15)⟩,⟨Z1799,(R Z5295 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2515 49),Z5855,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R Z6721 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,Z6894,(R u65 Z32 65)⟩,⟨(R Z1048 u22 22),(R Z4805 u72 72),Z7748,(R Z1048 u22 22)⟩,⟨Z2028,(R (R Z5539 u26 26) u90 90),Z2028,Z2028⟩,⟨(R Z2776 u22 22),Z6110,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3823,(R Z7043 u82 82),(R (R Z295 u72 72) u102 102)⟩,⟨Z1381,(R Z4890 u72 72),Z1381,Z1381⟩,⟨Z2152,(R Z5676 u102 102),Z2152,Z2152⟩,⟨(R u63 Z3036 63),Z6336,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4212,(R (R Z7246 u82 82) u118 118),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5215 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2358,(R Z5792 u102 102),Z2358,Z2358⟩,⟨(R Z3228 u118 118),(R Z6610 u108 108),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4564 u106 106),Z7614,(R u79 Z751 79)⟩,⟨Z1831,(R (R (R Z5424 u26 26) u90 90) u106 106),Z1831,Z1831⟩,⟨(R u113 Z2537 113),(R Z5959 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3376,(R (R Z6752 u68 68) u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3684,Z6961,(R (R Z87 u68 68) u82 82)⟩,⟨Z1167,(R (R (R Z4822 u26 26) u72 72) u90 90),(R Z7774 u118 118),Z1167⟩,⟨Z2044,(R (R (R Z5556 u26 26) u90 90) u102 102),Z2044,Z2044⟩,⟨(R u127 Z2847 127),Z6167,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u24 Z369 24),Z3864,(R Z7126 u118 118),(R u24 Z369 24)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5069,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2241,(R Z5719 u102 102),Z2241,Z2241⟩,⟨Z3094,(R Z6475 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z660 79),Z4358,(R Z7274 u82 82),(R u79 Z660 79)⟩,⟨(R Z1657 u88 88),Z5237,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2390,(R Z5809 u102 102),Z2390,Z2390⟩,⟨(R u127 Z3252 127),Z6639,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4638,Z7648,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1897,Z5462,Z1897,Z1897⟩,⟨(R u49 Z2610 49),(R Z6004 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,(R Z6809 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z164,Z3721,Z6993,Z164⟩,⟨(R u24 Z1200 24),(R Z4855 u72 72),(R Z7806 u118 118),(R u24 Z1200 24)⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z5573 u26 26) u90 90),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u49 Z2932 49),(R Z6212 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z3994 u26 26) u72 72) u90 90),Z7152,(R u65 Z450 65)⟩,⟨Z1469,(R (R Z5114 u26 26) u90 90),Z1469,Z1469⟩,⟨Z2295,Z5741,Z2295,Z2295⟩,⟨(R u127 Z3152 127),Z6540,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z709,(R (R Z4399 u26 26) u90 90),(R Z7357 u108 108),Z709⟩,⟨Z1737,Z5273,Z1737,Z1737⟩,⟨Z2475,Z5829,Z2475,Z2475⟩,⟨(R u63 Z3270 63),(R (R Z6683 u108 108) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z935,Z4694,Z7677,Z935⟩,⟨Z1933,(R Z5492 u106 106),Z1933,Z1933⟩,⟨(R u116 Z2684 116),Z6031,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3546,(R Z6839 u68 68),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R (R Z6869 u68 68) u108 108),(R u65 Z19 65)⟩,⟨(R u24 Z976 24),(R (R Z4775 u72 72) u102 102),Z7733,(R u24 Z976 24)⟩,⟨Z2002,(R (R Z5526 u26 26) u90 90),Z2002,Z2002⟩,⟨(R u49 Z2707 49),(R Z6084 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z247,Z3761,(R Z7020 u118 118),Z247⟩,⟨Z1287,(R Z4877 u72 72),(R Z7845 u108 108),Z1287⟩,⟨Z2139,(R Z5617 u102 102),Z2139,Z2139⟩,⟨Z3002,(R Z6274 u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4136 u26 26) u90 90),(R Z7201 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u86 Z1534 86),(R Z5172 u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2345,(R Z5769 u106 106),Z2345,Z2345⟩,⟨Z3203,Z6575,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z734 15),Z4532,Z7590,(R u15 Z734 15)⟩,⟨Z1813,Z5301,Z1813,Z1813⟩,⟨(R u113 Z2525 113),Z5860,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R (R Z6726 u68 68) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R Z6907 u82 82),(R u1 Z37 1)⟩,⟨(R u86 Z1057 86),(R Z4810 u72 72),Z7753,(R u86 Z1057 86)⟩,⟨Z2032,(R (R Z5543 u26 26) u90 90),Z2032,Z2032⟩,⟨Z2806,Z6135,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z318 15),Z3830,(R Z7052 u82 82),(R u15 Z318 15)⟩,⟨Z1389,(R Z4894 u72 72),Z1389,Z1389⟩,⟨Z2156,Z5707,Z2156,Z2156⟩,⟨(R u127 Z3050 127),Z6410,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4232,(R Z7251 u82 82),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5223 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2362,(R (R Z5796 u102 102) u106 106),Z2362,Z2362⟩,⟨(R u63 Z3234 63),Z6615,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4576,(R Z7623 u108 108),(R u79 Z757 79)⟩,⟨(R Z1844 u52 52),(R (R Z5429 u26 26) u90 90),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u49 Z2546 49),(R Z5966 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3393,(R (R Z6757 u68 68) u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,Z6973,(R u1 Z92 1)⟩,⟨(R Z1176 u88 88),(R (R Z4829 u72 72) u102 102),(R Z7780 u118 118),(R Z1176 u88 88)⟩,⟨Z2048,(R (R Z5560 u26 26) u90 90),Z2048,Z2048⟩,⟨Z2855,(R Z6182 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z406,Z3874,Z7130,Z406⟩,⟨(R u76 Z1428 76),Z5100,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2247,(R Z5724 u102 102),Z2247,Z2247⟩,⟨(R u116 Z3099 116),Z6495,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z689,(R (R Z4372 u26 26) u90 90),(R Z7282 u82 82),Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5249 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5813 u102 102),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3256 127),Z6651,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4656 u106 106),(R Z7655 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1919 u102 102),Z5469,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6009 u68 68) u108 108),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3489,(R Z6819 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z194,Z3729,Z6997,Z194⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z4859 u72 72) u102 102),(R Z7811 u108 108),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2084,(R (R Z5578 u26 26) u90 90),Z2084,Z2084⟩,⟨(R u113 Z2947 113),(R Z6218 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z466,(R Z4008 u72 72),Z7157,Z466⟩,⟨Z1480,(R Z5139 u102 102),Z1480,Z1480⟩,⟨Z2312,Z5749,Z2312,Z2312⟩,⟨(R u127 Z3163 127),Z6546,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z713,(R (R Z4410 u26 26) u90 90),(R Z7378 u108 108),Z713⟩,⟨(R Z1761 u102 102),(R (R Z5278 u102 102) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2479,Z5835,Z2479,Z2479⟩,⟨(R u127 Z3291 127),(R Z6688 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z948,Z4704,(R Z7683 u118 118),Z948⟩,⟨Z1937,Z5504,Z1937,Z1937⟩,⟨(R u116 Z2688 116),Z6042,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3572,(R (R Z6843 u68 68) u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R (R Z6877 u68 68) u108 108),(R u65 Z23 65)⟩,⟨Z984,(R Z4780 u72 72),(R Z7739 u118 118),Z984⟩,⟨Z2009,(R (R Z5531 u26 26) u90 90),Z2009,Z2009⟩,⟨(R u113 Z2743 113),(R Z6094 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z258,Z3765,Z7026,Z258⟩,⟨Z1355,(R Z4882 u72 72),Z1355,Z1355⟩,⟨Z2144,Z5638,Z2144,Z2144⟩,⟨(R (R Z3015 u90 90) u106 106),Z6280,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4160,(R Z7228 u82 82),(R u79 Z556 79)⟩,⟨(R u86 Z1541 86),Z5178,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2350,Z5779,Z2350,Z2350⟩,⟨Z3215,(R Z6584 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z743 79),Z4542,(R Z7595 u118 118),(R u79 Z743 79)⟩,⟨Z1818,Z5310,Z1818,Z1818⟩,⟨(R u113 Z2529 113),Z5869,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,(R Z6737 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,(R (R Z6915 u82 82) u118 118),(R u1 Z41 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R (R Z4814 u26 26) u72 72) u90 90),Z7758,(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2036,(R (R Z5548 u26 26) u90 90),Z2036,Z2036⟩,⟨(R u63 Z2823 63),Z6146,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3848,(R Z7113 u108 108),(R u79 Z343 79)⟩,⟨Z1394,(R Z4899 u72 72),Z1394,Z1394⟩,⟨Z2212,Z5711,Z2212,Z2212⟩,⟨(R u127 Z3061 127),(R Z6431 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4314 u26 26) u90 90),(R Z7258 u82 82),(R u79 Z645 79)⟩,⟨(R u24 Z1624 24),(R (R Z5227 u26 26) u90 90),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2366,(R (R Z5801 u102 102) u106 106),Z2366,Z2366⟩,⟨(R u63 Z3239 63),(R Z6624 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4596 u102 102) u106 106),Z7634,(R u15 Z762 15)⟩,⟨(R u116 Z1856 116),Z5452,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u49 Z2550 49),(R Z5983 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3418,(R Z6769 u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3699,(R Z6977 u108 108),(R u65 Z128 65)⟩,⟨Z1181,(R Z4838 u72 72),(R (R Z7789 u108 108) u118 118),Z1181⟩,⟨Z2052,(R (R Z5564 u26 26) u90 90),Z2052,Z2052⟩,⟨(R u24 Z2875 24),(R Z6194 u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3880,(R Z7135 u118 118),(R u1 Z426 1)⟩,⟨(R u76 Z1439 76),(R (R Z5105 u26 26) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2254,(R Z5732 u106 106),Z2254,Z2254⟩,⟨(R u116 Z3112 116),(R Z6526 u118 118),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z697,(R (R Z4379 u26 26) u90 90),(R (R Z7292 u82 82) u118 118),Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5264,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5819 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),Z6660,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4668 u106 106),Z7663,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1925,(R Z5477 u102 102),Z1925,Z1925⟩,⟨(R u113 Z2635 113),(R Z6015 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,(R (R Z6827 u68 68) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3735,Z7002,(R u1 Z211 1)⟩,⟨Z1248,(R Z4864 u72 72),(R Z7823 u108 108),Z1248⟩,⟨Z2108,(R (R Z5582 u26 26) u90 90),Z2108,Z2108⟩,⟨(R u113 Z2956 113),(R (R Z6227 u82 82) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4018 u72 72),Z7162,(R (R Z483 u12 12) u26 26)⟩,⟨Z1494,Z5147,Z1494,Z1494⟩,⟨Z2327,(R Z5753 u102 102),Z2327,Z2327⟩,⟨Z3175,(R Z6551 u108 108),Z3175,Z3175⟩⟩,⟨⟨Z717,(R (R Z4414 u26 26) u90 90),(R (R Z7390 u108 108) u118 118),Z717⟩,⟨Z1771,(R Z5282 u102 102),Z1771,Z1771⟩,⟨(R Z2502 u108 108),(R Z5842 u106 106),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3295 127),Z6699,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z960,Z4716,Z7691,Z960⟩,⟨Z1941,(R (R Z5511 u26 26) u90 90),Z1941,Z1941⟩,⟨(R u116 Z2692 116),Z6058,(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3585,(R Z6849 u68 68),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3598,(R (R Z6861 u68 68) u118 118),(R u1 Z4 1)⟩,⟨Z967,(R Z4757 u72 72),(R Z7707 u108 108),Z967⟩,⟨Z1946,(R (R Z5518 u26 26) u90 90),Z1946,Z1946⟩,⟨(R u116 Z2697 116),Z6070,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u65 Z227 65),Z3745,(R Z7011 u108 108),(R u65 Z227 65)⟩,⟨Z1274,(R (R Z4870 u72 72) u102 102),(R Z7832 u118 118),Z1274⟩,⟨(R Z2130 u106 106),Z5598,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2977,Z6246,Z2977,Z2977⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4034 u72 72),(R Z7172 u118 118),(R (R Z510 u90 90) u106 106)⟩,⟨Z1503,Z5152,Z1503,Z1503⟩,⟨Z2338,(R Z5758 u102 102),Z2338,Z2338⟩,⟨Z3194,(R Z6562 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z722,Z4428,(R Z7469 u108 108),Z722⟩,⟨Z1791,Z5289,Z1791,Z1791⟩,⟨(R u49 Z2510 49),(R Z5852 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3300 127),(R (R Z6714 u68 68) u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,Z6890,(R u65 Z28 65)⟩,⟨Z1038,(R Z4802 u72 72),Z7744,Z1038⟩,⟨Z2024,(R (R Z5536 u26 26) u90 90),Z2024,Z2024⟩,⟨Z2765,(R Z6102 u82 82),Z2765,Z2765⟩⟩,⟨⟨(R Z273 u22 22),Z3813,Z7033,(R Z273 u22 22)⟩,⟨Z1371,(R (R Z4887 u72 72) u106 106),Z1371,Z1371⟩,⟨Z2149,Z5659,Z2149,Z2149⟩,⟨(R u63 Z3023 63),Z6318,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4196,(R Z7241 u82 82),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5192,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2355,(R (R Z5789 u102 102) u106 106),Z2355,Z2355⟩,⟨(R Z3225 u118 118),Z6603,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4556 u102 102),Z7611,(R u79 Z748 79)⟩,⟨Z1825,(R (R Z5421 u26 26) u90 90),Z1825,Z1825⟩,⟨(R u113 Z2534 113),(R Z5955 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3372,(R (R Z6743 u68 68) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,Z6925,(R u65 Z66 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R (R Z4819 u26 26) u72 72) u90 90) u106 106),Z7765,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2041,(R (R (R Z5553 u26 26) u90 90) u102 102),Z2041,Z2041⟩,⟨(R u127 Z2840 127),Z6156,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u24 Z359 24),Z3860,Z7122,(R u24 Z359 24)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5062,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R Z2237 u108 108),Z5716,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3087,Z6455,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z657 79),(R Z4336 u102 102),(R Z7271 u82 82),(R u79 Z657 79)⟩,⟨(R Z1653 u88 88),(R (R Z5232 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2377,(R Z5806 u102 102),Z2377,Z2377⟩,⟨(R u127 Z3249 127),(R Z6635 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4624 u106 106),Z7645,(R u79 Z787 79)⟩,⟨Z1893,Z5458,Z1893,Z1893⟩,⟨(R u49 Z2606 49),(R Z5996 u68 68),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3456,(R (R Z6788 u68 68) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z160,Z3716,Z6986,Z160⟩,⟨(R u24 Z1191 24),(R Z4851 u72 72),Z7799,(R u24 Z1191 24)⟩,⟨(R Z2077 u102 102),(R (R (R Z5569 u26 26) u90 90) u106 106),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2912,(R Z6207 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),(R Z3980 u72 72),Z7146,(R u65 Z446 65)⟩,⟨Z1453,(R (R Z5111 u26 26) u90 90),Z1453,Z1453⟩,⟨(R Z2266 u12 12),Z5738,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u63 Z3128 63),Z6536,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z706,(R (R (R Z4395 u26 26) u90 90) u106 106),Z7353,Z706⟩,⟨Z1734,Z5269,Z1734,Z1734⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5826,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6674 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z917,Z4684,Z7672,Z917⟩,⟨Z1930,Z5486,Z1930,Z1930⟩,⟨(R u116 Z2681 116),(R Z6027 u68 68),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3519,(R (R Z6834 u68 68) u108 108),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R Z6865 u68 68),(R u1 Z9 1)⟩,⟨Z972,(R (R (R Z4770 u26 26) u72 72) u90 90),(R (R Z7725 u108 108) u118 118),Z972⟩,⟨Z1989,(R (R Z5522 u26 26) u90 90),Z1989,Z1989⟩,⟨(R u49 Z2701 49),Z6079,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3758,Z7016,(R u65 Z238 65)⟩,⟨(R Z1283 u90 90),(R (R Z4874 u72 72) u102 102),Z7839,(R Z1283 u90 90)⟩,⟨Z2135,(R Z5608 u102 102),Z2135,Z2135⟩,⟨(R Z2990 u26 26),Z6262,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4044 u72 72),(R (R Z7183 u82 82) u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5166,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2342,Z5763,Z2342,Z2342⟩,⟨Z3198,Z6567,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z730 15),(R Z4520 u102 102),Z7581,(R u15 Z730 15)⟩,⟨Z1800,(R Z5296 u106 106),Z1800,Z1800⟩,⟨(R u49 Z2518 49),Z5856,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R Z6722 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R Z6899 u118 118),(R u65 Z34 65)⟩,⟨(R u86 Z1051 86),(R (R Z4806 u72 72) u106 106),(R Z7749 u108 108),(R u86 Z1051 86)⟩,⟨Z2029,(R (R Z5540 u26 26) u90 90),Z2029,Z2029⟩,⟨(R Z2777 u22 22),Z6130,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u15 Z308 15),Z3827,(R Z7046 u82 82),(R u15 Z308 15)⟩,⟨Z1382,(R Z4891 u72 72),Z1382,Z1382⟩,⟨Z2153,(R Z5692 u106 106),Z2153,Z2153⟩,⟨(R u63 Z3037 63),(R Z6342 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4220 u102 102),(R Z7248 u82 82),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5218,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2359,(R Z5793 u102 102),Z2359,Z2359⟩,⟨(R Z3229 u118 118),(R Z6611 u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z752 79),Z4568,Z7617,(R u79 Z752 79)⟩,⟨Z1833,(R (R Z5425 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u113 Z2538 113),(R (R Z5962 u68 68) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R (R Z6753 u68 68) u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3686,Z6963,Z88⟩,⟨Z1168,(R (R (R Z4823 u26 26) u72 72) u90 90),Z7776,Z1168⟩,⟨Z2045,(R (R (R Z5557 u26 26) u90 90) u102 102),Z2045,Z2045⟩,⟨(R u127 Z2849 127),Z6168,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u24 Z370 24),Z3866,Z7127,(R u24 Z370 24)⟩,⟨Z1425,Z5072,Z1425,Z1425⟩,⟨Z2243,(R Z5721 u102 102),Z2243,Z2243⟩,⟨(R Z3095 u52 52),Z6479,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z669,Z4360,(R (R Z7276 u82 82) u118 118),Z669⟩,⟨Z1659,(R Z5238 u102 102),Z1659,Z1659⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5810 u102 102),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),Z6640,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4640,(R Z7650 u118 118),(R u79 Z794 79)⟩,⟨Z1911,(R Z5464 u102 102),Z1911,Z1911⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6006 u68 68),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3465,(R Z6811 u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3722,Z6994,(R Z165 u12 12)⟩,⟨(R u24 Z1201 24),(R Z4856 u72 72),Z7807,(R u24 Z1201 24)⟩,⟨(R Z2081 u72 72),(R (R Z5574 u26 26) u90 90),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u113 Z2940 113),(R (R Z6214 u82 82) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z3996 u26 26) u72 72) u90 90),(R Z7153 u108 108),(R u65 Z452 65)⟩,⟨Z1470,(R Z5118 u102 102),Z1470,Z1470⟩,⟨Z2300,Z5745,Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z6541,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z710,(R (R Z4400 u26 26) u90 90),(R Z7360 u118 118),Z710⟩,⟨Z1754,Z5274,Z1754,Z1754⟩,⟨Z2476,Z5830,Z2476,Z2476⟩,⟨(R u63 Z3271 63),(R (R Z6684 u108 108) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z938,Z4696,(R Z7678 u108 108),Z938⟩,⟨Z1934,Z5496,Z1934,Z1934⟩,⟨(R u116 Z2685 116),(R Z6034 u82 82),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3547,(R Z6840 u68 68),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z6873 u68 68),(R u65 Z20 65)⟩,⟨Z978,(R Z4776 u72 72),Z7734,Z978⟩,⟨Z2004,(R (R Z5528 u26 26) u90 90),Z2004,Z2004⟩,⟨(R u49 Z2719 49),Z6086,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z249,Z3762,Z7021,Z249⟩,⟨Z1341,(R Z4878 u72 72),(R (R Z7848 u108 108) u118 118),Z1341⟩,⟨Z2140,(R Z5619 u102 102),Z2140,Z2140⟩,⟨(R Z3012 u106 106),(R Z6276 u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4148,(R Z7217 u82 82),(R u79 Z550 79)⟩,⟨(R u86 Z1535 86),(R Z5173 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2347,(R Z5770 u106 106),Z2347,Z2347⟩,⟨Z3209,Z6576,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z735 15),Z4536,Z7591,(R u15 Z735 15)⟩,⟨Z1814,Z5307,Z1814,Z1814⟩,⟨(R u113 Z2526 113),Z5861,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R Z6727 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R Z6909 u82 82),(R u1 Z38 1)⟩,⟨(R u86 Z1058 86),(R Z4811 u72 72),(R Z7754 u108 108),(R u86 Z1058 86)⟩,⟨Z2033,(R (R (R Z5544 u26 26) u90 90) u106 106),Z2033,Z2033⟩,⟨(R u63 Z2811 63),Z6138,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3831,Z7097,(R u15 Z320 15)⟩,⟨Z1390,(R Z4895 u72 72),Z1390,Z1390⟩,⟨Z2189,(R Z5708 u102 102),Z2189,Z2189⟩,⟨(R u127 Z3051 127),Z6411,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4238,(R (R Z7252 u82 82) u108 108),(R u15 Z621 15)⟩,⟨Z1606,(R (R Z5224 u26 26) u90 90),Z1606,Z1606⟩,⟨Z2363,(R (R Z5797 u102 102) u106 106),Z2363,Z2363⟩,⟨(R u63 Z3235 63),Z6616,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z758,Z4580,(R Z7626 u108 108),Z758⟩,⟨Z1845,(R (R Z5430 u26 26) u90 90),Z1845,Z1845⟩,⟨(R u49 Z2547 49),(R Z5971 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,(R (R (R Z6759 u68 68) u82 82) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3692,Z6974,(R u1 Z104 1)⟩,⟨(R Z1177 u88 88),(R Z4832 u72 72),Z7781,(R Z1177 u88 88)⟩,⟨Z2049,(R (R Z5561 u26 26) u90 90),Z2049,Z2049⟩,⟨Z2859,(R Z6184 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3875,Z7131,(R u1 Z414 1)⟩,⟨(R u76 Z1430 76),(R (R Z5102 u26 26) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2248,Z5728,Z2248,Z2248⟩,⟨Z3101,(R Z6514 u108 108),Z3101,Z3101⟩⟩,⟨⟨Z693,(R (R Z4376 u26 26) u90 90),(R (R Z7283 u82 82) u108 108),Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5258,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5814 u102 102),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3257 127),(R Z6654 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4658 u106 106),(R Z7658 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1920 u102 102),Z5470,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2632 113),(R (R Z6011 u68 68) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,(R Z6820 u68 68),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3730,(R Z6999 u118 118),(R u1 Z200 1)⟩,⟨(R u24 (R Z1206 u22 22) 24),(R Z4860 u72 72),(R Z7813 u118 118),(R u24 (R Z1206 u22 22) 24)⟩,⟨Z2104,(R (R Z5579 u26 26) u90 90),Z2104,Z2104⟩,⟨(R u113 Z2952 113),(R Z6219 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4012 u72 72),(R Z7158 u108 108),(R (R Z480 u12 12) u26 26)⟩,⟨Z1481,(R Z5141 u106 106),Z1481,Z1481⟩,⟨Z2318,Z5750,Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z6547,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z714,(R (R Z4411 u26 26) u90 90),Z7379,Z714⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5279 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2494,Z5836,Z2494,Z2494⟩,⟨(R u127 Z3292 127),(R Z6694 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z949,Z4708,(R Z7687 u118 118),Z949⟩,⟨Z1938,Z5506,Z1938,Z1938⟩,⟨(R u116 Z2689 116),Z6050,(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3574,(R Z6844 u68 68),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R (R Z6879 u68 68) u118 118),(R u65 Z24 65)⟩,⟨(R u24 Z987 24),(R Z4781 u72 72),Z7740,(R u24 Z987 24)⟩,⟨Z2010,(R (R Z5532 u26 26) u90 90),Z2010,Z2010⟩,⟨(R u113 Z2744 113),(R Z6095 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z262,Z3767,(R Z7027 u108 108),Z262⟩,⟨Z1364,(R (R Z4883 u72 72) u106 106),Z1364,Z1364⟩,⟨Z2145,Z5640,Z2145,Z2145⟩,⟨(R (R Z3016 u90 90) u106 106),Z6290,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4164 u106 106),(R Z7229 u82 82),(R u79 Z557 79)⟩,⟨Z1542,Z5179,Z1542,Z1542⟩,⟨Z2351,Z5780,Z2351,Z2351⟩,⟨Z3216,Z6587,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z744 79),Z4544,Z7596,(R u79 Z744 79)⟩,⟨Z1819,Z5311,Z1819,Z1819⟩,⟨(R u113 Z2530 113),Z5883,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,(R Z6738 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R Z6916 u82 82),(R u1 Z42 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R Z4815 u26 26) u72 72) u90 90),(R Z7759 u108 108),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2037,(R (R Z5549 u26 26) u90 90),Z2037,Z2037⟩,⟨(R u63 Z2824 63),Z6147,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3849,Z7118,(R u79 Z344 79)⟩,⟨Z1399,(R Z4900 u72 72),Z1399,Z1399⟩,⟨Z2214,Z5712,Z2214,Z2214⟩,⟨(R u127 Z3062 127),Z6436,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4316 u26 26) u90 90),(R (R Z7260 u82 82) u108 108),(R u79 Z646 79)⟩,⟨Z1629,(R (R (R Z5228 u26 26) u90 90) u106 106),Z1629,Z1629⟩,⟨Z2367,(R Z5802 u102 102),Z2367,Z2367⟩,⟨(R u63 Z3241 63),Z6626,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4600 u102 102),Z7636,(R u15 Z766 15)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5453,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u49 Z2551 49),(R Z5990 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,(R Z6772 u68 68),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3701,Z6978,(R u65 Z129 65)⟩,⟨(R u24 Z1187 24),(R (R Z4840 u72 72) u102 102),(R Z7790 u108 108),(R u24 Z1187 24)⟩,⟨Z2061,(R (R Z5565 u26 26) u90 90),Z2061,Z2061⟩,⟨(R Z2880 u52 52),(R Z6195 u82 82),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,Z7136,(R u65 Z434 65)⟩,⟨(R u76 Z1440 76),(R (R (R Z5106 u26 26) u90 90) u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2256,(R Z5734 u106 106),Z2256,Z2256⟩,⟨(R u116 Z3115 116),(R Z6527 u118 118),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z702,(R (R Z4380 u26 26) u90 90),Z7322,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5265,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5820 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R Z6667 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4672 u106 106),(R Z7665 u118 118),(R (R Z885 u22 22) u26 26)⟩,⟨Z1926,(R Z5478 u102 102),Z1926,Z1926⟩,⟨(R u113 Z2636 113),(R Z6016 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,(R Z6829 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3738,(R Z7004 u108 108),(R u1 Z213 1)⟩,⟨(R Z1257 u26 26),(R Z4865 u72 72),(R (R Z7825 u108 108) u118 118),(R Z1257 u26 26)⟩,⟨Z2109,(R (R Z5583 u26 26) u90 90),Z2109,Z2109⟩,⟨(R u113 Z2958 113),(R Z6230 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4020 u72 72),(R Z7163 u108 108),(R Z484 u26 26)⟩,⟨Z1496,(R Z5148 u102 102),Z1496,Z1496⟩,⟨Z2328,(R (R Z5754 u102 102) u106 106),Z2328,Z2328⟩,⟨Z3177,(R Z6552 u108 108),Z3177,Z3177⟩⟩,⟨⟨Z718,(R (R Z4415 u26 26) u90 90),Z7413,Z718⟩,⟨Z1786,(R Z5283 u102 102),Z1786,Z1786⟩,⟨(R Z2503 u108 108),(R Z5843 u106 106),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3296 127),Z6700,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z961,Z4720,(R Z7692 u108 108),Z961⟩,⟨Z1942,(R (R (R Z5512 u26 26) u90 90) u102 102),Z1942,Z1942⟩,⟨(R u116 Z2693 116),Z6062,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3589,(R (R Z6851 u68 68) u108 108),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3602,(R Z6862 u68 68),(R u1 Z5 1)⟩,⟨Z969,(R (R Z4759 u72 72) u102 102),(R Z7713 u108 108),Z969⟩,⟨Z1948,(R (R Z5519 u26 26) u90 90),Z1948,Z1948⟩,⟨(R u116 Z2698 116),Z6072,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3746,Z7012,(R u65 Z232 65)⟩,⟨Z1277,(R (R Z4871 u72 72) u102 102),(R Z7833 u108 108),Z1277⟩,⟨(R Z2131 u106 106),(R Z5599 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2987 u26 26),Z6250,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z512,(R Z4036 u72 72),(R Z7176 u82 82),Z512⟩,⟨Z1504,Z5153,Z1504,Z1504⟩,⟨Z2339,(R Z5759 u102 102),Z2339,Z2339⟩,⟨Z3195,(R Z6563 u118 118),Z3195,Z3195⟩⟩,⟨⟨Z723,Z4458,Z7470,Z723⟩,⟨Z1796,(R Z5292 u106 106),Z1796,Z1796⟩,⟨(R u49 Z2511 49),Z5853,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3316,(R Z6715 u68 68),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,Z6891,(R u65 Z29 65)⟩,⟨(R Z1045 u22 22),(R Z4803 u72 72),(R Z7746 u118 118),(R Z1045 u22 22)⟩,⟨Z2025,(R (R Z5537 u26 26) u90 90),Z2025,Z2025⟩,⟨Z2767,(R Z6104 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u86 Z281 86),Z3816,(R Z7036 u118 118),(R u86 Z281 86)⟩,⟨Z1375,(R (R Z4888 u72 72) u106 106),Z1375,Z1375⟩,⟨Z2150,Z5661,Z2150,Z2150⟩,⟨(R u63 Z3024 63),(R Z6330 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4198 u26 26) u90 90),(R (R Z7243 u82 82) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5208 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2356,(R Z5790 u102 102),Z2356,Z2356⟩,⟨Z3226,Z6604,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z749 79),Z4560,Z7612,(R u79 Z749 79)⟩,⟨Z1827,(R (R (R Z5422 u26 26) u90 90) u102 102),Z1827,Z1827⟩,⟨(R u113 Z2535 113),(R Z5956 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3373,(R Z6747 u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,(R Z6930 u118 118),(R u65 Z68 65)⟩,⟨Z1129,(R (R (R Z4820 u26 26) u72 72) u90 90),(R Z7768 u118 118),Z1129⟩,⟨Z2042,(R (R (R Z5554 u26 26) u90 90) u102 102),Z2042,Z2042⟩,⟨(R u127 Z2841 127),(R Z6163 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u24 Z365 24),Z3861,(R Z7123 u108 108),(R u24 Z365 24)⟩,⟨(R Z1416 u26 26),(R Z5064 u102 102),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2238 u108 108),(R Z5717 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3090,Z6458,Z3090,Z3090⟩⟩,⟨⟨(R u79 Z658 79),(R Z4344 u106 106),(R Z7272 u82 82),(R u79 Z658 79)⟩,⟨(R Z1654 u88 88),(R (R Z5233 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2378,(R Z5807 u102 102),Z2378,Z2378⟩,⟨(R u127 Z3250 127),(R Z6636 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4628,Z7646,(R u79 Z788 79)⟩,⟨Z1894,Z5460,Z1894,Z1894⟩,⟨(R u49 Z2607 49),(R Z5999 u68 68),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3458,(R Z6792 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3718,(R Z6987 u108 108),(R Z162 u12 12)⟩,⟨(R u24 Z1192 24),(R (R Z4852 u72 72) u106 106),(R Z7801 u118 118),(R u24 Z1192 24)⟩,⟨(R (R Z2078 u72 72) u102 102),(R (R (R Z5570 u26 26) u90 90) u106 106),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u49 Z2920 49),(R Z6210 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3984 u72 72),(R Z7150 u118 118),(R u65 Z447 65)⟩,⟨Z1454,(R (R Z5112 u26 26) u90 90),Z1454,Z1454⟩,⟨(R Z2267 u12 12),Z5739,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u63 Z3140 63),Z6538,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z707,(R (R (R Z4396 u26 26) u90 90) u106 106),Z7354,Z707⟩,⟨Z1735,(R Z5270 u106 106),Z1735,Z1735⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5827,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R Z6675 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z922,Z4688,(R Z7673 u108 108),Z922⟩,⟨Z1931,(R Z5490 u106 106),Z1931,Z1931⟩,⟨(R u116 Z2682 116),(R Z6028 u68 68),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3524,(R Z6835 u68 68),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R (R Z6867 u68 68) u118 118),(R u1 Z12 1)⟩,⟨Z973,(R Z4773 u72 72),(R Z7726 u108 108),Z973⟩,⟨Z1999,(R (R (R Z5523 u26 26) u90 90) u102 102),Z1999,Z1999⟩,⟨(R u49 Z2705 49),(R Z6082 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3759,(R Z7017 u108 108),(R u65 Z239 65)⟩,⟨(R Z1285 u90 90),(R (R Z4875 u72 72) u102 102),(R Z7842 u118 118),(R Z1285 u90 90)⟩,⟨Z2137,Z5611,Z2137,Z2137⟩,⟨(R Z2991 u26 26),Z6263,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4048 u72 72),(R Z7184 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u86 Z1528 86),Z5167,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2343,Z5764,Z2343,Z2343⟩,⟨Z3200,Z6568,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z731 15),Z4524,Z7588,(R u15 Z731 15)⟩,⟨Z1808,(R Z5297 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2522 49),Z5857,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3322,(R Z6723 u68 68),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z35,Z3654,Z6900,Z35⟩,⟨(R u86 Z1052 86),(R Z4807 u72 72),Z7750,(R u86 Z1052 86)⟩,⟨Z2030,(R (R Z5541 u26 26) u90 90),Z2030,Z2030⟩,⟨(R Z2778 u22 22),Z6131,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3828,(R Z7047 u82 82),(R u15 Z309 15)⟩,⟨Z1387,(R Z4892 u72 72),Z1387,Z1387⟩,⟨Z2154,Z5693,Z2154,Z2154⟩,⟨(R u127 Z3045 127),(R Z6343 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z618,Z4224,(R Z7249 u82 82),Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5219,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2360,(R Z5794 u102 102),Z2360,Z2360⟩,⟨(R u63 Z3232 63),(R Z6612 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4572,(R Z7618 u108 108),(R u79 Z753 79)⟩,⟨Z1836,(R (R Z5427 u26 26) u90 90),Z1836,Z1836⟩,⟨(R u113 Z2540 113),(R (R Z5963 u68 68) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,(R (R Z6754 u68 68) u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3689,Z6964,(R u1 Z90 1)⟩,⟨Z1171,(R (R (R Z4824 u26 26) u72 72) u90 90),(R Z7777 u108 108),Z1171⟩,⟨Z2046,(R (R (R Z5558 u26 26) u90 90) u102 102),Z2046,Z2046⟩,⟨(R u127 Z2850 127),(R Z6170 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u24 Z372 24),Z3868,Z7128,(R u24 Z372 24)⟩,⟨(R u76 Z1426 76),(R (R Z5088 u26 26) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2244,(R Z5722 u102 102),Z2244,Z2244⟩,⟨(R Z3096 u52 52),Z6491,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z671,Z4364,(R Z7277 u82 82),Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5240 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5811 u102 102),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3254 127),(R Z6647 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4648,Z7651,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,(R Z5466 u106 106),Z1912,Z1912⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6007 u68 68),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3467,(R (R Z6813 u68 68) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3725,Z6995,(R Z166 u12 12)⟩,⟨(R u24 Z1202 24),(R Z4857 u72 72),(R Z7808 u108 108),(R u24 Z1202 24)⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R Z5576 u26 26) u90 90),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u113 Z2943 113),(R (R Z6215 u82 82) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z455,(R Z4000 u72 72),Z7154,Z455⟩,⟨Z1471,(R Z5131 u106 106),Z1471,Z1471⟩,⟨Z2303,Z5747,Z2303,Z2303⟩,⟨(R u127 Z3154 127),Z6542,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z711,(R (R Z4408 u26 26) u90 90),Z7362,Z711⟩,⟨(R (R Z1759 u102 102) u106 106),Z5275,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2477,Z5831,Z2477,Z2477⟩,⟨(R u63 Z3272 63),(R Z6686 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z940,Z4698,(R (R Z7680 u108 108) u118 118),Z940⟩,⟨Z1935,Z5497,Z1935,Z1935⟩,⟨(R u116 Z2686 116),(R Z6035 u82 82),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3550,(R Z6841 u68 68),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R (R Z6874 u68 68) u108 108),(R u65 Z21 65)⟩,⟨(R u24 Z981 24),(R (R Z4777 u72 72) u106 106),(R Z7736 u108 108),(R u24 Z981 24)⟩,⟨Z2006,(R (R Z5529 u26 26) u90 90),Z2006,Z2006⟩,⟨(R u113 Z2738 113),Z6087,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z251,Z3763,(R Z7022 u108 108),Z251⟩,⟨Z1343,(R Z4879 u72 72),(R Z7851 u118 118),Z1343⟩,⟨Z2141,(R Z5622 u102 102),Z2141,Z2141⟩,⟨(R Z3013 u90 90),Z6278,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4152,(R Z7220 u82 82),(R u79 Z551 79)⟩,⟨Z1536,(R Z5174 u106 106),Z1536,Z1536⟩,⟨Z2348,Z5774,Z2348,Z2348⟩,⟨Z3210,Z6579,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z741 15),Z4538,(R Z7592 u108 108),(R u15 Z741 15)⟩,⟨Z1815,Z5308,Z1815,Z1815⟩,⟨(R u113 Z2527 113),Z5864,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R (R Z6729 u68 68) u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R Z6910 u82 82),(R u1 Z39 1)⟩,⟨Z1075,(R Z4812 u72 72),Z7755,Z1075⟩,⟨Z2034,(R (R Z5545 u26 26) u90 90),Z2034,Z2034⟩,⟨(R u63 Z2814 63),Z6139,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3842,Z7100,(R u79 Z340 79)⟩,⟨Z1392,(R Z4897 u72 72),Z1392,Z1392⟩,⟨Z2191,Z5709,Z2191,Z2191⟩,⟨(R u127 Z3056 127),Z6412,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4240,(R (R Z7255 u82 82) u118 118),(R u15 Z622 15)⟩,⟨(R u24 Z1617 24),(R (R Z5225 u26 26) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2364,(R (R Z5798 u102 102) u106 106),Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R Z6622 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4584,Z7629,(R u15 Z760 15)⟩,⟨(R u116 Z1847 116),Z5441,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u49 Z2548 49),(R Z5979 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3412,(R (R Z6760 u68 68) u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3696,Z6975,(R u65 Z126 65)⟩,⟨(R Z1179 u88 88),(R Z4835 u72 72),(R Z7782 u108 108),(R Z1179 u88 88)⟩,⟨Z2050,(R (R Z5562 u26 26) u90 90),Z2050,Z2050⟩,⟨(R u24 Z2863 24),(R Z6186 u82 82),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u1 Z415 1),Z3878,(R Z7132 u108 108),(R u1 Z415 1)⟩,⟨(R u76 Z1437 76),(R (R Z5103 u26 26) u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2250,Z5729,Z2250,Z2250⟩,⟨(R u116 Z3106 116),(R Z6515 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z694,(R (R Z4377 u26 26) u90 90),(R (R (R Z7285 u82 82) u108 108) u118 118),Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5259 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2401,(R Z5817 u106 106),Z2401,Z2401⟩,⟨(R u127 Z3259 127),(R Z6655 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4660 u106 106),Z7660,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),Z5471,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2633 113),(R (R Z6012 u68 68) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,(R Z6822 u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3732,Z7000,(R u1 Z201 1)⟩,⟨Z1235,(R (R Z4861 u72 72) u106 106),(R Z7817 u118 118),Z1235⟩,⟨Z2105,(R (R Z5580 u26 26) u90 90),Z2105,Z2105⟩,⟨(R u113 Z2953 113),(R Z6220 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4014 u72 72) u102 102),Z7159,(R Z481 u12 12)⟩,⟨Z1482,Z5144,Z1482,Z1482⟩,⟨Z2319,Z5751,Z2319,Z2319⟩,⟨(R u127 Z3165 127),Z6548,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z715,(R (R Z4412 u26 26) u90 90),(R Z7381 u118 118),Z715⟩,⟨Z1765,(R Z5280 u102 102),Z1765,Z1765⟩,⟨Z2495,(R Z5839 u106 106),Z2495,Z2495⟩,⟨(R u127 Z3293 127),(R Z6695 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z950,Z4710,Z7688,Z950⟩,⟨Z1939,(R (R Z5509 u26 26) u90 90),Z1939,Z1939⟩,⟨(R u116 Z2690 116),Z6054,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3575,(R (R Z6846 u68 68) u118 118),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R (R Z6883 u68 68) u118 118),(R u65 Z25 65)⟩,⟨(R u116 Z1005 116),(R Z4782 u72 72),Z7741,(R u116 Z1005 116)⟩,⟨Z2015,(R (R (R Z5533 u26 26) u90 90) u102 102),Z2015,Z2015⟩,⟨(R u113 Z2745 113),(R Z6096 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3774,(R (R Z7029 u108 108) u118 118),(R Z270 u22 22)⟩,⟨Z1366,(R (R Z4884 u72 72) u106 106),Z1366,Z1366⟩,⟨Z2146,Z5653,Z2146,Z2146⟩,⟨(R (R Z3017 u90 90) u106 106),Z6291,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z594 76),Z4168,(R Z7231 u82 82),(R u76 Z594 76)⟩,⟨(R u86 Z1546 86),Z5183,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2352,Z5783,Z2352,Z2352⟩,⟨Z3219,Z6588,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z745 79),Z4548,(R Z7600 u108 108),(R u79 Z745 79)⟩,⟨Z1820,(R (R Z5418 u26 26) u90 90),Z1820,Z1820⟩,⟨(R u113 Z2531 113),Z5915,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R Z6739 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,Z6922,(R u1 Z43 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R Z4816 u26 26) u72 72) u90 90),(R (R Z7761 u108 108) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2038,(R (R Z5550 u26 26) u90 90),Z2038,Z2038⟩,⟨(R u63 Z2826 63),(R Z6150 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3854,Z7119,(R u79 Z346 79)⟩,⟨Z1401,(R Z4901 u72 72),Z1401,Z1401⟩,⟨Z2229,Z5713,Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R Z6442 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4326,(R Z7264 u82 82),(R u79 Z647 79)⟩,⟨Z1644,(R (R Z5229 u26 26) u90 90),Z1644,Z1644⟩,⟨Z2368,(R Z5803 u102 102),Z2368,Z2368⟩,⟨(R u63 Z3244 63),Z6627,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4602 u102 102),(R Z7638 u108 108),(R u15 Z767 15)⟩,⟨Z1871,Z5454,Z1871,Z1871⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z5991 u68 68),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3451,(R (R Z6774 u68 68) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R Z6980 u118 118),(R u65 Z130 65)⟩,⟨(R u24 Z1188 24),(R Z4845 u72 72),(R Z7796 u118 118),(R u24 Z1188 24)⟩,⟨Z2062,(R (R (R Z5566 u26 26) u90 90) u106 106),Z2062,Z2062⟩,⟨(R u116 Z2891 116),(R Z6196 u82 82),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3883,(R Z7140 u108 108),(R u65 Z437 65)⟩,⟨(R Z1442 u90 90),(R (R Z5107 u26 26) u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2259,(R Z5735 u106 106),Z2259,Z2259⟩,⟨(R Z3120 u108 108),Z6530,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z703,(R (R Z4384 u26 26) u90 90),Z7344,Z703⟩,⟨Z1712,Z5266,Z1712,Z1712⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5822 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,Z6670,Z3264,Z3264⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4676,Z7667,(R (R Z886 u22 22) u26 26)⟩,⟨Z1927,(R Z5479 u102 102),Z1927,Z1927⟩,⟨(R u116 Z2678 116),(R (R Z6022 u68 68) u118 118),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3500,(R Z6830 u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3739,(R Z7007 u118 118),(R u65 Z221 65)⟩,⟨(R Z1259 u26 26),(R Z4866 u72 72),(R Z7826 u108 108),(R Z1259 u26 26)⟩,⟨Z2121,(R (R Z5584 u26 26) u90 90),Z2121,Z2121⟩,⟨Z2961,(R Z6231 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z4024 u72 72) u106 106),(R (R Z7165 u108 108) u118 118),(R (R Z485 u12 12) u26 26)⟩,⟨Z1497,Z5149,Z1497,Z1497⟩,⟨Z2329,(R Z5755 u102 102),Z2329,Z2329⟩,⟨Z3182,Z6554,Z3182,Z3182⟩⟩,⟨⟨Z719,(R (R Z4416 u26 26) u90 90),Z7446,Z719⟩,⟨Z1787,(R Z5284 u102 102),Z1787,Z1787⟩,⟨Z2504,(R Z5846 u106 106),Z2504,Z2504⟩,⟨(R u127 Z3297 127),(R Z6710 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z964,Z4732,Z7696,Z964⟩,⟨Z1943,(R (R (R Z5514 u26 26) u90 90) u106 106),Z1943,Z1943⟩,⟨(R u116 Z2694 116),Z6063,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3591,(R (R Z6854 u68 68) u118 118),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R Z6863 u68 68),(R u1 Z6 1)⟩,⟨Z970,(R Z4764 u72 72),(R Z7721 u118 118),Z970⟩,⟨Z1977,(R (R Z5520 u26 26) u90 90),Z1977,Z1977⟩,⟨(R u116 Z2699 116),Z6075,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3749,(R Z7014 u118 118),(R u65 Z233 65)⟩,⟨Z1280,(R (R Z4872 u72 72) u102 102),(R (R Z7835 u108 108) u118 118),Z1280⟩,⟨(R Z2133 u106 106),Z5602,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2988 u26 26),Z6254,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4038 u72 72),(R Z7178 u82 82),(R u15 Z529 15)⟩,⟨Z1510,(R Z5159 u102 102),Z1510,Z1510⟩,⟨Z2340,(R Z5761 u106 106),Z2340,Z2340⟩,⟨Z3196,(R Z6564 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z727 15),Z4472,(R Z7472 u118 118),(R u15 Z727 15)⟩,⟨Z1798,(R Z5294 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2514 49),Z5854,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z6719 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,Z6893,(R u65 Z30 65)⟩,⟨(R Z1046 u22 22),(R (R Z4804 u72 72) u102 102),Z7747,(R Z1046 u22 22)⟩,⟨Z2027,(R (R Z5538 u26 26) u90 90),Z2027,Z2027⟩,⟨(R Z2775 u22 22),Z6106,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u86 Z290 86),Z3817,(R Z7042 u82 82),(R u86 Z290 86)⟩,⟨Z1376,(R Z4889 u72 72),Z1376,Z1376⟩,⟨Z2151,(R Z5674 u102 102),Z2151,Z2151⟩,⟨(R u63 Z3025 63),Z6334,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R Z4200 u26 26) u90 90),(R Z7244 u82 82),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5211,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2357,(R Z5791 u102 102),Z2357,Z2357⟩,⟨(R Z3227 u118 118),Z6607,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4562 u106 106),(R Z7613 u108 108),(R u79 Z750 79)⟩,⟨Z1829,(R (R Z5423 u26 26) u90 90),Z1829,Z1829⟩,⟨(R u113 Z2536 113),(R Z5958 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,(R (R Z6748 u68 68) u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,Z6939,(R u65 Z70 65)⟩,⟨(R u24 Z1130 24),(R (R (R Z4821 u26 26) u72 72) u90 90),(R Z7771 u108 108),(R u24 Z1130 24)⟩,⟨Z2043,(R (R (R Z5555 u26 26) u90 90) u102 102),Z2043,Z2043⟩,⟨(R u127 Z2846 127),Z6166,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z366,Z3863,Z7124,Z366⟩,⟨(R Z1419 u12 12),(R Z5066 u106 106),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R Z2240 u108 108),(R (R Z5718 u102 102) u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3092 u52 52),Z6463,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u79 Z659 79),Z4356,(R (R Z7273 u82 82) u108 108),(R u79 Z659 79)⟩,⟨(R Z1656 u88 88),(R (R Z5234 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2384,(R Z5808 u102 102),Z2384,Z2384⟩,⟨(R u127 Z3251 127),Z6638,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4634,(R Z7647 u108 108),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1896,Z5461,Z1896,Z1896⟩,⟨(R u49 Z2609 49),(R Z6003 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3460,(R Z6808 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3719,Z6992,(R Z163 u12 12)⟩,⟨(R u24 Z1199 24),(R Z4853 u72 72),(R Z7803 u108 108),(R u24 Z1199 24)⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R (R Z5571 u26 26) u90 90) u106 106),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u49 Z2921 49),(R Z6211 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3992 u72 72),Z7151,(R u65 Z449 65)⟩,⟨Z1465,(R (R Z5113 u26 26) u90 90),Z1465,Z1465⟩,⟨(R Z2268 u12 12),Z5740,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u127 Z3151 127),Z6539,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z708,(R (R Z4397 u26 26) u90 90),Z7355,Z708⟩,⟨Z1736,Z5271,Z1736,Z1736⟩,⟨Z2454,Z5828,Z2454,Z2454⟩,⟨(R u63 Z3269 63),(R (R Z6682 u108 108) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z934,Z4692,(R Z7676 u118 118),Z934⟩,⟨Z1932,(R Z5491 u106 106),Z1932,Z1932⟩,⟨(R u116 Z2683 116),Z6030,(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3525,(R (R Z6837 u68 68) u118 118),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R Z6868 u68 68),(R u1 Z18 1)⟩,⟨(R u24 Z975 24),(R Z4774 u72 72),Z7729,(R u24 Z975 24)⟩,⟨Z2001,(R (R (R Z5525 u26 26) u90 90) u106 106),Z2001,Z2001⟩,⟨(R u49 Z2706 49),(R Z6083 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z244,Z3760,Z7018,Z244⟩,⟨(R Z1286 u90 90),(R (R Z4876 u72 72) u106 106),(R (R Z7844 u108 108) u118 118),(R Z1286 u90 90)⟩,⟨Z2138,Z5615,Z2138,Z2138⟩,⟨Z2992,Z6270,Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4132,(R Z7195 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1530,Z5168,Z1530,Z1530⟩,⟨Z2344,(R Z5768 u106 106),Z2344,Z2344⟩,⟨Z3201,Z6571,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z732 15),(R Z4528 u106 106),Z7589,(R u15 Z732 15)⟩,⟨Z1812,Z5299,Z1812,Z1812⟩,⟨(R u49 Z2524 49),Z5859,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,(R Z6724 u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,(R Z6905 u82 82),(R u1 Z36 1)⟩,⟨(R u86 Z1053 86),(R Z4809 u72 72),(R Z7752 u118 118),(R u86 Z1053 86)⟩,⟨Z2031,(R (R (R Z5542 u26 26) u90 90) u102 102),Z2031,Z2031⟩,⟨(R Z2779 u22 22),Z6132,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u15 Z315 15),Z3829,(R (R Z7048 u82 82) u108 108),(R u15 Z315 15)⟩,⟨Z1388,(R Z4893 u72 72),Z1388,Z1388⟩,⟨Z2155,Z5698,Z2155,Z2155⟩,⟨(R u127 Z3049 127),Z6346,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4228 u106 106),(R Z7250 u82 82),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5222 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2361,(R Z5795 u102 102),Z2361,Z2361⟩,⟨(R u63 Z3233 63),Z6614,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4574,Z7622,(R u79 Z754 79)⟩,⟨(R Z1843 u52 52),(R (R Z5428 u26 26) u90 90),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2541,(R (R Z5964 u68 68) u82 82),Z2541,Z2541⟩,⟨Z3392,(R (R Z6755 u68 68) u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,Z6972,(R u1 Z91 1)⟩,⟨Z1174,(R (R (R Z4825 u26 26) u72 72) u90 90),Z7778,Z1174⟩,⟨Z2047,(R (R (R Z5559 u26 26) u90 90) u106 106),Z2047,Z2047⟩,⟨(R u127 Z2852 127),(R Z6174 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z375,Z3873,Z7129,Z375⟩,⟨Z1427,(R Z5093 u102 102),Z1427,Z1427⟩,⟨Z2245,(R Z5723 u102 102),Z2245,Z2245⟩,⟨(R Z3097 u52 52),Z6494,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z688,(R (R Z4371 u26 26) u90 90),(R (R Z7278 u82 82) u108 108),Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5247,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2398 u102 102),(R Z5812 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3255 127),(R Z6648 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4652 u106 106),Z7653,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1918 u102 102),Z5468,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6008 u68 68),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3488,(R Z6818 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3726,(R Z6996 u108 108),(R Z167 u12 12)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z4858 u72 72),(R (R Z7810 u108 108) u118 118),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2083,(R (R Z5577 u26 26) u90 90),Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R (R Z6216 u82 82) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,(R Z4006 u72 72),(R Z7156 u118 118),Z459⟩,⟨Z1478,Z5136,Z1478,Z1478⟩,⟨Z2304,Z5748,Z2304,Z2304⟩,⟨(R u127 Z3162 127),Z6543,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z712,(R (R Z4409 u26 26) u90 90),(R Z7365 u108 108),Z712⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5277 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2478,Z5833,Z2478,Z2478⟩,⟨(R u63 Z3274 63),(R Z6687 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z941,Z4700,(R Z7681 u108 108),Z941⟩,⟨Z1936,Z5503,Z1936,Z1936⟩,⟨(R u116 Z2687 116),Z6038,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3553,(R Z6842 u68 68),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R (R (R Z6876 u68 68) u108 108) u118 118),(R u65 Z22 65)⟩,⟨(R u24 Z982 24),(R Z4778 u72 72),Z7737,(R u24 Z982 24)⟩,⟨Z2007,(R (R Z5530 u26 26) u90 90),Z2007,Z2007⟩,⟨(R u113 Z2739 113),Z6088,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z256,Z3764,(R Z7025 u118 118),Z256⟩,⟨Z1344,(R Z4881 u72 72),Z1344,Z1344⟩,⟨Z2142,(R Z5623 u102 102),Z2142,Z2142⟩,⟨(R (R Z3014 u90 90) u106 106),Z6279,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4156 u102 102),(R Z7227 u82 82),(R u79 Z555 79)⟩,⟨(R u86 Z1540 86),(R Z5177 u106 106),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2349,Z5775,Z2349,Z2349⟩,⟨Z3213,(R Z6583 u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z742 79),Z4540,Z7593,(R u79 Z742 79)⟩,⟨Z1817,Z5309,Z1817,Z1817⟩,⟨(R u113 Z2528 113),Z5865,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,(R (R Z6731 u68 68) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,(R (R Z6912 u82 82) u108 108),(R u1 Z40 1)⟩,⟨(R u86 Z1110 86),(R (R (R Z4813 u26 26) u72 72) u90 90),(R Z7757 u118 118),(R u86 Z1110 86)⟩,⟨Z2035,(R (R Z5547 u26 26) u90 90),Z2035,Z2035⟩,⟨(R u63 Z2815 63),Z6143,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3847,Z7111,(R u79 Z341 79)⟩,⟨Z1393,(R Z4898 u72 72),Z1393,Z1393⟩,⟨Z2205,(R Z5710 u106 106),Z2205,Z2205⟩,⟨(R u127 Z3057 127),(R Z6430 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4242,(R Z7256 u82 82),(R u15 Z634 15)⟩,⟨(R u24 Z1623 24),(R (R (R Z5226 u26 26) u90 90) u102 102),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2365,(R (R Z5799 u102 102) u106 106),Z2365,Z2365⟩,⟨(R u63 Z3238 63),(R Z6623 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4588,Z7633,(R u15 Z761 15)⟩,⟨(R u116 Z1850 116),(R Z5445 u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u49 Z2549 49),(R Z5982 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,(R Z6767 u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,Z6976,(R u65 Z127 65)⟩,⟨(R Z1180 u88 88),(R Z4836 u72 72),(R Z7787 u108 108),(R Z1180 u88 88)⟩,⟨Z2051,(R (R Z5563 u26 26) u90 90),Z2051,Z2051⟩,⟨(R u24 Z2874 24),(R Z6190 u82 82),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u1 Z424 1),Z3879,Z7133,(R u1 Z424 1)⟩,⟨Z1438,(R (R Z5104 u26 26) u90 90),Z1438,Z1438⟩,⟨Z2253,Z5730,Z2253,Z2253⟩,⟨(R u116 Z3108 116),Z6520,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z695,(R (R Z4378 u26 26) u90 90),(R (R Z7286 u82 82) u108 108),Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5261 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5818 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),Z6659,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4664 u106 106),(R Z7662 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R Z5473 u102 102),Z1923,Z1923⟩,⟨(R u113 Z2634 113),(R Z6014 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,(R (R Z6824 u68 68) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3733,Z7001,(R u1 Z206 1)⟩,⟨Z1247,(R Z4863 u72 72),Z7819,Z1247⟩,⟨Z2107,(R (R Z5581 u26 26) u90 90),Z2107,Z2107⟩,⟨(R u113 Z2955 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z4016 u72 72) u102 102),(R Z7161 u118 118),(R (R Z482 u12 12) u26 26)⟩,⟨Z1492,Z5146,Z1492,Z1492⟩,⟨Z2326,Z5752,Z2326,Z2326⟩,⟨(R u127 Z3166 127),(R Z6549 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z716,(R (R Z4413 u26 26) u90 90),Z7387,Z716⟩,⟨Z1770,(R Z5281 u102 102),Z1770,Z1770⟩,⟨(R Z2501 u108 108),(R Z5840 u106 106),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3294 127),(R Z6696 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z951,Z4712,Z7690,Z951⟩,⟨Z1940,(R (R Z5510 u26 26) u90 90),Z1940,Z1940⟩,⟨(R u116 Z2691 116),Z6055,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3578,(R Z6847 u68 68),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R Z6884 u82 82),(R u65 Z26 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4783 u72 72),Z7742,(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2016,(R (R Z5534 u26 26) u90 90),Z2016,Z2016⟩,⟨(R Z2750 u118 118),Z6098,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z271 u22 22),Z3810,(R Z7030 u108 108),(R Z271 u22 22)⟩,⟨Z1369,(R (R Z4885 u72 72) u106 106),Z1369,Z1369⟩,⟨Z2147,(R Z5654 u102 102),Z2147,Z2147⟩,⟨Z3018,Z6310,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z603 76),Z4173,(R (R Z7233 u82 82) u108 108),(R u76 Z603 76)⟩,⟨(R Z1549 u90 90),Z5186,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2353,Z5784,Z2353,Z2353⟩,⟨Z3222,(R Z6595 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z746 79),Z4552,Z7605,(R u79 Z746 79)⟩,⟨Z1822,(R (R Z5419 u26 26) u90 90),Z1822,Z1822⟩,⟨(R u113 Z2532 113),(R Z5935 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,(R Z6741 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,Z6923,(R u1 Z44 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R (R Z4817 u26 26) u72 72) u90 90) u102 102),(R Z7762 u108 108),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2039,(R (R (R Z5551 u26 26) u90 90) u102 102),Z2039,Z2039⟩,⟨(R u127 Z2834 127),(R Z6151 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z349 u72 72),Z3858,Z7120,(R Z349 u72 72)⟩,⟨Z1403,(R Z4902 u72 72),Z1403,Z1403⟩,⟨Z2235,Z5714,Z2235,Z2235⟩,⟨Z3068,Z6450,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z648 79),Z4328,(R Z7265 u82 82),(R u79 Z648 79)⟩,⟨Z1645,(R (R Z5230 u26 26) u90 90),Z1645,Z1645⟩,⟨Z2369,(R Z5804 u102 102),Z2369,Z2369⟩,⟨(R u63 Z3247 63),Z6631,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4606 u102 102),Z7643,(R u15 Z768 15)⟩,⟨Z1873,(R Z5455 u102 102),Z1873,Z1873⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z5992 u68 68),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3452,(R Z6775 u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3704,Z6981,(R Z139 u68 68)⟩,⟨(R u24 Z1189 24),(R Z4849 u72 72),Z7797,(R u24 Z1189 24)⟩,⟨Z2064,(R (R (R Z5567 u26 26) u90 90) u106 106),Z2064,Z2064⟩,⟨(R u116 Z2902 116),(R Z6202 u82 82),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u65 Z440 65),Z3885,Z7144,(R u65 Z440 65)⟩,⟨Z1447,(R (R (R Z5108 u26 26) u90 90) u106 106),Z1447,Z1447⟩,⟨(R Z2264 u12 12),(R Z5736 u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3124,Z6534,Z3124,Z3124⟩⟩,⟨⟨Z704,(R (R (R Z4388 u26 26) u90 90) u102 102),Z7347,Z704⟩,⟨Z1723,Z5267,Z1723,Z1723⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5823,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),Z6671,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z887 u22 22),Z4680,(R Z7668 u108 108),(R Z887 u22 22)⟩,⟨Z1928,Z5484,Z1928,Z1928⟩,⟨(R u116 Z2679 116),(R (R Z6023 u68 68) u118 118),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3506,(R Z6831 u68 68),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3741,Z7009,(R u65 Z225 65)⟩,⟨(R Z1260 u26 26),(R (R Z4868 u72 72) u102 102),(R Z7828 u118 118),(R Z1260 u26 26)⟩,⟨Z2125,(R (R Z5585 u26 26) u90 90),Z2125,Z2125⟩,⟨Z2965,(R Z6232 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z486 76),(R Z4028 u72 72),(R Z7166 u108 108),(R u76 Z486 76)⟩,⟨Z1499,(R Z5150 u106 106),Z1499,Z1499⟩,⟨Z2330,(R Z5756 u102 102),Z2330,Z2330⟩,⟨Z3187,Z6555,Z3187,Z3187⟩⟩,⟨⟨Z720,(R (R Z4419 u26 26) u90 90),Z7454,Z720⟩,⟨Z1788,(R Z5285 u106 106),Z1788,Z1788⟩,⟨(R Z2505 u108 108),(R Z5847 u106 106),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3298 127),(R Z6711 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z965,(R (R (R Z4754 u26 26) u72 72) u90 90),Z7698,Z965⟩,⟨Z1944,(R (R Z5515 u26 26) u90 90),Z1944,Z1944⟩,⟨(R u116 Z2695 116),Z6064,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3595,(R Z6856 u68 68),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36284 ok36284)
