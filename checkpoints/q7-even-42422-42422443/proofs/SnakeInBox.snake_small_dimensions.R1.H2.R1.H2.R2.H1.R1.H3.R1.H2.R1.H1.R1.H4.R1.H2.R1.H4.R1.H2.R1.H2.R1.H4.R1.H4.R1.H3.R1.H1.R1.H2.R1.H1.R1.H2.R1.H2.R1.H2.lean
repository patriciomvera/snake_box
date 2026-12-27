import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s25003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150620980841263448104) (lf 57349) (lf 57349)) (node (lf 26941055131685) (lf 1071938082557263892) (lf 26941055131685) (lf 26941055131685)) (lf 139103322218653) (lf 3383707)) (node (node (lf 10403094675) (lf 16577200160) (lf 10403094675) (lf 10403094675)) (node (lf 417811) (lf 120957017227296) (lf 417811) (lf 417811)) (lf 130307766132901) (lf 3342663)) (node (node (lf 51129505521691) (lf 8707628889501600137224) (lf 51129505521691) (lf 51129505521691)) (node (lf 8388976669) (lf 1062942977796210730) (lf 8388976669) (lf 8388976669)) (lf 16175194343) (lf 92369580261406)) (node (node (lf 11476983971) (lf 96766553096206) (lf 11476983971) (lf 11476983971)) (node (lf 1958111) (lf 140753058660456) (lf 1958111) (lf 1958111)) (lf 974951) (lf 6641530511643681980440))) (node (node (node (lf 2483101701) (lf 8855301942174068244526) (lf 2483101701) (lf 2483101701)) (node (lf 11879686309) (lf 7305649328194964455450) (lf 11879686309) (lf 11879686309)) (lf 53332690051161) (lf 3277077)) (node (node (lf 7822122132367603810436) (lf 15570722920) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564857) (lf 7305676355290286866468) (lf 1564857) (lf 1564857)) (lf 9076843046387410583718) (lf 3277151)) (node (node (lf 14832345237) (lf 140746616209416) (lf 14832345237) (lf 14832345237)) (node (lf 1581121) (lf 130853695766576) (lf 1581121) (lf 1581121)) (lf 62129722695729) (lf 102266124582956)) (node (node (lf 6641602578041397330052) (lf 999877188910710798) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 990910679573217428) (lf 9445777909713082318918) (lf 990910679573217428) (lf 990910679573217428)) (lf 2072701) (lf 9150593950447406153752))) (node (node (node (lf 13355786375) (lf 9372026958916594040896) (lf 13355786375) (lf 13355786375)) (node (lf 105015240155279) (lf 127553684439066) (lf 105015240155279) (lf 105015240155279)) (lf 53332287299617) (lf 3227941)) (node (node (lf 48930482233353) (lf 7305550239107557474312) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120705081) (lf 129753378816036) (lf 8120705081) (lf 8120705081)) (lf 128108608659625) (lf 3482023)) (node (node (lf 7010483411371519295630) (lf 8781713103371979554824) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 56629748359175) (lf 13288210502) (lf 56629748359175) (lf 56629748359175)) (lf 141303419314353) (lf 105565599039546)) (node (node (lf 31338833158153) (lf 8191093040436098662420) (lf 31338833158153) (lf 31338833158153)) (node (lf 1777753) (lf 1153052355081388112) (lf 1777753) (lf 1777753)) (lf 2089087) (lf 8855247889082935050268))) (node (node (node (lf 11544002692) (lf 891811141637423112) (lf 11544002692) (lf 11544002692)) (node (lf 11216124835161333661736) (lf 6493992592248802672672) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 6913040483) (lf 3309873)) (node (node (lf 7969822190145161576584) (lf 8559982879317617229832) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004372998078634) (lf 108863060230186) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 139104396091621) (lf 109961363914776)) (node (node (lf 106113677893785) (lf 720654011073822734) (lf 106113677893785) (lf 106113677893785)) (node (lf 57730333745161) (lf 122060286967896) (lf 57730333745161) (lf 57730333745161)) (lf 1859763) (lf 117661971955796)) (node (node (lf 8560081976655523119240) (lf 108861583835156) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 119311441764505) (lf 116061638510497148122693696) (lf 8265096195010743402526)))) (node (node (node (node (lf 286727) (lf 8412526040109193527340) (lf 286727) (lf 286727)) (node (lf 59926403964965) (lf 8707854076080038838292) (lf 59926403964965) (lf 59926403964965)) (lf 138553499295900) (lf 3260681)) (node (node (lf 7748434236364146507923) (lf 135801095192618) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 130852622024736) (lf 1466515) (lf 1466515)) (lf 1062977070778040484) (lf 3260753)) (node (node (lf 2214830101) (lf 792708306576998408) (lf 2214830101) (lf 2214830101)) (node (lf 11658900736126092673052) (lf 9445705836725881471018) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 1974385) (lf 131951999451166)) (node (node (lf 55528894308389) (lf 9530114062) (lf 55528894308389) (lf 55528894308389)) (node (lf 1513271053890756680) (lf 972886377069412422) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2023655) (lf 7822194189957278826520))) (node (node (node (lf 11074084997) (lf 9298023803242437673012) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907620) (lf 93468823470106) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 53332690018385) (lf 3244315)) (node (node (lf 7822230220957885309060) (lf 16577822828) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564851) (lf 96768029491236) (lf 1564851) (lf 1564851)) (lf 62129454243941) (lf 3375461)) (node (node (lf 52229017165851) (lf 972852292208951304) (lf 52229017165851) (lf 52229017165851)) (node (lf 8657575969) (lf 8191246178216592326704) (lf 8657575969) (lf 8657575969)) (lf 70926084153425) (lf 131952938975276)) (node (node (lf 8412526040113556504708) (lf 6051225691885624573972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48934106587207) (lf 1062968266563715152) (lf 48934106587207) (lf 48934106587207)) (lf 141304224768237) (lf 8855193845887406506012))) (node (node (node (lf 9740061028098481635332) (lf 8486529204579442917448) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8781442908838841073806) (lf 891797393983979546) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 123710025212065) (lf 3408169)) (node (node (lf 119307280507017) (lf 8781289765007005958152) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416622745) (lf 8191246171619522560036) (lf 12416622745) (lf 12416622745)) (lf 132506789388489) (lf 3408249)) (node (node (lf 8191210140627843072142) (lf 7305577264003856629774) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1468229559387742214) (lf 127556637229126) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1153054011597586608) (lf 125357211287616)) (node (node (lf 92919941079177) (lf 7305676346494193844244) (lf 92919941079177) (lf 92919941079177)) (node (lf 66526963769431) (lf 9445732885811436437596) (lf 66526963769431) (lf 66526963769431)) (lf 141304358985951) (lf 8855446047466539712540))) (node (node (node (lf 11544002692) (lf 16577052686) (lf 11544002692) (lf 11544002692)) (node (lf 132503030849705) (lf 6494019613846566944800) (lf 132503030849705) (lf 132503030849705)) (lf 126459139874978) (lf 3473719)) (node (node (lf 1270046982769180699) (lf 7305631303900850290696) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4362559533) (lf 122057199960106) (lf 4362559533) (lf 4362559533)) (lf 138554573168868) (lf 94568469331996)) (node (node (lf 1008894837821505688) (lf 9445453619753585475598) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 128107668906121) (lf 140751984918616) (lf 128107668906121) (lf 128107668906121)) (lf 8121131093) (lf 126458870415456)) (node (node (lf 10994520702001000833058) (lf 122055723565076) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 123709622493337) (lf 141304224555201) (lf 7379508369780556333096)))) (node (node (node (node (lf 1204357) (lf 8412616112101741101100) (lf 1204357) (lf 1204357)) (node (lf 7315267629) (lf 9445732846229017837588) (lf 7315267629) (lf 7315267629)) (lf 53332690001951) (lf 3211535)) (node (node (lf 83418980732527781374738436) (lf 13289021510) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557072917) (lf 999887084515360800) (lf 3557072917) (lf 3557072917)) (lf 1892455) (lf 3490135)) (node (node (lf 10805813403) (lf 108860778528776) (lf 10805813403) (lf 10805813403)) (node (lf 12953575583) (lf 9445804915917683802154) (lf 12953575583) (lf 12953575583)) (lf 62129856946225) (lf 102265856147496)) (node (node (lf 88255274414891845003001860) (lf 127552879132686) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430134419) (lf 1062958370958999622) (lf 14430134419) (lf 14430134419)) (lf 141303956185305) (lf 7896107267041817853976))) (node (node (node (lf 1105927) (lf 8855473082258443518004) (lf 1105927) (lf 1105927)) (node (lf 34637904994319) (lf 96767358402586) (lf 34637904994319) (lf 34637904994319)) (lf 53332689952801) (lf 3178785)) (node (node (lf 10671546515) (lf 122057803939920) (lf 10671546515) (lf 10671546515)) (node (lf 1564823) (lf 8191147092427720228900) (lf 1564823) (lf 1564823)) (lf 66527500755017) (lf 3195245)) (node (node (lf 105014166282395) (lf 1062924286098538504) (lf 105014166282395) (lf 105014166282395)) (node (lf 141300197744817) (lf 1044931877553176624) (lf 141300197744817) (lf 141300197744817)) (lf 141303419363565) (lf 123156980039726)) (node (node (lf 11342766215) (lf 6493974571253223391252) (lf 11342766215) (lf 11342766215)) (node (lf 122610110882003) (lf 1153042459476590672) (lf 122610110882003) (lf 122610110882003)) (lf 141304224719069) (lf 9297933718055750565916))) (node (node (node (lf 9740205152083657170950) (lf 9150593984532266614870) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 35737416622121) (lf 990876586591518746) (lf 35737416622121) (lf 35737416622121)) (lf 123709890961569) (lf 3244331)) (node (node (lf 119307280490633) (lf 8117233999950018412552) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416524441) (lf 1062939679261327396) (lf 12416524441) (lf 12416524441)) (lf 136905372803241) (lf 3416479)) (node (node (lf 35736342749209) (lf 6272586617472006963214) (lf 35736342749209) (lf 35736342749209)) (node (lf 57729796874311) (lf 14496235600) (lf 57729796874311) (lf 57729796874311)) (lf 2007267) (lf 116561655005256)) (node (node (lf 128104984289445) (lf 9445498659048394145812) (lf 128104984289445) (lf 128104984289445)) (lf 66526426882073) (lf 9445881521099734106302) (lf 7084324430306089467934))) (node (node (node (lf 148437157003279) (lf 135799618797588) (lf 148437157003279) (lf 148437157003279)) (node (lf 132504104607917) (lf 96767761055776) (lf 132504104607917) (lf 132504104607917)) (lf 64328745918501) (lf 3277117)) (node (node (lf 837756402579759250) (lf 90169080578056) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8389091373) (lf 140748897910826) (lf 8389091373) (lf 8389091373)) (lf 1135039063399366828) (lf 105563585773596)) (node (node (lf 1008911880453062808) (lf 7305649321597894688782) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1044953874296258696) (lf 130856648556636) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16712114357) (lf 126459138850916)) (node (node (lf 1342104577880973346) (lf 140747421515796) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 136904298930329) (lf 9482770504547611443392) (lf 8412616109902717845544)))) (node (node (node (node (lf 1335443) (lf 9371954890327439704108) (lf 1335443) (lf 1335443)) (node (lf 130304007577771) (lf 9445804903823055896596) (lf 130304007577771) (lf 130304007577771)) (lf 1576329145255452702) (lf 3326223)) (node (node (lf 99516339658901) (lf 2023504) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 8191327234213792120864) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 108203214782563847118798886) (lf 3195229)) (node (node (lf 14832345243) (lf 122054918258696) (lf 14832345243) (lf 14832345243)) (node (lf 17114325179) (lf 120958090969136) (lf 17114325179) (lf 17114325179)) (lf 70926084202577) (lf 131952670539816)) (node (node (lf 99517413499043) (lf 891790796914212878) (lf 99517413499043) (lf 99517413499043)) (node (lf 121510599237843) (lf 8560280150977884684358) (lf 121510599237843) (lf 121510599237843)) (lf 8523849851) (lf 9150485864056349065240))) (node (node (node (lf 4764917767) (lf 8265096213702441074752) (lf 4764917767) (lf 4764917767)) (node (lf 97318524510375) (lf 10335420442) (lf 97318524510375) (lf 97318524510375)) (lf 53332555800609) (lf 3293473)) (node (node (lf 1253401) (lf 5682236760618164142088) (lf 1253401) (lf 1253401)) (node (lf 2023575) (lf 118758262374436) (lf 2023575) (lf 2023575)) (lf 66527500738633) (lf 3244399)) (node (node (lf 105014166282383) (lf 8560280116893024223240) (lf 105014166282383) (lf 105014166282383)) (node (lf 1153027619828400288) (lf 8560289146082511536176) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 141303419363505) (lf 109963242962996)) (node (node (lf 22542605918217) (lf 8707583860102396117012) (lf 22542605918217) (lf 22542605918217)) (node (lf 9076798002144061571222) (lf 1153043558988234832) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153060609606975708) (lf 7084360458003596869660))) (node (node (node (lf 900812293645844612) (lf 806232303356608520) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11215908654132681343016) (lf 1153006175592775706) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1013431976714764448) (lf 3178801)) (node (node (lf 6789122479188201341064) (lf 6493947543058389352456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8254873643) (lf 96768432144426) (lf 8254873643) (lf 8254873643)) (lf 9150666052579047833768) (lf 85772107743256)) (node (node (lf 10625756967207516225560) (lf 8707556835206096961550) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 57729259986953) (lf 15838576720) (lf 57729259986953) (lf 57729259986953)) (lf 2056419) (lf 131954818023496)) (node (node (lf 128104984289417) (lf 7969786154746709934100) (lf 128104984289417) (lf 128104984289417)) (lf 66526963769369) (lf 2105473) (lf 7379535385880762466334))) (node (node (node (lf 1543675923) (lf 98416626106394) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564880044) (lf 8781442900588476366880) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 130307766132963) (lf 3547567)) (node (node (lf 102265185853586) (lf 8781388844198808289288) (lf 102265185853586) (lf 102265185853586)) (node (lf 8389140525) (lf 8560181056392919564330) (lf 8389140525) (lf 8389140525)) (lf 69826438291503) (lf 126454307012636)) (node (node (lf 6644080675) (lf 9445471634152094990350) (lf 6644080675) (lf 6644080675)) (node (lf 893021) (lf 130856782774366) (lf 893021) (lf 893021)) (lf 16443547829) (lf 138555109113976)) (node (node (lf 102266259734699) (lf 972858889278717972) (lf 102266259734699) (lf 102266259734699)) (lf 9150593986187708924056) (lf 3219847) (lf 9298059825442386935848))))) (node (node (node (node (node (lf 155653) (lf 7084360466799689891884) (lf 155653) (lf 155653)) (node (lf 3288703019) (lf 1153002877057892372) (lf 3288703019) (lf 3288703019)) (lf 139103053717661) (lf 3178761)) (node (node (lf 14161191059) (lf 12013830180) (lf 14161191059) (lf 14161191059)) (node (lf 1482931) (lf 122056528871456) (lf 1482931) (lf 1482931)) (lf 134705812644005) (lf 3178833)) (node (node (lf 1946378261) (lf 8781415865796572561416) (lf 1946378261) (lf 1946378261)) (node (lf 11658630516849915559964) (lf 1071950177185169450) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 17114718439) (lf 94568603549726)) (node (node (lf 15235113123) (lf 7305703364793423233038) (lf 15235113123) (lf 15235113123)) (node (lf 1826959) (lf 130857722298476) (lf 1826959) (lf 1826959)) (lf 974935) (lf 7379400274593406222360))) (node (node (node (lf 2483200005) (lf 8855337970971087274030) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577765) (lf 738675006653104154) (lf 130304007577765) (lf 130304007577765)) (lf 53332690051153) (lf 3293461)) (node (node (lf 7822230220957885309074) (lf 15838576691) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515687) (lf 765702101975515172) (lf 1515687) (lf 1515687)) (lf 9076870068535266164902) (lf 3318163)) (node (node (lf 990879889489084564) (lf 891787498379329544) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738356162593) (lf 140749300564016) (lf 35738356162593) (lf 35738356162593)) (lf 70926084186193) (lf 105564659515436)) (node (node (lf 8412526040113757855906) (lf 1044913185855504398) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1098997070630109332) (lf 990910671452045392) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 8658067565) (lf 7084261378811794538524))) (node (node (node (lf 10134610055) (lf 8265105225299742343240) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971407) (lf 129752707727386) (lf 131403384971407) (lf 131403384971407)) (lf 70925010214945) (lf 3260709)) (node (node (lf 84122774184073) (lf 639585919246123016) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639529) (lf 130852890460196) (lf 8120639529) (lf 8120639529)) (lf 132506789404873) (lf 3391859)) (node (node (lf 8191075032088930599054) (lf 5903624714399380570126) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1468229559387750471) (lf 118760544075846) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 1085498367919587504) (lf 131953878499386)) (node (node (lf 57727112224777) (lf 8707601874500905631764) (lf 57727112224777) (lf 57727112224777)) (node (lf 66526426882133) (lf 8191345279398627213400) (lf 66526426882133) (lf 66526426882133)) (lf 70927023726687) (lf 8855301932278463594524))) (node (node (node (lf 1278084) (lf 135798813491208) (lf 1278084) (lf 1278084)) (node (lf 97318524526761) (lf 90170691190816) (lf 97318524526761) (lf 97318524526761)) (lf 15504023779) (lf 3326257)) (node (node (lf 7969822190145161560200) (lf 8707556831907562078216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1126004372998078618) (lf 11409162282) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 132507057823917) (lf 125354526933016)) (node (node (lf 123705863938201) (lf 8191075022739054264334) (lf 123705863938201) (lf 123705863938201)) (node (lf 128107668906183) (lf 127557845188696) (lf 128107668906183) (lf 128107668906183)) (lf 1728691) (lf 123159664394326)) (node (node (lf 8560118005452542083208) (lf 9932767252) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 123709622509769) (lf 141304358904033) (lf 6641602578033813061672)))) (node (node (node (node (lf 286739) (lf 8855247897879028072492) (lf 286739) (lf 286739)) (node (lf 7315234859) (lf 8781641052375011262484) (lf 7315234859) (lf 7315234859)) (lf 138553297895580) (lf 3293449)) (node (node (lf 1220629) (lf 12013928496) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 140748226822176) (lf 1482805) (lf 1482805)) (lf 1099005867797004452) (lf 3293521)) (node (node (lf 51129505521685) (lf 8117360100739585015816) (lf 51129505521685) (lf 51129505521685)) (node (lf 8523341855) (lf 8707863095373921501226) (lf 8523341855) (lf 8523341855)) (lf 62129856946281) (lf 94569274638376)) (node (node (lf 88253503491431971867082756) (lf 118756785979406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5839167571) (lf 990900775847329862) (lf 5839167571) (lf 5839167571)) (lf 2023639) (lf 8855211858086892765208))) (node (node (node (lf 1220741) (lf 8855337974269622157364) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 7305676349792728727578) (lf 1433647) (lf 1433647)) (lf 70925010329689) (lf 3277083)) (node (node (lf 5838725143) (lf 16577839214) (lf 5838725143) (lf 5838725143)) (node (lf 1466535) (lf 7305703376888051138596) (lf 1466535) (lf 1466535)) (lf 66527500755045) (lf 3391845)) (node (node (lf 52229017165839) (lf 990866690986868744) (lf 52229017165839) (lf 52229017165839)) (node (lf 35737953509409) (lf 8560181059691454447664) (lf 35737953509409) (lf 35737953509409)) (lf 62129454063665) (lf 98967723868206)) (node (node (lf 8412526040113757855876) (lf 84672327663636) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 52232775721031) (lf 1071975465952673872) (lf 52232775721031) (lf 52232775721031)) (lf 141304224768221) (lf 6641602571436743295004))) (node (node (node (lf 9740205143286557491204) (lf 9150611991234194735176) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781505959783715651726) (lf 8191246166121964421146) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 141302345490649) (lf 3457321)) (node (node (lf 88520954912905) (lf 9445372551661757775880) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622837) (lf 972867685371740196) (lf 16711622837) (lf 16711622837)) (lf 132506789388457) (lf 3473785)) (node (node (lf 8191210140077751713934) (lf 666610815545278478) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035945575462789254) (lf 129755660517446) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 111830139851395718072385586) (lf 131954281152576)) (node (node (lf 97318121824393) (lf 765693305882492948) (lf 97318121824393) (lf 97318121824393)) (node (lf 53332287348761) (lf 9445804944504986124382) (lf 53332287348761) (lf 53332287348761)) (lf 141304358887647) (lf 9372026939125384740892))) (node (node (node (lf 1171471) (lf 12013699092) (lf 1171471) (lf 1171471)) (node (lf 132504104607919) (lf 93469226123296) (lf 132504104607919) (lf 132504104607919)) (lf 1876069) (lf 3522871)) (node (node (lf 1270046982634954770) (lf 720650712538939400) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 4362559517) (lf 127554758180906) (lf 4362559517) (lf 4362559517)) (lf 131957302001836) (lf 95667980976156)) (node (node (lf 8265006124671624773784) (lf 6272631653468280750094) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127557845983430) (lf 122060555403356) (lf 127557845983430) (lf 127557845983430)) (lf 8121131061) (lf 131956428636256)) (node (node (lf 1342097980676988962) (lf 127553281785876) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 119311307448473) (lf 141303419248833) (lf 7379535391378320605224)))) (node (node (node (node (lf 1335429) (lf 8486403088396713525292) (lf 1335429) (lf 1335429)) (node (lf 7315234853) (lf 8707908119275567382548) (lf 7315234853) (lf 7315234853)) (lf 69825498701855) (lf 3244303)) (node (node (lf 83418980840616371656237074) (lf 655411) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 828761849185206420) (lf 1044923081460154400) (lf 828761849185206420) (lf 828761849185206420)) (lf 61029942616135) (lf 3539287)) (node (node (lf 121506840682651) (lf 9127460872) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114341567) (lf 108863462883376) (lf 17114341567) (lf 17114341567)) (lf 70926084202601) (lf 105564391079976)) (node (node (lf 88255274414894044026257412) (lf 129751902421006) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117661972979858) (lf 8191327255104513048646) (lf 117661972979858) (lf 117661972979858)) (lf 9445854497302812360920) (lf 8265042148516679974936))) (node (node (node (lf 1006706695) (lf 8855301948771138011194) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060943) (lf 7305703371390492999706) (lf 61026184060943) (lf 61026184060943)) (lf 70925010329633) (lf 3211553)) (node (node (lf 14429642899) (lf 1071977669606621276) (lf 14429642899) (lf 14429642899)) (node (lf 2023615) (lf 8781442902787499622436) (lf 2023615) (lf 2023615)) (lf 66527500754985) (lf 3342701)) (node (node (lf 122606352326811) (lf 1071931485487497224) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197630113) (lf 1062946276331094064) (lf 141300197630113) (lf 141300197630113)) (lf 132507192107185) (lf 131953073193006)) (node (node (lf 15503532199) (lf 87970862596116) (lf 15503532199) (lf 15503532199)) (node (lf 119311441748167) (lf 1044957166320730192) (lf 119311441748167) (lf 119311441748167)) (lf 141304224653533) (lf 6862972507520915324956))) (node (node (node (lf 9740205152083657170948) (lf 9372026976508780085344) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 62125695688745) (lf 999883785980477466) (lf 62125695688745) (lf 62125695688745)) (lf 141302345474209) (lf 3260715)) (node (node (lf 101715631349897) (lf 8559955857719852957704) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622809) (lf 1153011673150914596) (lf 16711622809) (lf 16711622809)) (lf 132506789159081) (lf 3506559)) (node (node (lf 10625612834976808796184) (lf 84671925010446) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 44535120453641) (lf 14764703824) (lf 44535120453641) (lf 44535120453641)) (lf 2007251) (lf 123158724870216)) (node (node (lf 128104447385737) (lf 96766955749396) (lf 128104447385737) (lf 128104447385737)) (lf 53332287332425) (lf 9445881521099733975230) (lf 6862999530218191224862))) (node (node (node (lf 1215997190170861574) (lf 1071955127537877012) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 132504104607913) (lf 792721500716531744) (lf 132504104607913) (lf 132504104607913)) (lf 13134604257418583777378) (lf 3309885)) (node (node (lf 86871888846994) (lf 738665111048454152) (lf 86871888846994) (lf 86871888846994)) (node (lf 4362510381) (lf 891806190077001770) (lf 4362510381) (lf 4362510381)) (lf 1957999) (lf 109961632350236)) (node (node (lf 1335331) (lf 738668409583337486) (lf 1335331) (lf 1335331)) (node (lf 127557845983368) (lf 140752253354076) (lf 127557845983368) (lf 127557845983368)) (lf 16980549861) (lf 136354743648356)) (node (node (lf 102816082665643) (lf 891794095449096212) (lf 102816082665643) (lf 102816082665643)) (lf 9150593986187843240136) (lf 9482761497348356702400) (lf 8486403086197690269736)))) (node (node (node (node (lf 89070240841860) (lf 8486529189186280128556) (lf 89070240841860) (lf 89070240841860)) (node (lf 11611234469) (lf 87971265249306) (lf 11611234469) (lf 11611234469)) (lf 140202833862815) (lf 3178773)) (node (node (lf 117110136316053) (lf 14765416540) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098977826827436180) (lf 8707836068278599090208) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 131407277777123) (lf 3244381)) (node (node (lf 10805813397) (lf 127552476479496) (lf 10805813397) (lf 10805813397)) (node (lf 12819226783) (lf 122057602613296) (lf 12819226783) (lf 12819226783)) (lf 70926084202545) (lf 136350717116456)) (node (node (lf 99517413531813) (lf 7969885230639977381902) (lf 99517413531813) (lf 99517413531813)) (node (lf 119311307530389) (lf 8707854103567829532742) (lf 119311307530389) (lf 119311307530389)) (lf 17114833147) (lf 8265096191712208519192))) (node (node (node (lf 9597689991) (lf 8855446067257749012544) (lf 9597689991) (lf 9597689991)) (node (lf 97318524510351) (lf 118757591285786) (lf 97318524510351) (lf 97318524510351)) (lf 53332555735073) (lf 3326241)) (node (node (lf 18143619751945) (lf 6272532570977943535624) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361316282518) (lf 120957285662756) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 66527500738601) (lf 3285391)) (node (node (lf 122608365609119) (lf 8707863076682223829000) (lf 122608365609119) (lf 122608365609119)) (node (lf 1630279) (lf 8781650074967428808752) (lf 1630279) (lf 1630279)) (lf 141303419347177) (lf 123157382692916)) (node (node (lf 31339370061861) (lf 8781370836397368541204) (lf 31339370061861) (lf 31339370061861)) (node (lf 9076770979996205891734) (lf 1062977062656868432) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1153060609606910172) (lf 7379508363183486566428))) (node (node (node (lf 7379454317793297612932) (lf 806234502379896840) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11216124826914795126824) (lf 8117540254620284813338) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1153045214564941984) (lf 3211569)) (node (node (lf 7969714099905612644488) (lf 84671522357256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911211163) (lf 7305703380186586021930) (lf 105015911211163) (lf 105015911211163)) (lf 9150666052578913616040) (lf 86871619387416)) (node (node (lf 10625756967207516209176) (lf 6272613639069771235342) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 57730333810761) (lf 15972810832) (lf 57730333810761) (lf 57730333810761)) (lf 2056403) (lf 136352864600136)) (node (node (lf 128105521160329) (lf 8191147083631627206676) (lf 128105521160329) (lf 128105521160329)) (lf 66526426767385) (lf 70927023743041) (lf 8265006123018195828766))) (node (node (node (lf 1812111379) (lf 1071955127940530202) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564880040) (lf 108862389141536) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 128108474425509) (lf 3162439)) (node (node (lf 1286173) (lf 93467615510536) (lf 1286173) (lf 1286173)) (node (lf 3557138461) (lf 972870983906623530) (lf 3557138461) (lf 3557138461)) (lf 1648386740367253606) (lf 131951865233436)) (node (node (lf 11208532131) (lf 93468018163726) (lf 11208532131) (lf 11208532131)) (node (lf 1827015) (lf 140752387571806) (lf 1827015) (lf 1827015)) (lf 16443416757) (lf 139654620758136)) (node (node (lf 102266125508770) (lf 990873288056635412) (lf 102266125508770) (lf 102266125508770)) (lf 1810525) (lf 3227907) (lf 8486529186987256873000))))) (node (node (node (node (node (lf 286725) (lf 7379508371979579588652) (lf 286725) (lf 286725)) (node (lf 59926672416811) (lf 8117540251321749930004) (lf 59926672416811) (lf 59926672416811)) (lf 138553499295956) (lf 3211529)) (node (node (lf 10403111059) (lf 135800692539428) (lf 10403111059) (lf 10403111059)) (node (lf 1532083) (lf 127554087092256) (lf 1532083) (lf 1532083)) (lf 134706081079461) (lf 3211601)) (node (node (lf 51129237069845) (lf 9445498652451324379144) (lf 51129237069845) (lf 51129237069845)) (node (lf 11658900736126495391788) (lf 1153014971685797930) (lf 11658900736126495391788) (lf 11658900736126495391788)) (lf 16040911023) (lf 95668115193886)) (node (node (lf 1351717) (lf 792711605111881742) (lf 1351717) (lf 1351717)) (node (lf 1958031) (lf 140753327095916) (lf 1958031) (lf 1958031)) (lf 2040055) (lf 6641602569237720039448))) (node (node (node (lf 1122437) (lf 8265006135112823734324) (lf 1122437) (lf 1122437)) (node (lf 15906250925) (lf 8707601877799440515098) (lf 15906250925) (lf 15906250925)) (lf 70925010329693) (lf 3162395)) (node (node (lf 7822230218758660702340) (lf 15839158380) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515671) (lf 8707628904894762926116) (lf 1515671) (lf 1515671)) (lf 9076870067985174806694) (lf 3342687)) (node (node (lf 1302559) (lf 7969885227341442498568) (lf 1302559) (lf 1302559)) (node (lf 4362477601) (lf 891809488611885104) (lf 4362477601) (lf 4362477601)) (lf 70926084186161) (lf 109962706092076)) (node (node (lf 8412490009117514285188) (lf 8560262105793049591822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1098999269854716052) (lf 999917870841004112) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 8658067549) (lf 8855148809891132719132))) (node (node (node (lf 1122313) (lf 9150548940839411433544) (lf 1122313) (lf 1122313)) (node (lf 7010555477762724118670) (lf 130852219371546) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 123710025212121) (lf 3309861)) (node (node (lf 88520954929289) (lf 8559928836122088685576) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526453) (lf 140748495257636) (lf 12953526453) (lf 12953526453)) (lf 132506789404841) (lf 3252619)) (node (node (lf 8191210140627843104918) (lf 6051198666989325418510) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1468220762355195910) (lf 120959567364166) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1153054011731837104) (lf 109964048269376)) (node (node (lf 57727649128457) (lf 9445471637450629873684) (lf 57727649128457) (lf 57727649128457)) (node (lf 48934106603545) (lf 8560289168072744091736) (lf 48934106603545) (lf 48934106603545)) (lf 115457138711704186634616894) (lf 8265042150715703230492))) (node (node (node (lf 1409156) (lf 1071955126732570632) (lf 1409156) (lf 1409156)) (node (lf 132503030849709) (lf 738678305187987488) (lf 132503030849709) (lf 132503030849709)) (lf 15369789603) (lf 3359031)) (node (node (lf 10404224882845128286226) (lf 8781343808202534502408) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126002723126591642) (lf 118758665027626) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 139104396091565) (lf 86871887822876)) (node (node (lf 123708011454621) (lf 8560009904213916385294) (lf 123708011454621) (lf 123708011454621)) (node (lf 119310502125705) (lf 129756868477016) (lf 119310502125705) (lf 119310502125705)) (lf 9224480056518695862450) (lf 131955757547606)) (node (node (lf 8560118009301034107016) (lf 118757188632596) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 123709622493385) (lf 141304224686305) (lf 7379472340983537303592)))) (node (node (node (node (lf 1161947396767268868) (lf 8265006130714777223212) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 3288703013) (lf 8707863083279293595668) (lf 3288703013) (lf 3288703013)) (lf 1135030266232471708) (lf 3326217)) (node (node (lf 29138736029715) (lf 16577331248) (lf 29138736029715) (lf 29138736029715)) (node (lf 3825639461) (lf 891800692518862880) (lf 3825639461) (lf 3825639461)) (lf 1099008066820260004) (lf 3342673)) (node (node (lf 6241394717) (lf 8191147077034557440008) (lf 6241394717) (lf 6241394717)) (node (lf 12953575611) (lf 8781713122063677227050) (lf 12953575611) (lf 12953575611)) (lf 70926084202605) (lf 95668786282536)) (node (node (lf 88255274414894044227608610) (lf 120955809267726) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14430150867) (lf 999907975236288582) (lf 14430150867) (lf 14430150867)) (lf 113643749955258445950943288) (lf 7379508360984463310872))) (node (node (node (lf 1351813) (lf 8855446060660679245876) (lf 1351813) (lf 1351813)) (node (lf 26941189349391) (lf 765696604417376282) (lf 26941189349391) (lf 26941189349391)) (lf 53332690018337) (lf 3293467)) (node (node (lf 10671562903) (lf 990900781685899334) (lf 10671562903) (lf 10671562903)) (node (lf 1466519) (lf 792723699739787300) (lf 1466519) (lf 1466519)) (lf 57731273498697) (lf 3457381)) (node (node (lf 52228882915343) (lf 999873890375827464) (lf 52228882915343) (lf 52228882915343)) (node (lf 70922862469153) (lf 972874282441506864) (lf 70922862469153) (lf 70922862469153)) (lf 70926083956785) (lf 105564793733166)) (node (node (lf 11342766243) (lf 693635711844433940) (lf 11342766243) (lf 11342766243)) (node (lf 48934106488855) (lf 999920069864292432) (lf 48934106488855) (lf 48934106488855)) (lf 139105067180253) (lf 7084324429206577840156))) (node (node (node (lf 9740205152082650513412) (lf 8855473093253559795784) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8781505959783715618958) (lf 8560181047596826542106) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 123710025179297) (lf 3162411)) (node (node (lf 119307817394325) (lf 81372987424776) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953526441) (lf 990882084149657636) (lf 12953526441) (lf 12953526441)) (lf 128108474212521) (lf 3187075)) (node (node (lf 1318945) (lf 8707529813608332689422) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 130855172161606) (lf 1646665) (lf 1646665)) (lf 2023669) (lf 136352327729216)) (node (node (lf 128104984289447) (lf 8191120062033862934548) (lf 128104984289447) (lf 128104984289447)) (node (lf 66526426882121) (lf 8781713156148537688168) (lf 66526426882121) (lf 66526426882121)) (lf 141304358756543) (lf 6641602572536254922782))) (node (node (node (lf 148436083138566) (lf 891811142442729492) (lf 148436083138566) (lf 148436083138566)) (node (lf 106114751766697) (lf 765699902952259616) (lf 106114751766697) (lf 106114751766697)) (lf 59930162520101) (lf 3178813)) (node (node (lf 1270046982769172498) (lf 8781370829800298774536) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 3959857181) (lf 129753781469226) (lf 3959857181) (lf 3959857181)) (lf 138554573168812) (lf 98966515908636)) (node (node (lf 1008911880453079196) (lf 6493992582353198022670) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 118760746303624) (lf 127558113624156) (lf 118760746303624) (lf 118760746303624)) (lf 7852564565) (lf 136354475212896)) (node (node (lf 1342104577880981547) (lf 129752305074196) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 136903762026649) (lf 9482770506747171700960) (lf 7379562412976084877352)))) (node (node (node (node (lf 1204359) (lf 8855446056262632734764) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 8781713109969049321492) (lf 97318390292645) (lf 97318390292645)) (lf 69825364418591) (lf 3260687)) (node (node (lf 83418980840616371454885892) (lf 1466448) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1098979476296319140) (lf 1071944679627030560) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 61029808365639) (lf 3227993)) (node (node (lf 10537361557) (lf 118756383326216) (lf 10537361557) (lf 10537361557)) (node (lf 12819325103) (lf 11811815472) (lf 12819325103) (lf 12819325103)) (lf 62129856913489) (lf 109962437656616)) (node (node (lf 88255274414894044227608580) (lf 130851414065166) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1744981) (lf 8560262136579375169606) (lf 1744981) (lf 1744981)) (lf 9445854497302812360888) (lf 8412616101106624823320))) (node (node (node (lf 4764803079) (lf 7822320309438543102010) (lf 4764803079) (lf 4764803079)) (node (lf 61027123585067) (lf 792718202181648410) (lf 61027123585067) (lf 61027123585067)) (lf 53332555800657) (lf 3244321)) (node (node (lf 10671546503) (lf 1071978769118249054) (lf 10671546503) (lf 10671546503)) (node (lf 1368215) (lf 108862657576996) (lf 1368215) (lf 1368215)) (lf 57731273269289) (lf 3162479)) (node (node (lf 88521357582479) (lf 1152996279988125704) (lf 88521357582479) (lf 88521357582479)) (node (lf 869299194036617376) (lf 1071953475720052784) (lf 869299194036617376) (lf 869299194036617376)) (lf 141303419363561) (lf 102266661453876)) (node (node (lf 15503515811) (lf 720657309608706068) (lf 15503515811) (lf 15503515811)) (node (lf 122610110881943) (lf 1062971565098647632) (lf 122610110881943) (lf 122610110881943)) (lf 139104664527069) (lf 7084333436405832597532))) (node (node (node (lf 756688309476966532) (lf 8855473108646722584676) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 62126769446959) (lf 1044919782925271066) (lf 62126769446959) (lf 62126769446959)) (lf 141302345441441) (lf 3309867)) (node (node (lf 119307817394313) (lf 8707529810309797806088) (lf 119307817394313) (lf 119307817394313)) (node (lf 1531963) (lf 9445705833427346587684) (lf 1531963) (lf 1531963)) (lf 9150666052579048063144) (lf 3277185)) (node (node (lf 10625756950164884652056) (lf 7305604285601620901902) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 57730333745223) (lf 14898937936) (lf 57730333745223) (lf 57730333745223)) (lf 2007219) (lf 125357748158536)) (node (node (lf 101716705222793) (lf 7305703368091958116372) (lf 101716705222793) (lf 101716705222793)) (lf 66526963769417) (lf 9445881518900173848766) (lf 7084360459103108497438))) (node (node (node (lf 95668115988614) (lf 12013748250) (lf 95668115988614) (lf 95668115988614)) (node (lf 8855301943827497320616) (lf 8191147090228696973344) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 13134568226422340206628) (lf 3326269)) (node (node (lf 102265185861787) (lf 8117306057544056471560) (lf 102265185861787) (lf 102265185861787)) (node (lf 4362510365) (lf 7969885246033140170794) (lf 4362510365) (lf 4362510365)) (lf 69826572574823) (lf 123155772080156)) (node (node (lf 2617548835) (lf 7969732108252646506510) (lf 2617548835) (lf 2617548835)) (node (lf 761937) (lf 127558247841886) (lf 761937) (lf 761937)) (lf 16980549845) (lf 136354877866086)) (node (node (lf 102815948431523) (lf 8191246162823429537812) (lf 102815948431523) (lf 102815948431523)) (lf 9150593986187843240088) (lf 3162371) (lf 8855337967672552390696)))) (node (node (node (node (lf 1089541) (lf 8855247898978539700270) (lf 1089541) (lf 1089541)) (node (lf 130303739125925) (lf 6272631660065350516762) (lf 130303739125925) (lf 130303739125925)) (lf 1144037465621446814) (lf 3195157)) (node (node (lf 117110136348821) (lf 16577691740) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123072213014) (lf 8191345248612301635616) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 128108608643271) (lf 3211615)) (node (node (lf 121506840682645) (lf 129751499767816) (lf 121506840682645) (lf 121506840682645)) (node (lf 17114325167) (lf 127555160834096) (lf 17114325167) (lf 17114325167)) (lf 62129856716849) (lf 95669054717996)) (node (node (lf 125905424130181) (lf 8560181040999756775438) (lf 125905424130181) (lf 125905424130181)) (node (lf 134705007239381) (lf 8560289158177139441734) (lf 134705007239381) (lf 134705007239381)) (lf 16980598971) (lf 8265105198911463276568))) (node (node (node (lf 10134560903) (lf 9298167925027583557696) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221931) (lf 120956614574106) (lf 131403519221931) (lf 131403519221931)) (lf 70925010313249) (lf 3178789)) (node (node (lf 48930482233365) (lf 6493893499862860808200) (lf 48930482233365) (lf 48930482233365)) (node (lf 8120639541) (lf 122056797306916) (lf 8120639541) (lf 8120639541)) (lf 57731139051561) (lf 3309935)) (node (node (lf 87421577519247) (lf 9445732839631948070920) (lf 87421577519247) (lf 87421577519247)) (node (lf 56630687899719) (lf 8707908134668730171440) (lf 56630687899719) (lf 56630687899719)) (lf 132507057856689) (lf 125356405981236)) (node (node (lf 26940786647049) (lf 90169885884436) (lf 26940786647049) (lf 26940786647049)) (node (lf 9076798002144061472918) (lf 1071984262045827152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1139548161054703836) (lf 7896017197248293535772))) (node (node (node (lf 900812294652502150) (lf 12013600776) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11216124835161333678124) (lf 8560289133987883630618) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1153045214564909216) (lf 3244337)) (node (node (lf 7969822190145161576596) (lf 7305604282303086018568) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138001260044443) (lf 792726998274670634) (lf 138001260044443) (lf 138001260044443)) (lf 1941613) (lf 94568200896536)) (node (node (lf 88521357631641) (lf 6493974567954688507918) (lf 88521357631641) (lf 88521357631641)) (node (lf 48933703852041) (lf 17180917840) (lf 48933703852041) (lf 48933703852041)) (lf 2056371) (lf 138551887888456)) (node (node (lf 6789194545579406164104) (lf 8560081965106489327636) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 103971162662587912732344344) (lf 70927023611969) (lf 8855301933377975222302))) (node (node (node (lf 5570207763) (lf 806234503990509600) (lf 5570207763) (lf 5570207763)) (node (lf 1080969475564863656) (lf 10738073632) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 130307497681061) (lf 3227975)) (node (node (lf 18143888236565) (lf 7305676339897124077576) (lf 18143888236565) (lf 18143888236565)) (node (lf 8389042221) (lf 990885382684540970) (lf 8389042221) (lf 8389042221)) (lf 1648379043718676526) (lf 136349911810076)) (node (node (lf 11476967587) (lf 765690007347609614) (lf 11476967587) (lf 11476967587)) (node (lf 1958087) (lf 129757942218856) (lf 1958087) (lf 1958087)) (lf 991351) (lf 139654889193596)) (node (node (lf 102266259726498) (lf 999880487445594132) (lf 102266259726498) (lf 102266259726498)) (lf 8389369941) (lf 3260675) (lf 8855464068462118993960))))) (node (node (node (node (node (lf 155655) (lf 8264952087519248678956) (lf 155655) (lf 155655)) (node (lf 3020251173) (lf 8707836061681529323540) (lf 3020251173) (lf 3020251173)) (lf 123160135106716) (lf 3227913)) (node (node (lf 14161240211) (lf 12013879338) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 129753110380576) (lf 1466531) (lf 1466531)) (lf 1099008067021611234) (lf 3244369)) (node (node (lf 6241361947) (lf 96766150443016) (lf 6241361947) (lf 6241361947)) (node (lf 11658900736126495326236) (lf 8560262121186212380714) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 1144046262788341934) (lf 105563719991326)) (node (node (lf 55528357437477) (lf 108861181181966) (lf 55528357437477) (lf 55528357437477)) (node (lf 130856783495310) (lf 140753461313646) (lf 130856783495310) (lf 130856783495310)) (lf 2089207) (lf 7379472332187444281368))) (node (node (node (lf 10000343173) (lf 8855301945472603127860) (lf 10000343173) (lf 10000343173)) (node (lf 15906218149) (lf 8781388854094412939290) (lf 15906218149) (lf 15906218149)) (lf 53332690051105) (lf 3195163)) (node (node (lf 7822230220957683957892) (lf 15838666860) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023609) (lf 9445498667844487168036) (lf 2023609) (lf 2023609)) (lf 1908841) (lf 3514795)) (node (node (lf 18144022454287) (lf 8191246156226359771144) (lf 18144022454287) (lf 18144022454287)) (node (lf 8657575985) (lf 7969885249331675054128) (lf 8657575985) (lf 8657575985)) (lf 62129722499121) (lf 123156845821996)) (node (node (lf 8412526037914533249156) (lf 9445732842930482954254) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1761367) (lf 1044953867785797712) (lf 1761367) (lf 1761367)) (lf 8389501021) (lf 7379454319987958022172))) (node (node (node (lf 22541666164743) (lf 9150593976835685220424) (lf 22541666164743) (lf 22541666164743)) (node (lf 8781505959783715651750) (lf 140747824168986) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 141302345490653) (lf 3326245)) (node (node (lf 119307817394327) (lf 8707502788712033533960) (lf 119307817394327) (lf 119307817394327)) (node (lf 12416622761) (lf 891802891542118436) (lf 12416622761) (lf 12416622761)) (lf 136905372803301) (lf 3375481)) (node (node (lf 8191210140627843104910) (lf 81373390077966) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1468229558448218118) (lf 122059079008326) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 1153054011731804336) (lf 123158187999296)) (node (node (lf 89464347826474012186542088) (lf 93468420816916) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 53332287348809) (lf 9445732883612413182040) (lf 53332287348809) (lf 53332287348809)) (lf 141304358985967) (lf 8855337961075482624028))) (node (node (node (lf 1409180) (lf 12013649934) (lf 1409180) (lf 1409180)) (node (lf 106114751783081) (lf 8191093047033168429088) (lf 106114751783081) (lf 106114751783081)) (lf 15504007331) (lf 3408183)) (node (node (lf 1270031589472165906) (lf 87970057289736) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 4362559541) (lf 120957688315946) (lf 4362559541) (lf 4362559541)) (lf 139104127590573) (lf 92369446043676)) (node (node (lf 864779649745649816) (lf 8781370833098833657870) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 128106595147913) (lf 130856380121176) (lf 128106595147913) (lf 128106595147913)) (lf 8121131109) (lf 125359358771296)) (node (node (lf 1400875) (lf 120956211920916) (lf 1400875) (lf 1400875)) (lf 136904298930389) (lf 141304224686273) (lf 7379481348182792060968)))) (node (node (node (node (lf 1106053) (lf 7822320301741961707564) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 8781650059574266019860) (lf 59926672416805) (lf 59926672416805)) (lf 1826911) (lf 3162383)) (node (node (lf 83417800140907063963435012) (lf 135801497845808) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 972865486348484640) (lf 31339638464533) (lf 31339638464533)) (lf 1099008067021611172) (lf 3473751)) (node (node (lf 6241361941) (lf 8781442887394336833544) (lf 6241361941) (lf 6241361941)) (node (lf 12953575599) (lf 9445795908718429044778) (lf 12953575599) (lf 12953575599)) (lf 62129856946257) (lf 98967321215016)) (node (node (lf 88255274378863047984037892) (lf 122055320911886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295916691) (lf 1044943972181082182) (lf 14295916691) (lf 14295916691)) (lf 113643491687329514818043960) (lf 7822320290746845429784))) (node (node (node (lf 11074183301) (lf 9298167918430513791028) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060971) (lf 8707628899397204787226) (lf 61026184060971) (lf 61026184060971)) (lf 70925010329681) (lf 3326235)) (node (node (lf 14429659287) (lf 999907980940656710) (lf 14429659287) (lf 14429659287)) (node (lf 1564839) (lf 8117360116132747804708) (lf 1564839) (lf 1564839)) (lf 57731273498665) (lf 3457383)) (node (node (lf 88521357615247) (lf 1044909887320621064) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691323553) (lf 999895880608383024) (lf 106115691323553) (lf 106115691323553)) (lf 132507192107241) (lf 109962840309806)) (node (node (lf 11745435815) (lf 8707556838504631844884) (lf 11745435815) (lf 11745435815)) (node (lf 103367511432038939215151126) (lf 1071977664975962192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304224719085) (lf 8855211860285916020764))) (node (node (node (lf 79791760605869319544422404) (lf 9150620998433449492552) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1450033) (lf 972862187813601306) (lf 1450033) (lf 1450033)) (lf 141302345474265) (lf 3195179)) (node (node (lf 101715094446217) (lf 666607517010395144) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 999889283538616356) (lf 12953526425) (lf 12953526425)) (lf 136905372803273) (lf 3219847)) (node (node (lf 53328528793629) (lf 6051225688587089690638) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933703852103) (lf 140750776959046) (lf 48933703852103) (lf 48933703852103)) (lf 2056437) (lf 138551351017536)) (node (node (lf 128104447402121) (lf 8707628896098669903892) (lf 128104447402121) (lf 128104447402121)) (lf 48934106505241) (lf 9445881521099734106334) (lf 6862963501421172195358))) (node (node (node (lf 148437156880390) (lf 98416223453204) (lf 148437156880390) (lf 148437156880390)) (node (lf 132503030833321) (lf 8781415878990712094752) (lf 132503030833321) (lf 132503030833321)) (lf 59930430971941) (lf 3195197)) (node (node (lf 87421711769747) (lf 6493992579054663139336) (lf 87421711769747) (lf 87421711769747)) (node (lf 8389091381) (lf 130853293113386) (lf 8389091381) (lf 8389091381)) (lf 138554371768492) (lf 102265050841116)) (node (node (lf 1008911880453079192) (lf 90169483231246) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 127556839325832) (lf 129757136912476) (lf 127556839325832) (lf 127556839325832)) (lf 16712114389) (lf 138553498501216)) (node (node (lf 1342104577746755618) (lf 130851816718356) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 123709622395033) (lf 9482770506746634698944) (lf 8265042157312772997160)))) (node (node (node (node (lf 1335431) (lf 9298167914032467279916) (lf 1335431) (lf 1335431)) (node (lf 11879686315) (lf 9445795896623801139220) (lf 11879686315) (lf 11879686315)) (lf 1576312652513853470) (lf 3293455)) (node (node (lf 83418980840616371656237060) (lf 974928) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1098979476296319124) (lf 1153009474127659040) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 61029808136231) (lf 3178845)) (node (node (lf 121506572230805) (lf 120955406614536) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819325087) (lf 118759067680816) (lf 12819325087) (lf 12819325087)) (lf 62129856913457) (lf 123156577386536)) (node (node (lf 125905424130211) (lf 140747018862606) (lf 125905424130211) (lf 125905424130211)) (node (lf 51133264076821) (lf 8191345269503022563398) (lf 51133264076821) (lf 51133264076821)) (lf 9445854497302006923448) (lf 8855337958876459368472))) (node (node (node (lf 4764852231) (lf 8412616119798322495546) (lf 4764852231) (lf 4764852231)) (node (lf 61026049810447) (lf 108861986488346) (lf 61026049810447) (lf 61026049810447)) (lf 70925010313305) (lf 3277089)) (node (node (lf 7895918115861830975622) (lf 5460875831733246869512) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023591) (lf 11006509092) (lf 2023591) (lf 2023591)) (lf 62129454227529) (lf 3211631)) (node (node (lf 122606352326807) (lf 9445705818034183798792) (lf 122606352326807) (lf 122606352326807)) (node (lf 1153027620231053472) (lf 8560280138883256778800) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 132507192074417) (lf 105565196386356)) (node (node (lf 1384489) (lf 8191075026037589147668) (lf 1384489) (lf 1384489)) (node (lf 9076798002144061571270) (lf 1071978764487606352) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153060609606975724) (lf 8855220867485170778140))) (node (node (node (lf 900803497552822404) (lf 9150621013826612281444) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 62126769446953) (lf 1071941381092147226) (lf 62126769446953) (lf 62126769446953)) (lf 1153045214564942040) (lf 3326251)) (node (node (lf 119309428007049) (lf 9445399573259522048008) (lf 119309428007049) (lf 119309428007049)) (node (lf 3959775259) (lf 9445804912619148918820) (lf 3959775259) (lf 3959775259)) (lf 9150634525732254580904) (lf 3309953)) (node (node (lf 10625756967207516225564) (lf 693632413309550606) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 48933166964745) (lf 15570108496) (lf 48933166964745) (lf 48933166964745)) (lf 2023635) (lf 126457259802696)) (node (node (lf 128105521225897) (lf 792714903646765076) (lf 128105521225897) (lf 128105521225897)) (lf 53332287234073) (lf 9408965512754617893054) (lf 9297969747952281223198))) (node (node (node (lf 1204243) (lf 891811142845382682) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328744) (lf 8707655924293503942688) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 13134604257418583777316) (lf 3350935)) (node (node (lf 102265051635858) (lf 8707601867903835865096) (lf 102265051635858) (lf 102265051635858)) (node (lf 8389140533) (lf 8191246174918057443370) (lf 8389140533) (lf 8389140533)) (lf 62129856897071) (lf 125354795368476)) (node (node (lf 2885984291) (lf 8781388847497343172622) (lf 2885984291) (lf 2885984291)) (node (lf 893009) (lf 129757271130206) (lf 893009) (lf 893009)) (lf 16980549813) (lf 139654083887216)) (node (node (lf 95669055742114) (lf 8560181044298291658772) (lf 95669055742114) (lf 95669055742114)) (lf 9150593986187843141784) (lf 3195139) (lf 9150485872852442087464)))) (node (node (node (node (lf 1409359877) (lf 8265006131814288850990) (lf 1409359877) (lf 1409359877)) (node (lf 15906218155) (lf 90170288537626) (lf 15906218155) (lf 15906218155)) (lf 1843297) (lf 3227925)) (node (node (lf 6641530511650192507012) (lf 16577708126) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515699) (lf 93469494558756) (lf 1515699) (lf 1515699)) (lf 9076870068535266394278) (lf 3244383)) (node (node (lf 14832378013) (lf 130851011411976) (lf 14832378013) (lf 14832378013)) (node (lf 17114325151) (lf 129754184122416) (lf 17114325151) (lf 17114325151)) (lf 62129722695761) (lf 98967589650476)) (node (node (lf 125906229502117) (lf 972855590743834638) (lf 125906229502117) (lf 125906229502117)) (node (lf 121510599237781) (lf 9445732873716808532038) (lf 121510599237781) (lf 121510599237781)) (lf 17114816699) (lf 9150548914451132366872))) (node (node (node (lf 11208302727) (lf 9298239982621621616704) (lf 11208302727) (lf 11208302727)) (node (lf 97318524477583) (lf 122056126218266) (lf 97318524477583) (lf 97318524477583)) (lf 70925010280529) (lf 3195173)) (node (node (lf 48929945329673) (lf 78074452492296) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362543145) (lf 127554355527716) (lf 4362543145) (lf 4362543145)) (lf 66527500509225) (lf 3342703)) (node (node (lf 105014032031887) (lf 8781695088973470040072) (lf 105014032031887) (lf 105014032031887)) (node (lf 47833655336967) (lf 8781695110963702595632) (lf 47833655336967) (lf 47833655336967)) (lf 141303419347121) (lf 131953475846196)) (node (node (lf 57727649128485) (lf 738671708118220820) (lf 57727649128485) (lf 57727649128485)) (node (lf 9076798001593970114710) (lf 1071986461069115472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609204256988) (lf 8486313007608072929308))) (node (node (node (lf 900812294652502148) (lf 16577003528) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11216124835161333678120) (lf 8781650062872800903194) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 1153045214430691488) (lf 3260721)) (node (node (lf 7969822186296669536392) (lf 693629114774667272) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 855786745484361882) (lf 8560081977201117233194) (lf 855786745484361882) (lf 855786745484361882)) (lf 13429788193594314358828) (lf 105563317338136)) (node (node (lf 123705863954585) (lf 87970459942926) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729796874249) (lf 120960775323736) (lf 57729796874249) (lf 57729796874249)) (lf 1859795) (lf 139651399532616)) (node (node (lf 8560118009301034123428) (lf 8707655917696434176020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 103972048137830297584074776) (lf 70926620958785) (lf 8412616104405159706654))) (node (node (node (lf 10134659219) (lf 12013797408) (lf 10134659219) (lf 10134659219)) (node (lf 417827) (lf 118757993938976) (lf 417827) (lf 417827)) (lf 134706081112293) (lf 3293511)) (node (node (lf 2214830107) (lf 765686708812726280) (lf 2214830107) (lf 2214830107)) (node (lf 8389042205) (lf 999892582073499690) (lf 8389042205) (lf 8389042205)) (lf 1648386740367253550) (lf 139648446742556)) (node (node (lf 15235063971) (lf 8707628892800135020558) (lf 15235063971) (lf 15235063971)) (node (lf 1630351) (lf 130857453863016) (lf 1630351) (lf 1630351)) (lf 1040503) (lf 6420169582758764707864)) (node (node (lf 1417261) (lf 1044916484390387732) (lf 1417261) (lf 1417261)) (lf 12839492374438441811996) (lf 3318163) (lf 9150611973642008690728))))))
set_option maxRecDepth 524288 in
private def p25003 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b2659c5ff0c4532c60048346826b00ec0ae8139026a163402a4caf8b6613a2656c2c7052d32ae28484e88b3717cc2f8859b0bad32a618c859f0bad303623f8c0c994b14246524665845a2f6a14ec6650539329e29984ea97ab2f542764ca588d613aa651c52f09d52f5629e8ca281a7034c5ea4ca3891613ba650c53d090213aa64fc31518d132761ca8090993719ec3014c99805a08840304c9780f6041407340b1816202d400d4c9597ae01b2649c62b0c2a01b2648c07b01cd323e308806c991b04c407b82e10cee156c2a78409081611441d14c8b97ee01ca644c1b704b5321e10b86c300260182642c01500ad320e0bb81ea8d87085c3614c818082006a61ec17305aa07ea36bc6030cf60d1236ac22d17d61a9a35dc03317dd05fe0bf86ba8da308dc0f546cf80f603aa366c493068d1b161a384fd0d7a19fa360c03300d91aee23d86b5893611a2353c22d03d917160968c17000e01b22c6c1cb03aa0aea02fc36900bd12662c08498875f160c1d7438b8b060e2a2bec57d0b19163e2be858e8aff15fc2e24677850a30f233ac6770ce9195e33b86568c8f19dc323462f8cee18ba30cc6770c3117de36785f68c7f1b3c31f46918d4e1a42356c6c10d591aae36886aa8d471a8c36b46738d4619ca34ac6bb0da917ee36285fa8cfb1b1434a46698d8a19f22fac6cd0be917f636686b4853b19a414e400d8bfa00322fbc5f7001917ee2fd800c8beb17d40064c7f8222018a16fc39105bd18862c486208b2f16142cb41e58b1207922ebc5870bad17462c385d085c30a1417045938b0a164a2eac5870ba902261448088852f0a0c14b44a18b121282252c5890949127e2c4849e8947162425143b78b160eda1dfc58b077d0ef62c583bc8b7708742dd46a18d761a820fac01903ea03da10ac2150b75010e0658c6f03aa072c1dc804302cd1af635186bc98fb170c27f404387720cbc13382bb008601d201ec03d007e0aea63dc01f017e012a63cc11f18e30094031460d8cee183202fc0d503b2017602e800f00bd1b0e11e81f68ccf030421c815a8a9700d463841ab853a152c3618666834706ac00981a298ef0b1c04f4c5786d2015a0edc1db057519e62ff862c8cd70a7433c866a8c4f1b3c313463798ae18da63ac2cd066931ce196874a98e303041ab804a833b0a140ce4c6f8076009c02a4c678622319c0a442e3850a0c5c1714c6d86220cd4152814498d716943a74c69850a0b8a633c2a506690eee2c583ba98cb30cc0a946258c4a0244366861a98c70c9412e4c618436317e0be81fa8cc719dc3314c5d8172023a62dc445073e101a62cc02b022a02040534c578d7618222e9c0ad0ba5315606080508c3b1814029c6cf0c390146029800100a10ac615883348c0f181c362865c8c3f1b1430f4c5382a6314631286cd0c61313e29a8c4d8b2217b2625c03b1893009402c463b8cee18ea621c35f1885311e1928156988b01ec0474c43838a0132620c0b9014130fe0c181fc80d300b410d8068987b16741704c3b843616ea337c6cf0cdd30e61678334986f032c02b4c018436300261ac02d02fa086c0d046718d7619c2619c6bb0c6d193632686cd0cb11a663678698986315d42db4c2f810203ca616c11f00c530ae21b868a8c571aec3154bc396be11045404a9d82fa069254cc289050e006a330c661086a110454e4661978610ec54c443f836e098221bc6a30cc1108621b8421085210d45e44421886e2ec42108bb8886f10ac21f8437175930a600880688ba7016402b82d101b90ee609a813905750b7e05983b8852b161c18c85d2833316742db402f850a0a5c14a82df005e0664040801a984f0a0c04c82c9052d307e1428c1e984b01b4611c04b0c1f183c366860282970a94150814a984311242044c1f862e0b7a60ec6c50c0d306e1ca84048d631b3c3584c19854a0a840a04c17825a039a0b2c16503c5305615a8140982719f43628612982301b400380e6981f04b450d4c0d88f215925dfc52d0a4a146c5df4c0b87321592604c0d500ad173e2c3859b0b9d192e360864a8b7315cc2dc429b85060a6a357c2850d5d051e14182c5052d050e0a182b1028d1abe18682de8ccb1b0435745958b0a15c416585948c43118c25045d38b3e174a300c6010cca0a722dfc2850b0e167c2b2429985060a52125c2830531092612482af049516ee0be81f6891f1aec310429385060a4a244c5bf0a9e16ea172c2850b3a0b9219cc28505bd0cde2c481b508ce127a071c4890aa2123a06dc0e3054a036a0f1c33905420cda070c2d101c20ad40f140df81c2037c603c11b180b00ac0314c03844e30060168064874b00ac090806287430e842a983a483cb06cc25141e183c20a8c0f2459785a6165a5ffc35917cd193e366864c8bf317e432781ea97fb08840324bfb824e2fe601b806c8cab00840e1804c8bff17fc32a46458d4619125fbcbcf03d52fd6367864e97e700cc0374bf1806e2fbe119806e97db2f5c31e4beb80de2f3e5e7864e97d3085c0324be7806a01325f2c22f03d52f8e0098be1843e01925efc2d103bd1b0e36886c28cf71b3433d4bdd8c7e1b3c3024bdb806e01ba5ecc1d300b12f5e366860e97ab031415d4bd38d9a18925e8c627179f1b3c30846418d8a19021c5c38b075d067618c859f05c5065e0cb819d003507360eb81cd0575) (q (ReplayFast.packedGroup 6 0xcc6708dd29bb3075c38a81c317fa2b026ebc6170d7a13fa33fc67f0d7a13ea672c02119c937561bf8b4a8caf13f431bc6570d7d075e0eb8b58809f013c30e808e84e7326c02741d783ae2a1c137837508362dba0ebc26f04d206dc5ac8dd5123a18dc4c981d716fa0d7c1394dd393da049c6e9427386ea01940338b6f005604644f68d131485075e13782730a8207440eb8b851582019401589ed05260a4419487368c6f0194007802b06fe01d44f68b4b0706049405d835300ce2ddc02880fb086218da6eac26f1b9d374e08a8a429ba3049c0744dcf804a01926e6c23715d9372e350841897ff00d41ac8bff19361b321dcc42316b1072e01d81d503960ee403a4dc98c5a17fc0f74dc785ae041c0754dc5823231c26e1cc791b830dd45b74dbf824e343c0ab4dbd858e0a4a0e4c10d188d05ee0e4817b0341029603f80c3014936ee11b87989b7304ac3fe4be9804a2fa26dbc52b0711317e10e8c5e994712041138ca29b6b08ec032801303ed36ce19282609a5f35a401b8d2f0d0136c601a83469b5f12042784d9b88820d740608d9b071136b60ff80649a97111c6a5438b81560e2a324c119080d0b6616c81aa88ef192423b4dab852208343d54da999ea055a6d3cb65123a0d745ac4da59a9a0e226d1c52d07111e0614887809b4300440794d9f950e367608489ec9b3735340284d99806a32fa64ac6ab0d91308e0818bd385221bb2450c0f3062e0b82428c12701c9069e00c81a6908f04b4360441b823e019a18fc41b063e1752422c96f132611bc4c84843844613b23fec033192a01323ecc12d05ae1f623d0c35d06ae2d023cfcb430f3b0d4c5a843c981360f223ccc033184601ba3c8c8a106be21722e2c37711490f6e0df87fc87b3264c5bb8a4307af2f4c5eb85c487ab18ac34443d1963604b44c043cf837e0a440ca43cd8522251a1e5c53109d90f262bd824a878f0f1c1e683cb0f260f243cc43cb87a20f2c42343cd878e210c3c883d910890f1e1e383cd0f3a0f543cf43cd87b60f5c42843c7878e0f341e787a09b2f00dc0394d959b2a244c1ac8b409b2b0d441af89109aef0d6c6bb4d8396aa04b44c44d299462360c03d89d291ef07140df88f68ad715ac6944d938b220da41fb4d9186a20d545a84d8f80423636019804c9b1727b46c4c37713c5361e5218d8586ee28e26c1cb1b1af62602492c9251b060d541ac89289b0724945c48361124524961a8835f06b624926c0c07b1af535fe03d81031af535f612e8d3f17b535ee66b8d7997a2305a6bbc351168500f601e805a9aeb004400780b69ae7009402b45d1806e0d1a16dc2db05ba17425efc05700b206bc5ef4d71804a34726afc0f71abe03ca6b7c5c3083135b600880629ad7044c0794d698756323601b834498d33234079484f806a0d12425c0bb01fa01ec048861b17ae3442424c05700b202b42c647f7845e07b23f9c11f080d15361868c68895f15342ab83a2895712bc3fb87f309561fc2257c4af097612cc42444af909e12bc4254d678b3a07ea6b2c44f1a95358e20080669ac304640334bfd805a2ff2691cd23185d357e18b86769abb044c20346498d5619226adc02b02420182670c01f19c1356608a8c2e9aaf047c66d4d5585aa03da64acc950c05354e0b985f699a716cc6694d5182ee17da6a7c6190d19323e03d8c8e8c8f191c3594d4d8c1a1a326a5c5b30809352630286030c7e19ec0c784a9068d351e0bb818e9a8b19a43434d43803e30746704d4184b601c469fcbd70cb134f622384089a5708b45eb864f17de00246954d3b802a016a69cc0fb18091b5610286d4833f15e40cf4c5781a2315a69bc46b0b4213ba69ac59d18d12f765ee818e8daf0d5c36b4d33836e09da698c36900b9316e0908c5a9a5f1864677419f833e0a62696c23300e134ae10281ea9a530af42be4d27846e2f6a692c6110c4e039a680c07b1a010c662cf83190ba1348e18b80f69a4308dc5f586d09a3f046403147638ea61d8c19e87689a3b089403246378c6e055268dc23719153466095842719f1345e235819297ef08dc0bb820917ee2f6a68ac035003e0d643668c9b19c1344e00f803319c2180c5eb8cf08ba7174c02b4d11824e1b02687ccf500e1323e01b81270bee323a686c049051606dc0d04d0b888a101215dc1b70315033e15d80cf18dd076e0e781da9a13035c06482ba9a0f0b2414b4d0581a20daa1ddc3910775340e04080f68daf152c01a83ab0dad340609480e6827f03dc09f867699ff0c642cf82e099fb31440aa4ced872e33b267dcbcf00e133e66778cf782aa33d6619861499e72f5c6774cf1824e01b2677c12b00d933b605e809099d702040138ce9873e034405043b187620e4a673c18308d133960e18bfe99c70304019804a99c302ec0254cdf845a01ba046c1770402062c04685fa99bb089c016806099b708940334cd98c3e18a2270c4d909c2135a0efc2cd03bd08e611c81f699af04b40384cd5813e15ec05042e38b3a0b8a669c453081133462498342999f027c050857b053133362bc829a999704cc0794cc9834206942428296998f04940794cc58a7e330e2d984ec998310dc12d4cbf87560d12368c1770da132f627584ef0b66151a65dc6bb0c1e0122054c1e10e29028e0548011014532e610c81f6996f11fc23c8409080e16b46054cb5825a) (ReplayFast.packedGroup 6 0x1b7c4f6807b02060ee45438b590dce18445eb86270d06305c5bb86e90712165c1ba8ac116de1bae0168c2c8dd32d641a9837b16951b9e0b28993002a2c7c35d88470b1d0ee60818127064a02ec1dc46df874a17e21fbc613183a185c21b8033002a2c7c28481bd0042098412d804d064e08cc1af8b8507ee2e0a364c22d19be12ce69f825a87e70e045bb43b982a633d436042bd980e27b2132c2d503f1059613281651485099613281190bf1059600a8b1f07722a1c13280fb057a107c022832509662dbc1d289ed0176056c31986271a022ddc223844502ca036c36f426584ca2a1c1dcc5f9057a00546168451074a00b44f683b907e5099635585f900ce07fc15e8b59002a2c7c56081bd083e142413286e706a61ba45a546ab805a018a1fbc53516f90af65ac85f9002a2c7c15e802d00ca086c576806301f630b41d28119150e27b452180bb064a0b5c1fb86330cb6056c0eb8431045e163e5bb842387022e0a1fbc07b0c4e03aa15ec015077217e41d289ed07e60af46ea43f3963e2b040de804516ca02fc6d386e108461c5215ecac10042005458f81bd07722d641e08035008a0d4c38a804d03c213442658603094e13143ad87550cf61d5c2b38461109e11cc1d386ab07ee0fcc36482d10b1e0f2415e87388dcf2d64022841f089e369c6d286e68dd30df42a246e7808a2d946d38c548bf312cc5b7442385a2037c15a81dc87732b041a683b916b2165c4c98347083e10c4211842f08522a1c5b78b8516ca047c203840907d6179c0b84597802a2c7c01081bd00661ff4026860317ae19ec35d8b8307022ddc2088c8d06fa2d2a29bc0fd192112ee1bf899287730ee4560444d85920a4a1dcc34d0042005458f81bd0a122d641c48687183a013401980351baa264a132c1bd07121a2c21b8db283af005458f8509030f07fc63140d78bf2196a00ac0d7002a0d345ac81d7030e2d2c1a98596830f0dfc06bc01516b2264c06b891d06be0d4c0198b7d169614dc2a08b83170a11341328a8709760ee430a86a10bbe10640c345df8256061a29ccdd700dd12ee2e1818684cb2d6400a899301ae24746d3835f16fa14dc226837516de2e0c228841b04ca085c6e68730889b00545ac891d06be2df42a08b8506a62d2c2178186877333bc0c3c37b16ed035e06b899282cf010402c40d7802a0d345ac81d7004a017402c804116960d441a78b7d16ca14dc06b80d1170627b45f48bfd00ca2bb4560829304ca08dc148872a82c70b5c0f7415d806e1b32018c03b18e2057403a401596b200542848167150e0ee401883890862110c5bb8b850a820dec1b74031802a059c1dc891d150e058c4c98031170a15041bf836e80631a1c60e8167150e0ee448e81631326061c5ac80310d1a18ec221832902b602ec4f683f1805601920c3c3f1077224740b38a87002a09c41bf8b4b06de00d42a08ce1030e27b40908b6e87e30ee40b38a870062005403382710de20dfc194836f0a822e120b1c687183a1a0c5eb816287732d6463883b9024237021dccc71004a059c5438031002a2d6428489ed09662dbc08c8be900ca2ff45218aed03fe2b0416b8023052205443088685071210c4221844116ee2e145b2853906ca2e0c5a58d270706264a0a8c07b00a6189c337808f01ca0544181418787f62e14244832918d5059e5ac8167023e37020b3c031002a075c64c86e715820ee437b81870dd209c413282170de21bac5768c71123a070c5be85370a82133c2618b83170a1bf437c823709f2177c4c986ff0dea0c7c0b343b98992038a018c015006234e44f680fb1b3e043c0818b6f1486106c6168131042e004407b867705c2102c204855b0a9e0f941d14031877227b407d8c07150e03fc01843b981f6022c6cf810f02062dbc5218da118590b6e61480f282cf0b6c1bf838502ce0db45c185eb065e11342288b850baa2ddc5b784890b8616943be42db87de0dfc1b6415f842e36d200ac15f150e00545ac81d70ea610ec2218b6f170a15045be8715074a2ff44f68ac101c6367c0e1875505221bcc48e84bb0e7201743ad8571184d057e00a81d70e2a1d4c0af899309662dbc20d8c79185a047c138891d003a05c40b6803301720494612415f96b2075c0af891d05b60d1e1c18b7685b72d6421783b9170a2dbc2a0841b1bb62df20afc05d01aa0e0c5b2842916ed00565ac81d70a120fc45be85370a82057c00a899282c700cc3608ce1024a058a018cc2f1485005620f83890d0e30743418bd71706005448e803300da01bc092823715da00c45438ce102c7049c4f68a430102374c0794031970a085c20d816316dd005620f83890d0619ec5eb805d002a2a1c06580d513da2d9463c8b6f07420e5c3a8401598922e0c00a8031008201b40378b4b024a049c11b834714862bb427c80f905b61d7a0afc1d702be165e625891c82bf057c54383f116fa15045c2859706521d122cbc41f16b214241c486830cf60fc45be853717061504135872f06fe2d2c01a834709f21d7c18983830ba912ce1ba8b5882bf2d641ba8b6f18f2114461683a5123a2d9400789ed017e057c370416387f61694244875c82bf057c0b1807504ca019a1f8c41f16b214241c486830cf6376448e84a703ae009402c805d0e2a00c40208b4b0d9a0d1c5c184b30a721d6c1f885969bb7070c1108ac09ba7))) (q (ReplayFast.packedGroup 6 0x134a042c0ad010a03ca67cc32d0866055a675c119081533a6084815a8c4b02ec26880fd00f61892659c20301fe0b5c3fb8679114d32860948416992b0c9416b825d07521962648c081022a0282644c11901e931be08c8c6b889e102262bc22f09f93156188833481e30454078443d887a31261948156986f102c1f284088273090409c8074985f032c6374c27843213aa609c03b004e31bc68280589813233c46f84d112592f2629e8dae914f04a407448a3847607e2425c289050a03da3d0c43108862f2233bc67701ed1e7e2288cb68f3b07ec64f81f68efb153c2ac848a827b04f40e6477b8ae6122a3bcc0c318dd1dd62e187768ee702b406e43cf80460f3a1a2c2370689031610180c48edb04046e847678f421e7a3b1c3570f391d8600f884a8ebf088c6504599843a1662052c027014905ee014817a8ebb041436742df8b160b7a3adcbd101d91d5e2fa860300991d5611b812b0689045e08b8cea8ea3044c204474d865a0972397c30f04991c6e09280f88e2f17ec30946fd82620cbe197816c8dbf112420346cb8c3e18d2363c48f00191aa601280608cfb02ec047464b86ba31ea30cc117185d1806659808e8bcb0d4c6d845e3804e30da2efc0270076315a2ccc02903a605f424081a48073034401c4593807630222bfc4410afb02f40aa456f842e01822b5c21f00c115a632086508acf00cc67744d39ab6048401580811ab2316407b80a1081615dc18b86770592086c14c44d181fa3402267c56f0b2513261158d32898b06f4019802108ea0132261c21700cd11de08c82da88eb180c230cbd719bd0f7e1a886cc87bb0d6436643d9825633e2078c08101e1085611e8214813715ec04d8d0687930b141e1c57705310c7618e85d4875b16642bf43a98c9e07b21a2ccfb0da10d0e224816a86570b2c14b4323859615c414c42d182ee062a04ec57b013a051a161c4410a3a0e22160cbf1006e304c36641658c321a92062c2d71b8e19e43fb4039804e34ec67440158bf2059448e80251a3e059448e8b590bf231e454380c51326290c0938039002a2c7c07f838116ee0f642188631188d0afe03881bb9a7e0972062c38500732d6400a8b830a8600e46e08165123a0d9c0628c79150d031600a8b1f06fe264c11980c517ae177c03840c582ca2474012814d002a2c7c1bf89930466010428486590c620c9412f825d036e07fc02d8061017204840dd403996b22e0c00a85450a862d2c01c80c51325071e1068c6283772a1c0b2891d004a005458f85091b3e0c940a9825d024e07fc521818782320182062c037002a2c7c119806f0c2e10dc00a8b1f046614240628a87030e05940d5cdcf123903160b28dc3123900e60b2891d00762d2c012859700722a1c1c18c79019603540628b7716de27b41d08b65077a0eac1cb87608073059448e803b004a165c05c84a7002a2c7c28488a7114606ac56081d318960d3426484cf09860da41ee8b6508820e2434186870cf619f40dd8497092a00e41ef876d0ee60eb42f584750e9a1aa4191832b0c0100e62ec856907860d1401c82bf0bd6071c16182c0838f15f436386cb0c02192c19181c70e250afe38b8767058611dc0e341ab82ca247401d80250b2e02e42ec84a7002a2c7c28488a711460b441a684c909a6133c261836907ba2d9422083890d061a1c33d867d037612540d587170eda1d9c161856908e632542be41ab8bb217ac2f285e3035506ee3ba83c3068506ae24b849503760ea41d683c30e361d343bd87730ef20afc19185990ada06aa0ddc34507be00e42b481bb0afa1b1c36586010d5a0c8c2398748837706ec160c2c10e250b462ec81850792059448e80250076129c00a8b1f0a12229c45180590996131426882d116ca11041a7875b0eaa1d5c1c487530ea215a423084970d0617ac1e184730cf61d141a286a906460cac01c860085a3059448e8025007601642cb82d1030a315c4f6838316ee10c41ba8b6f089e0a4c148873a8793059448e803b004a165c253839507ba016426584c509a20b441e48567069e2d941f483e10ec60e0c2188b768acf1d6c3aa87570e72159c230856b192a11ca1eec165123a00ec0128597017214241a6836916ca11041c486870cfa0f741d583468b2f015c269805487ef05dc5f24051817e01420ebc17703dd059600a8b1f02ca264c01986df14860fdc54381d70cb219745eb8c1d00de165c56081bd0042012405d89ed0df3045460241d782ca264c00a83f7150e2c7c37c8ac1005a165c0eb80648df30fdc5438015163e142437bc1bd0dd308346d946a7817606f4024405186c201422cbc22b045a135e61d8aec893b1aec11984b287ef05944c98033002a2c7c2848b5907ee12740378cdf04562bb461d8ac1037a00842cb8da5009912761fb816513262d6436f8a430222005458f85090c22185c5eb805317ea10dc341837507122dbc20f8597080e2b041ca83a5005a01a44f6806115da007c0ff822d03d61a9c12e800b05d60b9c04a43f782ca264c5ac86df148604440198015163e011428488a511520d346d3835306be2d2c5be86e9024a01b430b843706ea2dbc2288409080e15d41cc837d1706151411985910b56159424e83f7158200b423d806109ae07fc64443f7802a2c7c10683f68dd31b7c52181110dcf35b407946df802a2c7c0b289930a12) (q (ReplayFast.packedGroup 6 0x8453e89e30176072c5ab853d01f605dc44a81230522081c1208623012e0ff409e822b1906194432986410ce2062c18481b7064209f209ec27904ee01d4188813c848305dc32285ff03161324641423f8e3e113436e41e58042046451c8c4500f61b1a0eac02103862ffa09fc13f074a064a09fc13f14f9072e1ac8035038609cc36641b99bfa19d426f413f80622adc4f18913006a057c34e813f03270de45a9413f82be2b8c01889130176008c44b889302120a440c983bd188a025c03b8a39072a0464205813f01e5064e14881770046188c30d86450bfe17d40c9818b167e07bc03e807908da11c40dc81c1046a0b620b7c577053503be27e86b70d722fd43348cb103d5034e313853680632ff401888991ae20ddc45440cf86fe2d32052c6a509a100c61c280311ae22e0c1bb8b5a806300c4021c03b004a2a62018c03106fe0e946b88043014a0ddc1ba8b9a814b2e2c1bc8b90808700c40af8d71074a0dfc1c280430bbe304c05280c386ee3702052c1e501c62adc5ac8b5708de1a74285849301a5010e0188d71074a010c013837f00760e1405280c3026a01940ff80cf01de076411f827a826b2d4c1bc8b58814b0454638407f8432228a021c383004e0dfc01d81390196178c61780430b1a07540e5813504ce029403f83e302dd08fe1bb801481a709bc40d40cf894e124c6c8851506d6195a061c03b01860e0c03a802706fe21240a2836b03b21de2061c02706fe00ec11f8241019e07642c6836b018500c601d80d302720094131803100a9098e01d813904c616322e9c6790d9d128e5fa8c8287df0dfc5a04269880213b2069c0d31ae22b040698377156d03be5be837916d9034e6b880d306fe2d2c1bb8b4081a70cec0128d7101a600ec1c285d31026124c0778b5913da0054543851506a20e0c0328b7703fe10c432b829104d201540ea81e5052620c2134c3ef089a20b2077c0d31026124c19d85d31ae2038c012803b070a142c237826918e201d41c1806504de015407782af09461dc2137c1e504de2152077c0c9028a03bc00d83370ee109a601d8385047e09042518d0910aa09a402a48139ae22d5c1bb8b7c8ba7009471185d28d4b3284317c62f0d49195e02c81e5109a09bc40942cf8cae320a069c03b03b2009402a82cf027200c6069823f00610b3e0128dad059d1a7655b820915c50b3e0ec803b004a015405c8c4b069a059c713815f1ae21a744f68ac1002a2bb45b28b4b150e0b3c0bb822b03d6194430f86691c560ef60118109077938ae0038cbf068d10d6220843515011a76713802503b2059c625834d06ee1a721dec291011d02be05783bc8d3b29f45a08b5107062d5421683790d3a2d4c6e28a389c53040c6e4c2d702ee081c6e486ce9c2f0a440c9469f885a1a761d58129194203fc34e869f0c4e19a470b80e684c7009415682b90396098c0324e2783b20da46254e258cf20392711c02500760dfc1b5806504c601622e9c03b06fe01d41b585d29c4308ec65c4e1f8c4e1a7420c4d359a6a13ba13dc03b048201d4188827a9c3b0ccc2298170819f1de406745ef889e16cc2f740c38186015a5e3c431178d1e8621d87a09863101c6188408859f00ec03a827b015a037616780dc895312a42e84e1b8066338270cc5fd18f9385e0038cbe9c2b021c1d14e138522202a023c18b000e011c0474d679ace1e725e3c443178d384631f818a82c705dc0b146df823a1b7a707c12912ad3836186827a9c1716a42b24e098a7a13aa703c22b036e09d26b7c12d1add38160958bf89ba712446e941ed979e07b22a9c3690aa5304e1bf8c1289f313e42f04e0397b613dc2e84e018386351a6ffc5a1061137f62d18329061137ee05680d89bf30a4438f4df780820d2a612c033184937d62c385069bc304940724d69819a04741cf8de11bdd302e0b880ad02d9173630986691ad1166e2c8859a82cf0d9c0b345538b22136a231c4db09b2118c246438d873a302a14cc5cd0be1029603f83b70aa60e3414c80a498c710b46314df38b2211542f84df1822603d26f7c451073e10321e4c0cd08a20474206816b0792028a5dec5110a422ef20acc433065a05621dac44b076a364a6bac3b51ae937b6068839f07f1172e29a85910b9537a6221838897b300a45ec4c7f9bd231fa048c0bf020a02426f5c2d70fed37a6008812f022203ca6f3c58b0b0e10726f2c2110b4e137a6f1c09b052e15dc20643f58b0a0fd26f0c3c30145311607f80bb052231126efc327152d376e0948dda9b6303fc6d88c511a7137765f2864d1ad9310603b8c40998f01dc6634c538252314c2684ddb81fe054a6ecc0c1017627e22f5c5eb03c533a605e8ce89baf30cc32f4dd58e961ddc1cdc3130ba9020e1cd80829ba708ac2834dd18a321e5a6e6c129083136d607f8db185ae229a6d7c1030d9d020e04183b09b430c946b64d9f845e3252202c5b108092a76016821b153935b6117820304b9340e08a8d029a770b5c0f64c578926315a2e5c5cb089617c23a6c52d0e99318e1d58ca0816f0844631407f818601fc05b4d398252341a59fc2091905147e28f850f167d2f3628e852b179919862188660992b080c64a4d3388820e22683c0ff188d34162ff86451a8e094c64146b3845e13fa33ac6750d653406005809498df31bc22785ab0b62302c3244cfb873e) (ReplayFast.packedGroup 6 0xabc15081dc9063337c15486110c7e2fd40c582e703d10a1666f8201050920a609687fc8b2b16541fc481b99e618f2409cd450711201610486d080b30e74685403f80ba016401f8d08871f0e3c07b4757806a0d4c3ab47cf804206f45f3479d837a1c660e28abe84ef04a438c427384e609da3c8c52717790f261cf83c88f0b149c5e6451f8a4e147a312c01f0c4919860a686608ef311243f943f784020fda1ddc0811a45047608e8dee8447088c5e440b381660eea0a8c10902a1013e00f804e8ee302ec352410580f604146bd474986ae36623a0c2011a091cd61158c3a8e53017435c8ccf0336027a38cc4d1086203f405d8cfc8e2700840de804c8e2306f46c7470f97ca00142a5470d80422f746c646dd9ace13ba36dc20f031d11ce28b847281a7034c30846c798ca185235cc01119090f461e88a308d5b092418a81fa896712cc03742a9845a0aa466f457d885a15f2352c10b1a311a760958c248d270d5c01a8d99193631ea347c12d192e2f445fc467f8252154462884d08cef0c9415f4675869e34ba336c5b318d519ae0888c708caf14746cf4655888236fa326c43704b917d60998d6a8bdf0194009879c87530b5c1d4866d060512860da84670941178e28e8bef0b8b353c1c443cb8b660f2a1c8c11b18e102261c880b3011116f608c8451185a019c20486fd0022085c33b45a58e321c4c12a870c8ac30ddc0a240a3823a03341cf80a2850701ec0bb85fb0c52371a0a2c8a5028a0a0c0214285979e320a141c2831806301c441886b050a0a4443a85610222226c08786ec8347088c0e88481034516066a78d268ac3044c425455d86ba007c05f8798808f0024023455586be195224bc2910fc511ce5f2822f07c7193412d4285850a0a0c1f142ab98560e22154cd3f04b10a7e0198cde8087010c2e28145850e221a021c14508e6079c12782ab0552010c4338245045a21fc12782a9053e0cd4192872c88e705142ae8473053e0aac12781dd050a0a0c24b832510fa06f438782e70e21125e0a2855d08e6093c154829f066a0aac0ee8713037a220a239c24f05520a7c19a82ab03ba15842aa828310b2216c10683250e4611cc24b874909ce12322aec145049e0aa414f83350aba15541428c0310fe229419282110e82125c39185bd04360a3c44382d710e915b65e78b3e8aa303f42bf451386a63382264c437087d125e14282830e6e1d04177874e892b34fc05b44738e26062439b4287850e0a1410f81fa828b05142e2447182ee11b60118e1685b3009416c42898046323a0a2c14510fe0a2444543fd8522081c40242ad85ae1f3a144cd7110ba0a241ba834d1ae208941fe829f055a0a0c4438791113614f46ad828110d603644418291040e02ec3c242899ae20894433885d00660a2436083750c26226c60e8d5b19c221aa144c2850512049409380f910e90ff61438285043207ea0a2c14510fd0ebe42e8353112105164458145075d0f8e14882d70e690ebe1c283af070622d21d7c37f00c60e0c457414591160aa4156840f075e05141ba838506fe0ff41d283e3025221ec031887687fb22cc03188ac87c70dfc1fe8031053e0ab406c86db01760f8a1fec03110ca018c43043e390e6018c43643af851e0dd444d42d9850e0a24640428f8232212a053c3290b4a20a2050c0a10592029a140c1d1044612045e481a309b616d41954277922a0d6c48d427386be0d745b142678c62055211ac2d715c5075e03b8c9c83230ddc543413d869e2452031c063005634741d280c3027901e624982730a26170c33f40638062018c4738063136604f45fe806303ae298c01080350322057c535820700f207061ba8a8083230894543407980ce04640e58a1a80c72ff409e815f0062018c0eb80790382246c1a8815f067600c41b788fb032224720e0c03111e101e603c81d506a60cec1b78b7d15d6064611282070e4901e64de8d15157d018e5fe813d02be018c0eb8079006201f61ba891680f3129c03c837513cd01e61a980350176007c67086050c063074029863f0cf61a1c2f2884f06ea160424b849515762b9c0bb82670bee13dc11a828100fa01e41c4844108620ebc34786930d5a19ac14781c1031606440ff84730ada09dc033426797ea09060bb820703d5075e1bb813c80c72ff409e815f067600c4031835306ee075a031cbfd027a057c19d803106ee018c0ebc3e3119a23c427980fb0232236c0eb82250a7a099c47d82071bf1075e6e4890080c7018c0eb811900ce08944f641d7937a0cec4f682250a7a26ac4e3820705ae1c94394872106da14640ce833913e20cc42f74063806a3384302805317ea0904033806303fe08940088ac105b22bb40eb80f6848300d467086050c4e014c305801f02320ff416c82250a7a31141208a2887fb046407d8a9f143e0b5c36743e380ce089448e43dd840e384a120c291040e090216cc01f1582311452141cb82ee072a09ecbfd027a2ada13ec2c91bc509ee04383b084ef03ec04b4273806a0f72137c1291c3e13420dcc1090522084c2d181b884cf0a6c2bc832305360a4c16384d50aa20a8c2524263888614641c4413d913204f20f2c5191241075e16a81d6839701ec16b85fb0ca2075a09fc20702c504f609f803116b229f4489803502be0894571806700ca05dc007802b13c607945a980311226)))) (q (q (ReplayFast.packedGroup 6 0xeec544404d83822a1c20882251ab626cc02683810c422a0c4358a1b0b3b040c451404d8822089429e84ed1102010c53d8035082219e4544853d0e3e257c2ce847908fe0d4c010804d044a356c4d98185008a16b42d9856515160a6c1c3851905220e24405882b083e081c1b68cb714d61efc08c80191acd167629e8c270e4229aa026c225006a1a0c3438bd7183a2f6c693804d045629ac0db8275197207e427680130b3a061c2a6484992c610bc4b44721840e348238fc411044a356c33c81850776057c4dd806714de0464103829114361c7c16b8dbd10921c824b2c96503aa259a534c20708e123b601a8bd70cf601bc6e985e48cf310445fe8a62882310440c844d5864e35b2208c41114e1130619382608823130453d87cf0c0a18fc0de802103821044284851d0a5a1354544441194f6070426087cf183a1a1c0de818506a601141c4841106de078454287f503aa2a241c08531150610bc54544118f9e18145fa860306a61044544844d07ee257c535821f07062a0c21784cf151510461a9867b109e2f5c1c08a8308221b04310c38512bd135654583cb195e07fc10f846b1a8e29aa260cc0314c512fe36786790bb9125e0ff821f1a4229a20dac1a5096206d426a446d89be063417b826087c7083424b43bb80c629ea163c031097e23b2125c22f037a08041f141f58af60b1c12541b38366130431040b58a7e13b2058c9150062262a056c96f156a2b0c6938a9e813f14a46f4402f824200bc6ad409785223404236402f810200ac68180f30776052448580ad016202d466a809f03ea00ba049c0970006024a18cc31907020a523e7c3530f9d32b60df88f0927f24fc0df88f899430dd45b84c9d83aa2e0a64dc21304222aa264bc37516d532461ba8b18990b0dd45a24bbb950a2cf62188b7495370ddc48e484b86ea2db22e4c5c918190ac615282b08f232a6c05d8a068bcf1df429d884a87eb162c1fa42718bce09c23c2c59d0619147e28f8b310f222eea28fc7850a3e2cf2186c30d05c1320628e850f163d31de63b8233045e25f263bc985046e2b7263ac249062a317a2eec2031bd50d8e10d85dc836b06d41b14c6f80563242046c6410119011e00080468397081c0e542818a7a0a02632c10b19d919f600f867c988b00846224c5381fa314a62ac28f18dd10f6086843c879f08341e74c39935603fc4d945239872148c2868b5a98732d6428c8b82985f0de458f427184e2078a615c37515752a766e788f0846b08d451c47bd8f7a30ac54e823715b130ae4bd822f1301306658c8ae7045a2632609c327065229c224cc767122224541a78912853b0a7424c4be797ae19ec7014bdd836e02e402a4bd182ee1d5e0de8756979b00dc095806d179333d4623417b85460a5c0bd4bbd84e62e6e489836116a11efe1c683b08f7b2c8454e89948e731c9439c82f30e8907f600c81fc84af0c8428482570b49066e0cd8dbc80bb009c02e42cd82c230e2136c2cd04da0cd219ec7bf067a1ef259fcc1918a92cde19382031bb9210e2d9853f10852abe0958d40953b08b41198aee953314bc2764a5d8a6613b249cc55b0a9e0e8c205490b854a0a840a441a9843605f40d48a9c92030abc63a48f58aee0a5a167c201059d11360de802107cd0f162198d6e81330264226431186220522185c3c5061523a6193820d04b922d61128060812301ec04848b384323312457c20f037a0eb2456cd6709d9229608a887c8eb704b43ad88469147211c096807b1a4915c62b88d8c9137184444bc62701d106a665681a88bbb317c2dd8481062a34d212fc5dd04bd224e28b81c50939224624982cf845e0b3a443c22b0da7087c0fb40ef845e03ba348c2271ab515c6307806e899f14ec66143e387c60fda20ac21f1b9d0f9e0198d8d0c1e2fba1d6c51109390e2e1f384ce86171054185838b075a1a44369432b8ae20caa441c5cf09d9076601281d902cd21fe6b184ec90fb00ac2b5487b828a225243cc5c304dd21de235846c87bf00dc1ef4875864e09722b0c5611129215e11984b29003158443c44a38946196a2b6c22d0ada19923ffc4ed01c51bfe38a84ad9b2a12b22c6c311061e1b9201fc58d007d1b9601d80748bd317a40f144138dea1b9420986fe8ff72a042188b528f671ecc54080ff14791ece086810714351ca61168c9488cf043c08389ac86c7119c19b83630949161e11b87b28b0b0df41b744db91be0b5c47f44bf80c623a21c5c415071512f61398b568973073426d44b58b0a161c2f644b18902136a256c91b16920d4c5ab44ab895612c425684bd09722002258c4bf096212d43ff44bf8ff612fc42b46b98b3a1532287c1b11642143c58a41b18a4e14445ad401b8362006a048c01f072e024206ac0d51a61017602e86b918ee1ca2439c0d500820d946b94267824e0f5c133486d874e12446fb46df873e1b7a435c119044a14cc0c38c2909da004c3618d5e90cf04ac6964865852a141a0d6c23d03f1006e0d6801a8d33056c319869907fd06be0d7824c90c316cc206485d89d613b423f84791c1506560108048831b0654002818c8e332174557871911e9217642e8b37037a24e242ec1bf0386242a42dcd97179e07a20b1cdb50c5a17fc0b14859943e0b5c54f485580423802425c54f10952136095812714b9212e2ac848c90930ce418a8e0c855f) (q (ReplayFast.packedGroup 6 0x1c9c2d985c90a7e1ffc2784727844a111462d872700c625ec4cb8991040e110c28c853d10291c9e1128a1908862bbc103872694332c4450c8207052202ec11f4cc3806a0d4c62d800d008631ac2e48aeb163a2dfc658c51d049531ae6358b2313a62c84649cce118df35341314c6b98de110c5788c6b04962e1a637c713183a1a1c1c48da318d70084591851d037a1c4c1068b11143218140bb8aa7852238424a2c979001a251455f8043154e16cc227853b096a32bc65b8119144d2a9e4a28aa718bb289c6e288f0944f2b0c54f8aa9143e32cc55e4a1d944e35b450e4aa786a61ace5618a9f158a2af413185c30d161af4554851d0d6525164a289799586018c4b74945888a010c55f85c918b62a9c08c84091abe30a4272838312ee25144b689790a3a042422187c8954f078c553838312d92a9e62e8aa7065a110c3a34c5d8706253a2e4c4450b66352c29d8591096a17b41cc85c9195d2b5e5fa85dc954f2a9c32b8ad69837147464a41fd97f22f6c092822b03fa03e2041c08301850b161628292867f008c19f4bdd92de00c455449df93be2fa44e74a67864a1ba45ee815a94b7264c0188b1e940b014c04a40978046083404b49bb869e34ca04bc109012d21761a9885c918f2fc41198494913b231c031894081070dd404144f5817a1e5a068c06316fd020e0688d7101a2020c00684f507022aec5af891717aa2daa27ac00d182a263448b83531576008427a835316e22d7c42ec4410a9626ec1c444f5806e1a0c3438bd7183a2fec2a58ce114b61be4502408381a2003404183850a66299c55d8917131a00841a9838116d6159c34e812b0c22184c30a80bb0c4e19a435089e70ba2106437c84910b8228f42838db5047a2b9a041c00d008630545b682250a7a2dc444e8abb122e26341a980351836098c5b9885d01062dac218856702560e2430986150cd21a8420c84f50ba1020e04189e70212338468980bb0522181451e8053010e024c1ca83b0983700d4341868717ae30746938bfb19c22b9c51e88a513cd30560318b7093772f9c30140d186ea0342161c9530d3e263a068c2c301a200345af834f070a263469789ba97ab008436b42c381a200341ba82c294f72de434f8a44928706f46cd42c392862d7c1a78b7116322594161495d843e13aa068c0d112b929e62188bcc92d335346d140d1801a03444b4433f89a201ec0528629067e17ea43bc1e30a5a1f0a21eccf5087903461ba80d08aa721dc2a94a778a5a27c253ac99714df078c530c52d0e9503461c28b19131a299c06889e702122982068c98d163203445304a67886226ea068cb19157608344c6802501f61ecc2b5838101a22b9c60c8b6b05aa05dc095885a94c32f344ddc38116d525a61ba891716322aec1a98021037a0e041c28b6b1b7226324aec84b12ba0034021837512d1073e455802506d200ec2ef8c4b1b9e015c0e789ee92d32dc458c8abb0a3a25a44c689b797e208cc4d8c617086e071a4b4c89d004a0da401d85df1896373c02b89e7039f073c0cd8d09064a0a442c6873692cf009401d8c7100ae03ec05c832502b525963428bf516e22c6455d83f7082a2b9a4aec00d06ea250e58c8abb16e2245c451c51d0f9e06f4305871f886e1ba2362c21909d90b1e01b82c6892f00dc36442c7846e1b12077c20301dd064610386d0809b359c2a7855917a90036006804d11ce35c40c8400d94f60ddc00640f193662a0c03d83fc801b070438f8c7101f6371450d8025058e03c44af800d150d0ff66bc8cb4801b00dc03281ff074a300c1c08be114d60ff40bb8497004601ec00685fb0c56184c60b866514e9125e4d880ed136d0ff65308a6701db08b407640f183821c7c0128065058e03c44ae8a7707fa29e401b8496902731ac2d5838d080d0fe6284851909da16cc5914323869e10a44098cbe81db0b5c0968cd70c22189c5fa88a301d90c5614d832301320e741fc40f18322250c163802501e229ac1168665040618445fa824114c6089c0c38d3b14350906332861117ea08b412040f1804a087c2b58d5b030e03c42cc85bb18be32f418a848502f60932078c21f01f6356c5318965143600dc1a78a89136629fc5f8823300f6008c14886111af617dc0298a8302e6025422280f092cb286c07d8037151226cc5f885e300f6008c1488611083e17dc0298173012a03c66b38c1a81a3009408a808101a203c44858cce92c70344637495b84061a143418bf517ae2f940048bee92870b1c4af48a3801607a2440c31b182a0932310cc9301d10b1e0268621070a0b1a415ce2503dd11b623781bf08d918861c283770c411cfe148873e8c43188438f8415150d1c7e02688e68ba70b5c2e94621809a070453588e70c4231c407d8dcf03fe371450d803b004a0e94544871f14e1202e3158de08e3f08bc28e85dd0ca2193c30f865904b6298c4d981b700460a4403d8c5d00a919e612883028c43300c54344658a7632ba121c24308232f8c36943fd94ee300c530404d86ee01321ddc5891be901360e0804d150e01141b78679030a104453d8353044a0eec03583fd14ba329c1c085b5091621ac2328a1b02861b0c1728a830fb229aa1feca8503aa2a221ddc411044a356c022836f0cf2061453d83530776297465385b509160a6c23286c3070a256c1fe8942877719e42088a7b12ca) (ReplayFast.packedGroup 6 0xdc0358b210e26180c5eb8bdb045610443de41cf86a600dc56180d1044a02d46ad8ac5192626f2068c03715522fc41d286131a8626f2057c00d015e073c19f80d10683264c5b2891d074a37141c189ed148619fc5bb40d1932600d41a9800d1706018c0688b1e867f02bc56041cf815e003456089931706018c58f851d039e24741d28b7d002a27b41b48c4b1b7a1cfa0e7cb1f11462e0a068c7130c0e1bda01cc121007102be00681cf015e087c6ad80d1067e16cc26784ed0a1214fc1d883411b9e246a266c32519d10d061a98da506810ec62208431134a0e0c5e2433f801a0cfc1d88441069e087c6ad841501b622fc466836d070602f422e87928763105448a433f843e356c006804506a600d401080db067e1104060854b183a1a1c1c4850909da16d414d836d0f0e1e4c3c6840105f61e0a19fc00d16d2262c221865702be2c5a068cd5b157e133c5618a9d15720d3c01a8246815f073c006833f01a216cc39881ff044a13dc1d88441069e13d4012864b074a371401d838318e203ec53d80af163a2dd45758db1148102be1a7853b09d21b5c1d580af0a3a1a7c51840af8eb21d9426680af00a91b5e51f8b1b15d227a41488325075308bc1d444f5923e246c112800d0a760e9406d8907119a0db428e84f4876313dc0688731044a003448a864b1b8a0e0c1d844f781a21cc411281ff001a0d4c01a80210e8a11042a586d70c0a180c60e8bf50cf61a1c2f283890ed21ffc27b8c8315b11da6022800d074a036c022876916f11d161128b67074a1d143028bf5116d1e2e2188db08e63373c3c587310f16356c06d800d06a600d401087ad0dae1da45bc8063131d1da62d987688f5b2d9c031898a8f17356c06d800d0f5a245448f8907123623ec466851d0a76080405e878a8f5b00341a980350f5a008446286d7102a2de2462cd5b0e8a18145fa88b716cd1bde28e86f6916f2b941fb8b168f5b356c06d85b3001a1da62238d3d023200841b68769088203043c9476993ca2b940e58a3a8e8b00d41a987cf19c22762068c00d01a208940f1864b070611743a0874708822f1a3a0c32506522c8a325c98b069e26044ca851d1a661a145fa83f712f50346068864b1ae21cc63938063123d1c9e6b888be8c9703446e7864a8d6726043de897b1836254a325c91f09e3248447d89070a3205dc59b40d1801a0344112872687632d845728b67162e32cc51d40d1806a0d4c00684f1076203444c844f1808a356c06d803506a600341d8853d06da13c44a38995132e262c05e8dd089e3018c4f78b67099302f437043b19ab631aa19fc1cf001a2afc1d8833f153a089447884c91b8a289a264c225088e0e0c4bb896b12ea09244b68441045e1cc219fc0350992089419f8ab915862aa455e851d064513261a980450a7600346ad80db15862ae44bc836d01822aa428e8796876300341d8896f153a08941c18c5c876300341a9833f12f21aca19fc38312dd091e55c8ac5137a31bc32541cf801a073c10f8247067e133c1d8841512350ec610f85b309da14242678043016a356c1a9803507620d0460e8687167a0e221a0c03506a61f3c67089dc867f00341a084c9067e00341a084c9082a0d0410f8d5b001a247c48c88bf124223342e18063182609bc48381e311b6042410681190f59132610f8d5b0706111402c89470536265c45f83290522110c6b881e310490d0610f8d5b001a010c1a980350762132427883dd06821ffa1eec03506a62c8c1318687183a33844e943b1843e356c1c18141128e0e5467080bb05220424302805301250cfe2218431082a24f20a0c44500b20e0c10f8d0b0c9216b46b3801903060ec42b282b9056605046f34247843e356c55f84cf137a2b0c562841511e20d4c01a8c92839f00344a283dd067e16cc2278741039e10c45ba85910a76263c3a28918839f010c00680b5039e113c1238991163a1da41a68aeb123608bc012803b17be1cc23b4c51d116e0e223a0c0b5001a0d4c01a87410ed210c440acb1b19622ba23b4c0b5048e1ffc58e4247816a113c2d985910a7617cc2f68caf062611e419a82a3094a091c3b5876909ee1cc23a0c021016a2c84389860b183a1a1c3a0843116f11d061c48509195e11ac3a08aee816b16cc11280b48e8b0da46e785f3189609b62c6826c867f0f74006833f1ae2132448f8063117d13261128d5b06a600d42648063128e338460e868704c6265a264cd5b00ce27bc5bc811904ee291219fc3dd001a1c9c19f8341888610c45bd433f8086073c1a08b23120e2c7458d8ad903c6304c1d28dc506d205dc3a289d3067e28c21a0c51d116e0e241a684c912422bc41d28dc5059e27c452383410d6f008c0e544c9865a2314264864f17ea196435b8815131e1ef463e48159896373c0db81ff04c113261fb881512f618e4625820d0991231648c88fb045e0fdc45dc63718f922de342868d17ea18ec1fb881591f62bac4bd836912cd073e4ca8b2116fe073c48f47ff8e2614746d2472786a600d41d28c6a89e32c842788b870caf25a438944f1888610c45e543dd801a316c27880590536195c1128cc51ae2089462d83831196231446488bb116e146429e83dc8caf010c39385c90cda04645758b7f163a195c5204727888a078c1c182490f7a265c6098443103d01662da805889e300340218cc3044a))) (q (q (ReplayFast.packedGroup 6 0x28ec5b385dd15c9154e28e852d170d152e5748d9f147d13e622084cc89af2f6c332822b09ad13d620c8082888f043419286668833300c061434198062df2181c37503ad0b0e522851d1461075e5b8851d163102be148882c8107020c0578377070213d400681d70586010c18184410cea2dd45bb852f068224646b88b1b064a111c4f484cd0c6210645eb83cb0cca11c610f8ae8888f0c940358121005e21f451f8ae901fe08b46df43418a5e19d444f834f004203042a58c250c06049409388ed147e046407a80f30632167c0438c0d195d0c0e01b806b16c22d94218812b1c0a184c30a8c1d18660c0c48a8d71162e311c69c8109147600bc4f243038f9e144c58b89e5044a356a161cab90cea2af20ebc38109ea00340eb830309f2154c5ea82c3049e111c27b42c38aa62f541a0834f08820e1429788bf13020094161820d064a0464017856b099225ec266863314ea18fc657846b08e1154e1c2898e89f30e144c5428995da24740bb83a51b8a27b41448a4289ef296c48e44f586ee02d2264cc711199091e4e98a3104ee2c6a05ac00d048e0e9405a89ed006e0e045bb8e050c22184c3138c1d09a2144c5218dc5123912d60848bcc816b0e0426480b5096a2dd470286110c2e1854313863f086e30cc27a84f71ae221ac46984d111c113d629883cb195e07fc10f846b13d611c457544b5816a010c27a8e050c22185c30a8627086e30cc18a84f71ae221ac46684d111b50c5629785b3089e12d418a44f7825610c427b87410212055a27bc12b119a274c4f884f7004a33e407d856b11d208b44e344f794ee274a27ac52f0702010c48c889f1ae22c6c19284190b66113c18a4419963629bc5bd40b587020d4c01080b516ea1a7405d89ea816b00841a984f5086204ac702869d1b7218545eb80bb037a30cc35086830832274c1c480b513e221ac61c85db02ad13d62978353070200dc4f48d130176144c51f8c250c06046409288ed0cda0a5464444c9806e2af44de812b1c0a184430986150c4e307461984d1143e04643368ac50a2623c46b88aa9067f042467c4315995e313c23c85c7071a3592123c1d7074a091c19f8315088f0e143934315801a0c0c1c08043070a14bc434898f128e260445f843106d20c941488a75089e32bc65b83150e75091e00683a5048e0cfc1c08385128e21ac1eec98f04ee254a123c1d7074a091c19fc3851325091e01a8353048e0032181c3851321091e1c08385131e251c4c0843104ee195c4a9899703f3046433641d7870a25ba057c377015d025e1ca8096829f084c14881090f5505061928c52815f020c00680af006e00e45c181411582075c0a78be90e422bb20a7c14f1239079602983bc83af2b041ee8b1e829f00841818b64828300dc560814f123a00941ee8b1f17d20504032414f806e0d4c2268021163e07944f68d1319c202ec3028603183a30940298be70d0e04941c4814f1486075c34e8b7683af0464222864903ae03ca0f2c02b0242356c2b7814183fe03466908aec8073020c057800d0072050406881f9044a35c46ad80db123624541b688cd0a7a11041a78675017a24643c98797088e07920fcc037048e07e4012833f08820d3c2f1872115b2087c1fc8187071213d4518433f87ba2c5a0fcc90703f22452123caa9157207e628e8bf11a9e26ea068c00d008a0d4c06882251ab6036c0fc8021060601141b6824686070d4c6718d4d10b9091e01b89e516c6338405d853d0c062f9c3cb41f9844a356c1a98045006e2ae4123836d088219d40608793088e2af2068c353008a00341d280db01a211341b689d309922c5a068c35301a200320a0c00d028207e46b8891e83f32b0c5b38b210882083419283a513de02f4148810919d218cc31880530cde2f5c1de830317f62fe403b82d50e3629120a0c3530281073e00981868283011400683a501b62d9c060836d0dc100e60578037001a073c0fc8039067e35c40a0891a89eb353c5fd4141808635c4112806b0a7a217c39088fb12ba13b423c85ad071a05041c3433f801a00e419f83dd16390cfe006803900d6010c1d8833f043e13d401286a9030e03ec3a083dd164628c42218bfb024e36a227ac90707bb14744db433f807200dc03582490f7a2f6c30b86bd067d0ec62e48386867f0cfc221851918fa078c3a0881f088a1c84574433f95e22c8c1008d2080732dfc48f8d71004a2c8401c821f0ad6061c26780fb148a2e1c5fd812708862f2201cc325041a0da401b806b0f7a2bbc5ed81770552184430b81b70c7e10dc01c874d04ba27bc5c385090aa507e655f88f1158635c40128aa90a3a08cc5f88617064a10dc12e81ff0d52061c07d8a1f099e36fc2218ac4839f02bc01b800d00860d4c0e78021067e02d41d883dd044a356c1a9803709ea338405d8603183a1a7461287990cf62f9c343812504563234131838903f20e9c5bd841f0632107227ac9f113d6110c13185190a7a1a2c34184ed0d462f5c33d85a117b6174419484f887bb08946ad802106a600dc1ee89f1138e160413143dd99c202ec60e8dbb0d0e098c57843b1844a356c01089ef11562dfc1d88d13017614f46138a450d3a04645bc8445196d0ec601089ef15de344c67080bb02ee29143028c250bee0464663433f86a600dc00683a5067e11341ee872115b2087c2678b1c867f) (ReplayFast.packedGroup 6 0x5e4022824f0676020c0e284a703c2160a077c15101de300c521415181de236c521802502f20cec041800d02a2254c01d8c71082a0e1407d81ab08620e0c51f41ab8a5636dc345868d086e18ec1928a671439054601b82c10eb228fc1c08a4481df05e41b184bf01de054410d8c03035505460bc8363097e03bc19d800d02a2300c576878b068d05460bc8363097e03bc601899281df0cec006808301de05441848347082a0e0c48c430988620f54268415181de0cec041800d132614ac10f896f004606fc10682910dd2196c31f8151187a062a077c33b0106003438683090676020c295800d070a0c2c561849301dd0c2e29586e086130cec041852b001a03f403d88fb1b9e0e140ff8a9f15de008c0df83250522124c6d9865b0cb210dc02986270cde19ec2fe868b0a6e13ec1de80950612334404f830a8e1b25ec295896f0dc306fc33c44bf86c605e425f805d180627b225fc05d119a00944a384bf17c227b225fcdcf03fe0cec041852b00ba271c1c289bd112227ba1b1c179067600345fd81270c22189c29b833b02f200345fd86130cd232341d3861518661844313812700ba12fc04186e1064a03fc683876502a6107c22184410e1a02e43ab836313d51d5e5098a071b26285a386c05d138d1b8660188d4897f00dc02e82c10eb227bc1c089e882f30ddc0bc8a4303ae047c25f8675843e019a25fc4bf03ae047c66e81790cea287c36e8a288ceb075c33a811f19ba05e463c805d13520e143864675897e075c08f8cdd02f2254c51484c5143d12fe0eb817918f2236a0bcc17903ae31e425f86eb046314ac253824f0676078447b8230897f05e425f81d7023e31e4253833b06de040c379458f806e19943b488f0897f093c0eb8c79094e047c66e81e106760dbc02e88cd038a1c520bcc1d70dd61b840eb811f02f212fc00a838517061474278c1030df512fe0bc86e103ae31e448e89931582007c22687570b1d05e637081d7023e31e412781790706106c10f838504be13c454f8ac310b2040c25f44f1806a1b745778ae919a61ffc2178af084bf247c4788cd309e105e637081d7023e31e40bc856b043e004c0fb822b115a142433a896f117e26440de80350f9e14bc267860b132a265c21b86bd09fe097c3ff467583ae087c08f856b002607ec16a81f704562f6c30886271b5d05e6370807b03ae31e40bc897b0f0625ba0bcc1790dc201ec0eb8c79006e19d4332861117ea1c5c2ee8ac28ceb2a7c57788fb0a3a19d20bcc6e103ae047c63c817912f625bc03d8c790f07008c5e888be82f30e043c18a9f0cca2f5c55e868319a605e45624783806e01ec011828d00462ba43ab88fa8dc3075c08f805d0dc233744f646e180ba27b40eb86e1083631e402e821f070a26f4386c9c7119a1f3c3028bf507ee27ba370c05d128e1c3402e86e113d91d5e0de88288dc3075c08f8c7900ba15ac10f801303ee08ac3708bda8e1b075c63c805d138e1994370c613183a1c3233cc201004636cc14882d702a2196a069cbfb024e034a339ccc10c150f561ea8db68487008c01b81ca83d3007c01a81ca83af0dd451e805d13ce075c1bb80eb804a01ec5b78d7118062f840328c7116322aec57381ff01f60a4416b802302ee03ac31686450bfe19cc0c5867903d1075e1ba891706ee01741ba89e7003e00d451e8b6f03ae300c55d804d03962b9a026cd1d0026089402685ee83af01741ba89e7003e28f403d8b1903ae2b9c5e886e083af28f402e89e700f61b8458c805d13ce007c3ab81bd0f9e05cc30586030da610dc5eb822b17b6263412181d7041a096a168c023004a2f84106829105a228a23b4c6110e2f008c6a8470d937a1f3c46645e582fa22b22c1c36f0e290ff601b83fc853b28246b888d0851b19940bb871684ff049c5fd82d7113508c600a836f0fe905e62178da2815711340554175885e195a055c0210e2206f438686050c061ff413f817902ea18fc5eb867b031a2f6c42785e5051a08c42c180ab05391d9609382d701fe03a23acccef08622f5c3418db68e8b048401588b5120d1cfe0908cdd005615ac54f473b824200ac2b588fa80bb0e9402e46df8dbe0f261e4814b1ad11b7600f817704021f3c0de8aa70c091a8e10f8be30db9199e10f8be31159032e0888cca80bb0cec01586670d460d341a884f502361cec065805d00c11cee19d84ac8d471a8c0158d1d01851cc610381771a911b5e01a85550c0a18fc42a46a381860dd458c86e106761b5c4c68c07001a1a8c29581bf0dd210dc3458db708620e0c5b547278e2a071465645eb867607841b7873106760034295872711e20c940e287ed0fea17ac3f747319552339448347278a5606fc37446d78dae030a38fc71f0d151b5e0158d1d0dad1c6e11e81ad033a141a37bc12703861ff236bc6a306ea1b5c370cc0315751b5e58c852b006e01ac01581bf041a12cc60c856b114a046c0e08a3d0dd234fc5fd46a386ea199c5b6469f870228fa33fc375131919d6226824b12f5199e19d84a7180e13d22cfcbfd0b3d192e31380e48b3f0034601859e8b8f0ddc4c9459f8b8e181c600837715da24745c1859f045e00d4640865d192a26ec60e8a4316ca144c67d89ec8b8f30042e3860786ee2c7a2e3c68b086e171a2edc91d13da290c13b8b768b8f0ddc2cfc32515da2e0c6408d6c8b03)) (q (ReplayFast.packedGroup 6 0x46466e805d0676020c63c8cd30356085429680eb046211440778b7a8463017402f809f0232337407584091abe01dc578858f0dba2b1210ac05f013e00dc08c8cdd0676020c0d58c79070208540ebcae90cca184c60e81d6842b017c04f811919ba0cec0418cd318f200dc10a86650c262f5c60e8683071210bc0ce4215806e0c8c02f809f0232337419d80830356334c1c08af1085e0e243418bd70cf601b403785d1024a08ac24880f301ea30a414a850709ca14bc2048451160d0796217838883af24643898abc833b24843898ac481df00dc07786650c2619a465f8ad5098a24da077cb090d262412075c9c511ae13144e840ab80be027c6e280aa81ab185c116864c8157017c04f8119015603ac016806900c207fc1bb8b1f0a56247406a8aec81d702ac1bb8231163d02ae055805f013e046435540ab80ba0ddc4f68b1f123a02ac5c1844d158102ae055838116ee1a4c5b240ab803e017c04f81190676020c2288407073a0e645608015037a1f3c3fe8603024a23b407980f5041a140c2df8019015611ac23440b38bea112409980f5016633fc20e405f8832017a06ac1c5092d017e02e833b01de0d341a98351069e13d41ba8abb13ce245c5b68b5f004a164c02f80d5131a2c640db837716de03ac0128be10cd628a41688bed0cc903be0ce837501de027c4c68c7f070a30520cec3751632027c077837503ae26340f28c7f06ee2dbc1c28383067600344b2819d16d5079619d809f01de0dd461581d7131a31fc00684a703c21c641bb8b6f1632129c19d836f0a561fd448b8ce503aa30745b88687070214c43d08db683af03bc04f833b09ea31fc33f419d886236da077c05d067603bc00684f506ee0dd45b781d703ca35c455d819d16e2345448b41e596320b045b841d7867603bc27a8377001a0dd45b7805d03ae0e046b88b6b00fa279c05d801f0d39075e01b8b1907021d645b5419d9416075414e40ef813e04440778cdb018505e616e81fc81df03bc04f8111192205e4061856b00261b4c1158bdb0c2630743888c2a82f30dd455d84c515cd03be04f866b00f9027e1bb819d17fa08540ce80ef013e075c02e833b02f2091c6ab81e504fe0032123ca2512b226bc01181c319ca057c3028a2f0c7e05dc148820703150796253833b044a0794653838512a211ac123894e82f3067404f81d7067605e4041421581de027c02e833b042a0034144830904ff09fc4d543098676085400680ef013e01744d5801f01761a7434f4289867608540068309033909fe68a8a44848f081c36b4215833a027c0eb81799aae290a077c09f01de075c0bc819d042a091c6b8803112b1091e45c838500c6239210ac19d17fa067419d81d701de027c0bc800d042a35c45f482891449085604f88da83cb089429986c309421c6a0cec0ef013e28c20bccc79023e236466d88e2813f0ddc0bc819d048e027c0f2807b01fa08540188be913262fec1fe86110c26189c334876507be2c341c08b0a842b079404f8247033a05e40a6821504fe227468a8b8284ff05e404f805d0702176a10ac0fd00f62fec68983fd0c2624ec33483df070225020f2c09f048e06740bc80ef00ba079446a803118e2277c4a680fb04fd07960a6805d03ca253403183851429079602e8bfb0c22184c3138c1d0cd233941ef89c3142a08541c089cf1b6a283204fc30b00f6091c1128d71033a129c0bc814d03ae0cec1b7809f065e0d1c5fe80630e4a0ee401a8513017618140f289788773057c47c820712050d1e6b88225013e0d1c1b1cd1513290d1e6b88225013e22fa197cd71070a0e041ee88be813f03f403d8bfb1a260ff43098bd70cd21a0c1ef809f123e0e041e5893c8617091c0bc814d00ba0c2c197894700c627ba197c385128d0c2e0ce84a7048e35c419d836f044a05e40a681d700ba2fec3098bd70cd21a0c1ef85d1013e12444f7806b0a660e0452e83cb0e36050c17289d10fb22842123c0ef163e300c0bc80ef048e03fc02e89d3155210546e48ad8848f05e40ce805d01de274c4838d15048e0e04590419d82f20674184c33b029a2ff4041419d82f2053419d808301de300c58f4179867600340bc81d7023e03bc64c8cdd163d05e60eb833b001a047c0bc819d098603bc58f81d70357087c20d419d8356040c0eb811f18f20cec0ce83091aae1bcc1b6845106160b5c3778c1f065e0ce2185c97f07062c2a184c0ef03ae0c2418581e912da0e0c558430b98f224341c188bc833b06ac08181d7023e31e419d840f061630b46ab800f0de60dbc1b684510dea10bc1a382d70dde067460f8412868f25fc5878139070a0ccc2a0859a8617075c077830918f2241c0f48aa8861303bc56c41ab820601ec0eb811f07fa06ac26180ef163e075c08f80ef043e15ac58d80131ace30820d5c10300f60ff40eb811f18f203bc02e833b03560b5c18486f30dde0db460f833908a20cba184c2d7020601ec1fe803700d60c240f48ab118420e0417282490b0e2aca184c8ef121a081c6908381121d06ae08f8ad91aae2a9458582910ef230843768575053505e602e81d701de0cec00689ed1aae274a077c37701dd0546253824f06de078439340ef82a203bc0bc8c03061206ac521430981de0544601804502f20cec006805d0706176a0d5c33b001a06ac1dc8992835701744f6415181de) (ReplayFast.packedGroup 6 0x34ba0fbc039139628b43478afe8153300c1278039067602a40128c03025e2f8401c81e595c6090455b41d797b6004c4434171807205c206ac0d519bd074e1168201096506ee259822d15c5069e0df803719be08b430886130c7e19a46a384b3096e12a20bac4271b6105c609e81e106760dbc37f415d8e82377c53940a986de12b4054813d827a244a0a8c203041a2a8a09ec79d1662070c556413795c6080c58a412f870a00e44c440f599fe17c2075c3690b22113c6f640c78022069a059c52903c902be38f8388815b14cc11e821903ee0f2c2508082813f113c4304083847a06b41c0886480ff01ec081809480eb031c09b8d74802f086400b405f86620a6200bc07f1c4208ec00b807509da04bc171405d85220aea01cc03917fa02cc1bb80af007203ac02e806300ce08945c1405d81d6017402f803901660ddc19d80af001a020c1a88c71094e0dbc04f80ad117e0d8c4a340eb80ba017c01c80b306ee0cec057800d01060d4463884a706de027c056838510d6171a056cc71067601ac07580f50c262fe409280f3002215bc45a80ad193a247207acc1d0cd205744f78e1b123d03ae01b8c8718e221ac48e8015158227b45768d9d003e1f1c67281c30e6102ce02f833b023e04640418351013d02be01c805f18e20174021809f06a623c409e88db119a0a4422881030dda09f4036c2c502e1010e616801100ce085c2de80f301ee357c098893905c100e602f805d067600e41a6835306a20d3c021888b163a241c4e98b1718f2003404181d3021201b4625898106ee2c7c1d88cdd0b322c8c3a081190f7a110c6df8a3080db010c01c833b06a22c7402f8353120e31e40418ca30c0d010e01c8351069a017c02e833b00da02cc63c800d01060ddc0218c71023203ac01d8bd90681010e1bb805f00720d4419d80b318f2020c006806d069e017403580f501f604640a887bd015e184430b862717ea10dc0ba80430b0105d628e82c30eca2bba021cc79001a05d40218da115d5010e63c800d02ea010c03583251b422bb451483b11b7e110c578417595de3254522415180d602d45bf8b7d13d629045f88c5f024e01ec30882d50c9503d60348cdd04921ef45c180151b3a14743db40eb932a1acc4c880b582fa086c01281d3034a30d4241829702f60a8412681f6816701b401c835300be0cec059859f023e337454d40b380720d4c036833b06a2017c041811f06ee247420d821f04bd01b601c835100be0cec0368c79001a020c1c280b30702328c66e899116ea03ec53c40b380ba017c01c8351069e01b419d8c79001a020c1bb899313da36745b28b7d09ae05fc30883250c4e02cc52184d107e502ce00a88a90232315443b8b84815f2fec3328a2880db00e41a8835300be017419d813d10be246c1d788cd00da13741c083150a5e328c05a8919124223c408f84510a5a10bc65b84e90b6a02ae14d80ae80db00e41a98a9a8073017c04f8dc5016601b402f809f0232017419d80ab19ba00e463f800d0106274c4838d15164100e601c806d130102ce0368039070a2602055c60700db017c04f8dc500be027c08c86ab0156017c04f8119067601b40598083094e078407585470b66102420f8db70d161a1c21b8c1d0bd503ae19d84a706de14ac3fa81bf0f3a23c2059c05f067631fc0dd80b3070d01b604f833b00da31fc0a8808281570e14055803900be027c08c8cdd0b8d02ae02f809f1b8a0e1401c805d070202ac4a3898b131e1a4c45f40ab813e017c03683810072046433688bf12de00d44cb8175131d01b62e3803980be027c08c833b0156137466e80eb00da03d40128c790ad600e459084930a2a0b1c56c40f580da03ac02f809f023202ac66e84dd00ba0cec07a800d03ae00e207ac33b00be027c05580ef01d604646698b23048e2c6c059c11919a611246108779026602cc2d680f506320c3420e83e102d5091e03680eb085e091c1c485191641091e01b806b0d062f5c3de806e80db03ac1c08b1b00be027c08c80ab19ba0cec0368c790106003407580371a5e08c458b85290cda2c8a118ccef08621712036c0eb00be027c08c80ab19ba017419d806d001a020c0ebc4a713a60dbc08486f280db02ac04f805f070203ac08c8cdd006e0cec6698b2303ae129c29481e106de08c43418bd70cf601b403785d1024a08ac24880f301ea30a414a850709ca138c204840b071612aa0ebc09f01560e0407581d71636017c08c828f00ba241c58e89d3111a1a4c58b8451033b101c2048cb70aea0e640ce4231871208562178b1a83af017c0d580aa833b16b46af856500321ad2075c05f013e04640558cdd09ba0cec075819d004a31e4354856b007207fc29582c115de125c0df8ac2833b03ac02f809f023202ac66e833b033a129c16081e106de1c5425381c5127d067602f809f0232337426e806b067600e466981bb0aa600dc0eb86650c2e184c21b8c1d033a090426a8ac283af2bbc54f844d11f506ee08c821f185217d41c340eb80be027c08c80ab006e0cec1c080eb0a56075c0128c790d5215ac00681ff0eb22ba4332822d064a06ea0ebc0eb0156027c02f83810232337401b833b01de075c3ac821519a600320ebc03703ad085601b82150cca184c5eb8c1d0d0606742178db6842b23ec54f817515e103be08c867481d702ac04f805f0702))))) (q (q (q (ReplayFast.packedGroup 6 0x278a0b8cbad15fa27ec0b88a50836700e447988df11fe090c4674083807200f41128a5d0a66329c1c08d710676355c6ad83cb10d6020c0a8861100a6189c0ce8c09034e0aec6228a38834f27f44d68db51395067650d88eb14da2a444da817185ae01ec3ad415197f20c2c01c827d152104be2198c48822f14cc11e82190e3606b427681171c11020e0d68083047a045e35c81b304e900f66018039162a0e0401e81e5180e1be401e81e5052e04bc01c802b070a25844d08be1022d04be01586f917c20c2401c81bb020e00dc09682350c41045e4ab817512f9028e14d857b0b6a102a043c6810c1a1c4a01ec12f00720cec01b8087155a0e045978117007a24240518b2d0d260e944eb40a38232223c445866d074a275c0518a7302ba078c08486f08147358410f811908a20674051403d82322cbc447888b00d631e401286a914e600bc2b581ff025633bc4eb8add0c221854011871702120a440bb863f186601dc0c5857d01e603dc6af81b7165a242c18b8409081630dc1f4803c822f00e40438381165e2ab401b806b146a32d430886130c4e3074334811712120a2401087490a5e2cb43338add1b6a072c53986df13ad045e63c8a7309a2275c6da812110fa2b72043c039022e05441c0808702e224b45678ba5004206f41ab81190ffa13140928aff01e600442b54171806e01ac01c81a7023200bc0b841a7806e00e408983a502e305c40eb81a71595075e01c81d70cca184c33487491225075e01c88ff0d26272a0d3c92915f60d044fc41718072087c2b58c29003a03cc0928bf90c2619a44898749159606f43b187fc810f0e0401c8087159e009408c856b04822bfa043c38100d600e4335802f010e29944df81711595021e012818703fe00e408c856b00d60e04017808704762a4c5d389ff02e310b425a408784be16cc232840b08fe0e8c2ad838f010e22820a8c117007205c41c081a7074a05444968ba514a62a444fe83571a25054601c838100d6050c185815117f2087c30a83cb0e0630cc1a741a7822e05c41c08039023e069c4968acf174a00840de83571b1a13143018aff17ae075c2b541a7822e05c40d3815180720a3c0a88322851f00dc01c81bb196a184c334828f040203b2147cafb0e9223fa0ddc0391471069e08b811f07020cbc297829882e3045c01c8c79034e0c2c5fc86150d4210540a8817104820c8a0d3c039070231e41a8417194da28b46318afa822f06ec1c0828f022e05c2051c119027a078422880a30fe610241ce8585095a0a6c3f487a705ea0bec17687ed06b21e143f541178072045c63c8025023215ac33681510576097c5d989fd034e2bfa147c1bb070201ac01c8319023219b414786f91a3e019c008815d03c6087c07986f11abe242c3a7829305fe1cda147c28f023200dc01c84510fe60e942048399073a16b40d58d5f003230a427386b5071a0b8444288890682218a18cc52f03760e0401b803906d2045c18c8acf116227f418a8c79004a04645dc8a910ad6018419681e315fe07fc1488109045a0aa43dc87b5036e0cac28284d8863306ec08b803918f2009408c856b00c219b40ff825f14ca2b4c4df828d886612d212fc03904be008c4f1425f806e00e412f8bf90c221854619828d02ee08b42fb885b060301dc6aa428d94da272c19f8b0484bf00dc01c8125025603cc5368077051906ee1c0803906320cc409e81e100d606ec0a187010616097c5d941bb86760cc418c8039027a078408f84ad06de1e9c0dd81ff00c2004c0ff81510602359c3fc41bb867600e409e81e1006e0d641a3850903750d6610f84ad06de1f92198c381007231e4198835194a62a4413e86110c4e1d9420a8afe869f08345118a6515a603fc67c4331807231e41858bf90c22189c20a834e86470cc45114319870200e45aa806b07020c642978347028600e41858bf906461844313834f94fa28e46da8ae2868f00dc03580390dbe047c1978913156e2b8c4f1834180420232198c0ed15450cbe10f856b002622b218ccc7900d600e426e832f061621ec18a8318865f01ac54888b114a60c54093831982860c62191c319043e0f2a18cc15d03c61c1a185c12b181d0a6601c8b5114720c2c5aa803705310c2e1aa8b56861300e45aa411d86ae0d645d340a386de114408e80a3019a0e7c2d9859485c321c4437856485a329f46778b54811b06f466f8475011a184a14ec039122629f401a86a683cb00e45a9812f0072079458a829d00720b441c08b550d1e28e2168c0a9053a328c01b852f00720e0415d824702220b44571821f12ba11fc14d810f1b550b4601180370072337c23a8613122606f4046c08d00910b1e36980130ad5079609780a90072328c0128be103ca2c52161c09519b2371a15dc039156d0a7601c89e28533173465a40a981520a5e01c8b52851300e45988ce51211097e01c892d14a62b3c548802106b21bda054c25f180e02a213fc12d0c4102a612f80a9025e00dc01c8a7d044a301437c80fb1472049c31082d5035a08d213ec037007233bc5fd8a5284bf02a4097833b1ae20dbc256803904be08946018cdb156e04440268725040e2b8a12fc03700720e04123c9e3122629f43b88b54815302a401c8b14834f008c0d3423b807219ac1c082470046069c57d8a6d04762bfa123c03913f226d44fe823b86aa) (q (ReplayFast.packedGroup 6 0x94412b825284a31d2c1288732835f31d40d742b38a2e315a021c11100850ab610e85e48533158c14c429784020a5a08ec3530239032606483b48533155c3df42978a2e224214ac03d197906a601681a8851f146c59b41638412058a122c2b7056609141dd427d8ece2442129c2530e5909d61ba8b4084cb0034546403d980600f20cec327033906ee0dd8b4084bf0c2c7078960842b07944c78a83024e28fa0f2c30b12be04a44a941a796a610945aa419d9066209c177883e82a3085459140ed81da054441782f31079054617e82f9104903b6403881705ee203201ec03d03c902b601981ca811b00cc2b8403d811a00f41be8ab4811b05441be803d1222069c046852f070a0df41c0803d015a03b4333825f033903b601e837d034e13740a2808d070a02b4010852f023203b43b38b13130e083418a8cfb037a00cc5a780a313c209942968e1281db0464056802107020e145a38b13037a261c0198db90ffa09940068125016730a46b540ad8702355c4358225001a356c5a389e104ee28da046c37d007a2ad41be8151007a24440a8803d034e0df405681e1070200841c2808d0166070c1af8275165228cc414898281672e74526899d165608340de835901da2be2046c03d06fa069c1c083850042054405681e1023202340e1835f016609d62958b47007a0dbc10681d70fea14c45a740b386be2ca44c18db91b1a003460e8cd30d0e02cc591408d804207844ce8b2b041a00cc0de8359074a2be404689f6815b0e046ab838510d6089452e80ad001a050c6ad827d124e2374460812d04e909f6010827d03862d1c147835f1b710a3e4a4827712a90a2610180ec850702ec01986a484fb2e74526827713ed09d646e88fd040e0b94156426583fe087c5708177045a20c20d3c37d034d08f610f85ee808f191430f8046843300ac08a806083cb00f41be8b4083af0c9c21782ab04c107260198554836728e426889e282a30e140a841ad81da2b8a0b8c6330c62189c5eb8c1082a30df40f2803d130e00f455a81b302a213740a281d7070200946b8800d007a072410f856b153205c418a8187080206b40f18741028608643ed417182a206cc1c081c9043e2a64297895d08fe00942b580fb1ae200f400685a11626087c11e8b97087608341928171024e292c45289f505360a4440185e9100d08f610f812b086205c20e4c03d02a206cc0068d710392075a11dc1090f7107265898ae1045a08040e48381168d072626e8145025610c403886170c2a10dc619874d169e0c540e48b4483af06cc0a8803d03ae087c54c8381156a1684012800d1ae200f4589856b01f6087c5a18b47088204ac0b8c20d064a311c31986310cde2f5c183817100e1075e0d9800d1ae200f411d8381047a2b845a3822d074a04ac03889e10c2a30cc0eb423d9ae200f4589423b807a2c4c0068ae116862d1421a822d070208ec5a34219824e04ac52541d7962613e45a141ad888610c45cf415183ca00f44c3803d156a00f40d981d7035a2c4c012821f001a0544106832506ea2e641c08187079621340a181e30fa1054601e8b13004a15ac07d821f001a14ac0df820d1b6619641ba8b450702061c0a88b46835b075c299823d043206b465c84a10306141c1c084ed09d60a542d7848a83af075c0f2c03d1681075e0d9800d1ae200f412f81d7157e2aac4b88aa10a5608b419282bf02560e0456441d7807a261c01e8d7104be06cc00681e503ae2cac57c822d064a09945cc8381173a1e2c0958a4d057e0464296866d1741099621d8381173a08ee0958d0f039107de151833483af06cc01e8d7104be003457083811626075c5a341e59ae206cc01e825f03ca2b1c4cc8b2515e62e3c5468325037e08b4251825883cb00f46b8825f036600340fb81e5157e2aac4b88a21154214ac39441e5836600346b8803d03ca08ea057c35b015d079601e8d7104be07dc0d9800d03ca2cac5268af9172a0c9407f822d0ca907961c081e508820d6c132852b037e1c7c6db426595b62ca40b18a3284bf097c55582031541097e103820d15b507de01e8381036600346b881f7157e2aac4b88aa1159214ac1928247845a04ac15f41f7807a06cc0068d7103ee08ee4c1899b133a14ac0df835b0e3e34ca0fbc381001a00f41b581bb03ee0e9408a84590cc21f140868b4483ef00f40dd836b070208ec08c80a31692003401e81f702120a443dd423b807a06ec1b5800d08b219843a941f793aa27240eb89f483cb2c9c57a8b9303af14ac0df822d155d06ee6bb8b48836706cc439802500ca07fc5f0866b1ae200f41c0819d930e067458941b386fa31c407d802517c20e4463c866b007a06cc5638a49171627cc5798b89052201ec0118397058506ce63c81a7807a32120cecae1146e03b45a34171845609920a8c3d7146d045e05187c08227044c63440e9820e305a054c21f0cce0444033408396a62adc4f18a3905062b8a01ecc03007a08941c28d7100720cec04180a9015a355c6ad838110d603a44b988c312fa252c0f4895681d300e419d803702a2067430886130c4e307460481a7095a3382041c3850072262401b803d070235c401c833b010605c453e8b5305a22d54095810d048e184437c8627022e28e411a80e882e3020c01c803d070235c419d8cdb180e044408b81b302e207dc55b8a390486) (ReplayFast.packedGroup 6 0x3ae0a182150e11035e0c9807301ae262463c8a7d01d637141c28dcf14722d6c10d8cb315c503ae039819301ae262463c8a7d00762adc10780251b8a0e946388a3913c603ec01184d100f60e143168629064a0a440d884370c3e023c05c843f00a9035e5ae819300e6077415780eb1682084406b837d0a1d03ae53e812b00d622645fc86110c2a189c61986a1042207cc5a880d70a42143c5ab817f01d631540d940d794fa01ac12f80d700d22b8a157ca7d02562adc10782af06fa2d6c0d882330ced0abe55b8a7d025601ac5a08bf90c22185c30a86b10c4e18fc21b8c330d420bcc5ab81f316a203ac63889e3023209462688a3883e729f421684cd18c6278c0178a3883bb31e40c940f58b56114c6f880f50f0a0fb40b541499a3e00b468f81190022019c07b80f31216052415a81dd0452319c0f982508293052418882af06190c4e07f81711a0d0c3618d825084bf046412f81430e1103d618680f485e714841794309823e114c32487510b62357c0408e14848b09140bf8812832717e40618192860f0dfc1be8994810f2d045a88767010d0bfe0f080e305fd0c062f983130bd90bfe5ab8ab7054b148415242fd922626242b38a7c85ef02fc4dc42f3842211b2168c2a304990b360df846f0db50b2e05d8c5280a307143398050823b2494497811d171d0aee2c682cc854b11bc1ed42a18c1e31ea134c1090f01098e5fa81770e2e0c040f74087810e1d22111c3a7077e0d2415282b50922077426c41d7817a376449441a792161dca06bc325045a035405b800901ad01ce0398b76833b379408bc647031901e60e38dd7099901ce1bb8b54808f0084023401780e62d5403c8073002e17640d38443033a078c3a082230a32020c22e81170232358467d8cdd0f86087c08489db139a075c4e041178bb2005c03c819d034e110c1118519010601cc08b854b00f201cc58d4223834e01e42ec80170e82078c039803d14c22cea0cec073192d045e10f8269065d01e6039801700f208946ad8117152227f41948d61152204246b8892d017600f45db8a53033a054c54881271342018c1bf8b8c833b18cc0298c4517fa2b3a08bc1a7088601e41128d5b1ae201cc01e8b79123227a428c80bb065204240ad86331866014c344826306ba0d7c5b08b75033a2af46228291147e046408b41a780e6005c541407980e6325c5aa407380f2069c039803d162a0cb45ad851b0bb2072e2e18dd480f301e40d3843300e600f45ad85c3044a356c4f1826f1ac228e203cc1a700e6005c2ec845b086600f45ad8b530396170c0868d71044a01e4489812f1312057c5fe8ae3040e2ada097c12b0ace33d409741cb8866176458a8b5b0a360cb42e182d0834f01cc00b8a7c833b0894016822303a2068c0da82cb11e901e6441881880e701cc03c824f002e17640f1852d18e501e600b800d06fe01e42e180730a5a093c00b85d9007a257c11981e31826210418e882080f3005c01e8a8880e7069c03980170bb200f40ce85c3039629c403c81e30e822104654831f0fba32240948a30839701cc0d38079044a21fa0d3c073002e00f428c819d95122c846b88225123e356c4f7827702cb35845224073802e176422d807300f1020e0f18741107501e6217876a80e700f428c8ca0802f005c5aa807318fe01e400b803d010614b40b2824f180631e40548abd102a24620b2ca5f180e047c2788a0e8107005c03c8d57163501e600b8b55192e005e0d380170a3605942e18c0301522adc571822f0159005e0b28b151aae059458a808302ca069c03980311682005c489807916ad020e1bf8072802f00c4489875f156e008400b837f168200d463f8c07010505960e581a70a32176401e81650baa32a41cd85cf11060a84274819f033909e601c8c8482cb05940d341cb839601cc1bf82528397069c2e185190bb200f43bb839b063a089413c41a7807a2d6c0d38073007a14b41938c7f0152291457782d70e861abc3a541a7807a2d6c01e81a705c1011e148820703960b5c08186cf0c5a011c31441a79aae2c82039c1a700e62d520ebc177051d02b615d83f680e7075c039851b0b86069c4c48c0304662adc05684fe80e7069c0398b1483af069c01e8b5a834f01cc01e8c03034e075c63c8b791636263c28c8abd12320b9610681bd0939075e0d38c9683a7092439941a7980600f40e985190b860b9463c82f3034e10bc2ec896f117e0c9c10681bd05a2075c228835d1315069e63c842f0a32170c11981a705ed0bee11980330a710bde28c85d911e20c9c01982d10bc611441ae8ab885e701cc4c080731806074c28c8aa905da02a456c42e583a6300c172867f046614640d38c2a85df386432c42ed846e22ec0c842e580e632420e9cc0300e600f41708995007a2c84561852d18f2047c21784dd028a22ac48f8033037a195c0e9835f06ba2bbc5bf8b670f3e2572170c03d19410b46429839b1075069e63e80ad8d7e198c4744073807a355c66d8d71022202a405681a716aa26245ad891315c628e4019823700e502b668e801d0bb200f411288830152336c0888c071ae2355c6018c2b015a263c5bc891905862ba2056c165123e265457789ef015a2912161c0330e410aee31b84fe82cb14643ba4073825a35bc0b28072856f211c12bc1651add06d624081b484a700e458942518b4a))) (q (ReplayFast.packedGroup 6 0x2a2c09280170d8214f43098a85183a1552078c0d105860dec10a80f1128e254c4af8277131d03c601986c10c22184c30a80530c4e307461986a102d2326407d80f102e202ec70d81cf02aa0d341af8281177505c64f689e91356210c1e289f081e303c450d416982d205c455e8a1f04ee26f20b8c0330aaa05c45ba8a4104ee27aa0b8c171017600cc0f882578862095a0f8cc45147d073e52184d116ed05c64f689e9135614f421883c51b9a27c42e085b3089e31320b4c033143626cc08180f081a3355c20d816917fa07fc10b803301a22b020abc377131a2dc45b7803302e22a040ab86f913ce02ec1bd8b6b0ff6095a0abc03302e22a0451e81271a22184430a86270c7e30cc350837b16d61fec1e28b730a7e1ecc6da80e7114e055c573800b00060ba417382ad12ba345c55d41719806336c55d81110e420134573416988a230b420d811f0b7a301c5fe801d042e254c4a3810312de0ad44bd807b017204fc16b81691016194a07bc37506ee0b2c16180f71326262c4a382251aae02fc06d895f014600b40c381708147355c4af8947039e04644b78947014609a20e7cd5712be05c64a9827706f6263a07bc2c305b205c45b38b6514fe2794112808701ee2ae401681871476344c1a6828104e503de00f8225039e046461480f701e60b5409286c1184a18441398bf50a7a0b6c11b817703e10b6e572837b1166005c5b441cf947634443088053188905c616181cf003a007c15789b3044232640438441030e03ec4d5812702e1073e1ae82c3039e021c6128799024a049c16d8237148a2e0c171c11904a10b6e09282db023203cc12880110ade2bb216dc37b0429073e1ae8a8713662a24112855d017e36ec612822b14d60dec36981cf04290b666ab8c2d08362e0c5b28da713da007410b80bf1b762bb2161c02b024222d42b78c991706264c57682c315810b2e4c68b7116de2d7c1ae82cb13ce007c2ae80bf1b7608ac2088ae68597089460382190f662a0421a8a3d01820aee0938cf71a210ad64a3804308362ff44a9821712de040c03d897b0522180409f42af8042007c4de429d8386013a136c12b06f62de2039c58b00e5097e2008d5e809f01ec0818291009d095e08483d882e305c40aa42558f22030417b4251844a0b6a123c99319ba25ba122c2091a41074609986e68393264c0e48b7c834714f40e884b10656068a114c03b04da0aec02a41b58a7616440da42238bb214d409841f3821a109c0f941fd8a22231a0f9c12b1792219a0eec46f079d04d608180c5825a01ec6b7862f01cd030e0618b1518f23242061cc79018604d4062837f0335030e01280c5018600f43358c0317c231c41c880fb0cfe30ac1ba8b7115ce279c51e85d30321030e06180c4826b0dd4062c025026a00f43358be1072203120cec211052206fc237819c8353153c2ac84870351076e12b8cd683a7152401e8546836700e45a541b18f7a074a0d6c039130d059e01282d903b6059a0cdc039168903165ad8b5313c628e4571807b018905fe28e852b16fd05ae4c2812d146904c60028b1f000a045e1bb8b1481eb2c741ad8b1680e716241a5400580e6064c0028b8516b203d45438431064a04c452181291a7203fc18986331326189c268838513da2e0c090851d022d04c65ac803916960524543803916960c94218813116ca05ac5768203048e12ea0b5c119150e01a46e28ac112862472098c119089e33ec6ce87c881eb00e45a580f51486052408f83a50df6040c4f640f580722d2c5c2814918f2247463f89930066114c3a885ab0c92047c0b58aed061203d4101822d01aa04940988d4106420df42eb81c51be62df20b5cc79123a047c034837d15820b945c141498a3a03ae1be8b82810f02ec043400586ee001206bc44f1025021e06089e4800b01cc0c980d7000a29f44898087064a03ac51c812901fe0b2c4f181210292045e3e18c6d0f4903ae10880eb022e05261c2850e822f046453e86ab02320e9411489e302121eba075c11914fa0c94108891300d22adc0de838501d606c413040eb823201a455b865d183a0fbc489802114fa2f5414e8b5119f6278a043c3a5010e29f417e89e30c2205243138250810f149c0a480ea800b0ddc0c9811f01ae01cc5ae8913000a31fc35583a5083628e455b89e3037a040c148838503621ea40cd87c0800b244c4c480051472045c10885210a1e2d5c0d68989122628e442386130cd230740198453112a226408f806906fa2adc3f984091682021c38985b107920e644098591069a278c14d849b0446040c148833c822f28e410881ad042228e44238613183a185c21b803308a6225444c811f00d22adc01081bd075a12cc024826116b608ac05c832106fa05ac204808705c630fc4094005922626242298895023e1d4410880050a42143c5ab81170612357c12280110452018208bc4530ea216840198899023e01a41be8ab71682021c1d281bd18aa278c0c1849b052211a4235818d0c7a190c5eb867100de07f412a82d50609001610884531aba0e543a88913131200cc08f811715c60c2407a8d5f045a0a7c36a80d519f6049403b8c8b0c220b9c17589e3000a281208bc21108a61d442d08913131200cc44c811f00d22adc17f81bd075a2d6c1be8087074a31544f1849b030611a4148846b022e137a06bc37701ad) (q (ReplayFast.packedGroup 6 0x2af20b3c01501561104346895b0c761cfc26689bc8293164400b80151ae201041b380730b66113c2f983010562059a055c0ab002a00f454481490156005c00a8d710a3a29c20a4c149015609bc0cd81c1002a01ac01e8a8914c62a0c538823f03d229ac1a282ed03ca07e4545419b8156070400a8017029202ac006826f03360d9c020803d1512298c5418a7103d208fc1338a6b09220a241a2834b1436049416f811901e508fe00a803d151229c41198017004a087c2b58d611ab603ec50d8d811365066e00a803d1512298c5428a8314fe29c411f8429037e08cc0f4819a84df00546b8801684cf005401e80171512298c5358d71059e29c20a4c37b01560032075c29100fd02ae00b80151ae2030a041cdff046100561bb80170156093c0618a8700722d2c0a480eb06ee005c055824f01862a1c01c8b4b029200541bd808281d70dec1b2837f16ee264c0d980ea81570ddc13380ab16c9099e1ba801706ee009402284f704de2a1c01c8b4b00820d9402b80b906f62ddc2188b6f18e2371407d8267148502ae1ba8377002e011427b826f150e2c7c5b78be918e237141d28aed01f6290c05589ec84df0ddc6e1801684c7054c365808e84af18fc166425386fe0032128c039169108fe542835b14fd08ee05b8d2b0cb1028e00b80251ab6061c4e980a3146108c608c840884130e7420241f1879a25ba041c017018604c42ec844308ba020a0edc1910ad229a20e5c51d162506ce218801710ce04ac11986170c2a1af435084fd10da105a0d7c1bf035d06c60db80c6802f0ddc00b4165837a130203ec11f00d1005e01c807d122201f401c8b4b007201f401e8b4d02ca01f400b80390362300c55a41b18a3a00e41258ae1043e356c4f081b1168e106c00682771ac228da0d8c1bd070606cc4c3416584f201f60b2891d06fe059403e8c03002e00f448f88bf11e20dec48c81b1123606fc0e581af11f5072e00b88f10362246c0df824f03c2079c10f873b052a23344788017199a0f8a0d8c017007a247c28e8233036223ec10080ad068a170c09589210396239a0d8c017007a247c28e8233043e133c490842f03b6236c0c38119041a0c9c00880f3024a0afa0d7c177040211ca03ec16500f9066e155825a82cb059400b824f035e0dfc601801515da264c116829f0c2e10dc0d8819b000a080c43a41b1835e300c211837f02ca06bc6018017002a093c279851d036107265b0843114fd06be0b2801706fe06bc5768ac1132613141168201037a00cc23a8da7055212cc69081c9064214b40cd8b830b962e120d7c017049e00f43de81af12de2b0c019806f0a3a184c60e81f10f3a2afc42b8c4303fe0fc415741f1835e00f456180170a3a093c1bd8231039f14ec0d841cb823e334a0d7c017035e093c01e87bd132a2bbc0198284835f005c0de851d049606cc4bd40899ab6061c044416582ca005c127801506fa2e0c28e837b16ee00142ec83270395059600b824f007a087c1bf83f102ca00b40be85bb031b06bc63a82d1199105960b2818d002e093c10f82950efa35842f7418d82ca005c10f83f1007a07c410441659806005c10f83f1039e00f41bd821f099e08c40c6899516f227bc2ce8164831b06f401e8553036600f42a98947131e265c148820d064e170c21782610cb6197c31f8695031a34dc2f042318aa625bc55e8ac3158a170c17d41cf802e00f461581bd039e0dd44c681b316e108261578c2b037a0dd44c683e716e107c61af884a83d3083453141cf807a093c18141b3841a1272059c8490166110c4d3419b849e1424296800482e3078c11d4169843e13ba0abc2070ea9054616b8127112e18440a88cf082ab00ac08a856e82a30024003882a81a3085c20d40b38862212200bc0b3002e241a059c017016600f430340b3802e094c1bf801706ea2c641298377163e02cc6018aa881670ddc4c0803316420dec0598515163a03440a840b386ee0dec4c08033164202cc0a8c72115b102ce58d8021163e2604019821f01a22c741af81c304621ff4538812507a2047c05940d1963e087c58d84cf1646054415b8d611461005e00b815501a103de08c8c9881a3005c1ba891701ee24641bb891d0e8a23341bb891d044a03446b088da81a3247c1bb891d044a0344473843104de170c662892082ab00f454d40f7802e00e41bd891081e3081c1a240d19aae2a6a055c12700f60b5c2bf8c5101c9028e0938550802f005c01e80a306ee06ca051c37d002d01661048262802f0dd400b815f00b20ddc5fe819b074a028c006803915c2278455a8b4b040e02ec1488225047d028e1d2815f1aae31fc5a58aed158227b40f48a4280b30dfc00bc3750ac2028c0d6819b00722d341bb8b4b0586355c4f0800d01a20d34256827d07620a0429e8b4f156a110c28c8017088a016405540d19aae003405d801f0072344c6128a37024a0b8a051c37501ee0ddc0ab82c3014626545c189ef0066355c54480bb06f6095c5bc40a385860344078811906f632640aa8993128e257c1128c29017603cc4858dfb0145055608c8c9906f605a40b880bb039e184c30a8c1d1866386c1af81f1025610c4084815483e32ddc5ba866d0a7a005c5bd41cf8d82159c092825116ed05c64f689e90cda159c095843113e218542e18dca82d300cc08c8a8714c60894614866d01e6) (ReplayFast.packedGroup 6 0x2e9c49786bb0066184c60e84bd18f5012e006805b023e31e4279808d005a337403480610a86092463b81ff0096230c4cf894b130a145c028404b801a07fc04d8033112601bc4eb8b2d0c2602fc00f8c1d06c2012a04dc00d023e31e448488cf126223fc28b8d2b0f6e19640818d6d11be0c8419382f5000a20743bc813301360d0a046c00d1312003463c8b9b0119028e0068912811b003463c805b027a047c05180af008202341f3844d003e26fa046c00d13ae2cb41bd80bf003e2cbc612808d024a05ac1158c771ad6006436940af801a31e409e81e106e602ba055c85704b6002412b865a814700342798371023a028c66e80690a86092463b88230156147a051c00d03c204f405180b3118626644d181d512e502ce006813d03c202cc598892f089a2afa059c00d015e02cc2b5801d17fe0f9c59240a3801a13cc05140b3801a24241608922815f003427985430fea02ae28585171665016e127805a8147092463b87e6812f00345a9408988de076a041c00d14f9016e006807900b6262203cc00d1629016e006804300e6016c4f14073801a2d5a02dc00d16a2016c1b0804080b730b40168041006602fc0068ab7053a28e2027c00d15c501060068c79122500e62dd817d043a0632014c0bf009d005e0068b5c802b2d04006c039001a01e400a803d060e2d32006c00d002e0dfc0624017802e00546b88029001a0dfc041808900e6016c28e80410186028c03c803d12f6265c3de82ef1b4102260398041002e00341bd802906fe01e400a8d710186028c0598025043e356c0c3808300f2251c4a98879132d020e00a80171ae200341bf80c300f2257a039c00d06f60dfc03c898e801b09e400b80151ae2030c0068025005201041b48083007602ac20a85df189637141c18057036e02e402d851d007201cc04480af045e025a057ca2b02822722044c03913ea2bdc33c8a4a810701e40d640418082020c1bf82788083022400b808300620054055841506fe3714020851d007202ba044c017010600c40618252810701e4044867f005201e400b8015131635c4061895f088214740228325010607044bd8da11b3e197c4a98c3302320e9467484c8810701e401c837b130d00a60148079002a00f44ca8039019d01ce5508d9f144100a600a8017010601cc00b8083006200a46484083818a00a600a801700b600a4039c039015610541bf8251156a06bc570402980e6016c28e808300f2005426e895f132200a44bd8d9f035e254c08c8246805301e401c898706f60054127821f052a356c6b0802903e2050c10a896f199a08343e6408980f2005400b8d711301020e63c801680e7022402d824f00e6020c00b80c3004a03141c18dcf18e2116411483250e8d031603c867e811302ac02d824f00e600e400b851d002a022420a8dc506fe02be04b822f15c1022602d80390a3a01e44c8896f1316261c0df819b015d01ce00b80c300f200341bf895e80b709bc648826f0156010603c801717ba005400b8415074a371456c89d31c5228c2014c01700820d940398015044e00a426e8145007a0a54242847d02f6127c6fb83b3011215940cb85ad00b613b41f08d6503a502ae601801480f300546018078812f2b8464a8a368107053421d8bc280f3020c00a803d194202ac00a803d010601ac03c850904de2b0c590817f0aa603145bc812b00722d340a68149038216cc57787bd09d20a24038846b148a18441d28ceb00a618fc04b89ee8107020c1378079002a00f41814083810601e428c851d0a2a02ac0a6806b002a00f41378b2301ea059c0ab80a3070d055e55f8b3902ae2b7a0b3c0150a3a087c1fc40f584de020c03c851d0a2a02ac0358aa916362c7409581c101e9020e00a8079002e35c401c837b039501e6041807905c20052041c08302ce01e413780ab007201ac00a803d169a2b0c5bc826d086206ca041c07904de020a0d9c325041a0c4c15f8a4501de1ef20b3c079018b0dec01c8015007a2d32041c015007a2c8203cc08300f209bc0558017192209e41bd83650366325a051c0150a760522041c07904de02ac0a6806b002a005c05180c50466020c0b3836503660c9410681c7057e196c10a8bf51ac20644238416780722d1c0958325041a0afa041c03906f6111462d89e1064a08340e3829102120afc32d81270cde020c51b40c58072005c589837b06ca2c6c09580c501eb03c456c40c5963610c400b80391626010400a802500d600f410f856b1ac2356c07d8a3113a634a405280c504560e9c59186d30696133c19b40a380f209bc0558039002e2ad4554837b06ca06cc55e407980f209bc05580a3192209e41ba8b6b0366219c1a68bd70d0634cc5af40a380f20dec13c407984de02ac0a6806b002a00f40b3807901460dec07a81c104921ef40e481e30e82117440f41c9802a00f40e741c181ea00540a6821f1ac2133c10a814303c61d0422e87da81eb053422081c8814707040518b1d16ea08cc4d888668147070403c819b00d6005401e80f507121a143458bf5086e028c0ff821f0da21ef40e38ad8814705340358d61042a028a07ac34d06b603d40d98b6081471a0c3468bd70c7634b40518b1683830dec03c419b829a11041bd81c880f300e45a18b13088208cc03c83a513c1059e13780ab00722ad455c8aa902ce34cc1a681b306f6)))) (q (q (ReplayFast.packedGroup 6 0x8846ad8096810f0de4131825500d60f0404b809b005a088464c818701f60b0404382528203040415d426397fa090c11c80a2848701ac1e0809b012d075e1318c0304860bb460381d685e70fdc0274197957a0fdc0cb41d783ae01e2176c2631806098c66d8c0705bf044402682d382da0b02163cd7101450afe2dd804e85330844449425580d60f0412a42698a122efc00241d78582075c09942438486028a131c2cd00d60f040a6825586f2012a048c0910581090e0a6806b01860f0402582399ae2088e1bc82cc842b300c026420f807a088a0cec521033908262278208800b093c00242018ab60a620c0c181047107de56b861083e3030c05141d986160b420ebc0bf01b9072e04d82b6837f0c9410682588157046405882688137012c055809a82af1cbc18781f681e703f404340dd804200cc0de8cba810f030468980870ec1026e04d83a50232053406d800d0db2042416040b1853615dc2bd8cea81370e9404d40af84a60474027409b801a0b04051809b04a61d8407e808787a60aea006c087001a0a72055c011015602c405740858232053405e81090efe1cb404280dc81df05340938705167e1cb2057c133009e01e41008345048202ba070c0ab016204cc0278079041e15b40578344816302ac01280b101330b3403c856b0232048412982c1017a0262058c0ab09e6143c03c8c9b04660c940fe82bf015f0054095837b059502ae6b881d917d20e946e280ab05de0ba44f682ed0486290a055c133002a2fdc027401d82560852008c011003a0b0a04cc325024e03fc04c409b8582094c68980a2803b01cc601801c81331b1c696401d97fa01e42798543064a026400e8d8a8133145c1198d5b03fe0afc09281270c32361a00ec517046613cc084801d023201a412487b6803b0b3419285170466084400e82be80230044161408d977a12f2008c011011a01cc03c82330a2e04cc0df81af041a3504093825301de013a046c01100e604cc03c80ab05990226093807b04c5004600882c31ae2089409982b71ab6028c0108089023230a4079812502ae072a044c021058e055c00ec12704a50046008801d12de038c422814d015e023404d837303860d8406087f101c21e5200ec04518e20e94058884501c607c400e80990e7900764a380bd0dc5004604482b7074a004400e4157810e0d84612401d82660b34027815700e50046071814d042e356c1698119030e004400e80f3024a04cc0e581d71b4e0bcc12a8c248397072c25e808718490b4e6ad80e302660b1c16681d78426075a163c1cb05ea099c25e8d1283af0dcc237881106c2028a0abc2130da21944320846f10aa076c14e4089874a2fa40278073058204cc04482cc82a31254433411d81fe0542055c1bf0a2e083c055800110ad02ae0df82330a2e083c055404b812e012c04140ad837a03d2025c04b058e0b0c63c84991aae02b403c82330d76185c35e811f19a60dec00b81d7059502b608f8cdd1aae31e40a0811d19a60dec1198157015a0b3a163cc79058e369c16180410066047c27982d30a1e01e411986bb0c22185c5fa8437115e04cc0348211009e09742ee832704a60c2400b42d381a2106c5fe8c070086013c0ff813304a605dc1bd82fd1a350b1e63c849881bf2fac0c8404b809631e460380de835705dc147815680b7013c02d825281bf0b0c08f80410066037c6ab8cdd03560b7c1408c7b0c062f5c037813b84560b1c180413584a2177415840df8082047c35581ab0ac204ec03c811f0d560344021813508a6037a09ac2b705a62e144f682e5148610ac09a42d39b1205b609982531c52013a06fc11f066638740b68c0b0296037a09dc11f0ef23084257857500f20e8c2ad855f027506ae22680b300a205aa09dc11f0d561de46108575091a11242db837b0666150470e836d02da302c06f813b05a612e2056c51b0b8602b40d581b283af146c63e400d801a075a09bc00d026d04f6006813c82bb00340ae4303801a136a180c00d18ed08d6006823485ff003423342fd801a360a17dc00d149d0bde0068a9485eb00344ff42f3801a24c2177c00d15a10bb60068b9085d3003458042e5801a2ed2171c00d17510b860068b3485bf003459642db801a2e8a16cc00d17610b460068a90859f003449642cd801a2d62165c00d16a90b0e0068988858300344f142b7801a2d4215ac00d11310ac600689ca855b00344fe42ab801a2802150c00d13f50a7600688ce852b00345014285801a26d2140c00d13ad09f600689f884f300345ad4277801a2eaa139c00d126509be0068bae84db00345e04267801a295212dc00d152d095e0068a8e84a7003451c4251801a26b2123c00d145908fe0068a56843b00345114215801a294a0fcc00d14a107b60068a5883d3003446f41e5801a29220e7c00d1469072e006892e8393003454941c1801a2bea0d9c00d11fd06b60068adc8337003457e4197801a2bfa0c6c00d14d905fe0068b0282fb00344f9417b801a2b1a0b5c00d1595059e006892a82af003449a4149801a23aa0a2c00d1251050600689088267003455b411d801a23ca07ac00d14c9033e0068aa2818b003456640b3801a26fa057c00d1345026e006899e811b0034461405b846e082c16b81ed00dd014601982a10d75012e0068b530106301c0068c7900b6012c59889ff1346) (q (ReplayFast.packedGroup 6 0x87c6a981fa809b301c1608bfd026604ac1298223058e013401981398d6e013a095c11103a1009e0178026821710cc43c41018a8604c206dc0290d7601e2014c02f04f1009e0008b66801f030c139400d8586025c15b8027044600c468e802b074204041bf836d0932003c06d8083001a1e3a007c225101e34740078c0302be31fc09c8339009e20d410382d70439009e04b82b70052088c03c808308720c94013810b1b9e00941c18c71045211641d081011071042e041802706fe0034192810d0872056c31a8c1d180603de07b80a2820f0b2c0278cb304a5009e04183250872041c0138dcf070631c422c82290e8d041e13c80830056028c1bf8dad088e18d460e863317ea2f84027870f002903de0998015037a00d40ca40ed804206f40c78ca504c10246099824b009d00a60c98c03056e04cc1bf80c301222c640b38b4518fe301c0de8357006a07e401482a081230dfc60381f101860db463f80ed009e094c09f86510c3e0242076cc7f043e02a45f186a3047a019c6b38ccd0ab61df42f384c707060edc22b8421078e058407640e1820e09fa06ec37903f1035e0d98d11048d02be142859d05a1026621e8bf8805f00bc04d4059807a0b32017c059180e00f40178059059a026403c8083059a01ac165808d02560de41928097073e33ec0908d5b04a6050c18980ff0f46107c3d28271081900be02c82cd005e026662d8242805f016404182cd00d60b2c04c8133005e094c121802b024215bc0b1804e805f00bc121409980b208846ad824280b300f416683810582026c165805900e603840578033008a03dc03c808d038a026402780d7012e02640278211033a037425940d780f201cc2b082b5023e01a409981e101c60a940e980d70a02339a07bc0e1015e047412140e1815e016400f80330596020c03980bb0ace0a0c3088613012e189c60e84d10092094c0e181c5026603dc03c40598582026c02c80af04860b2c228811f023a01e4107808d0216005c03c837d002a04f414f80e1009d04f603c8617086e04f430b8437045a045a09ec04f00d204cc64d8164823b16f4085c59d04a5016605780330596020c2b382830c22025c31384d104a601641658079041e042c00b40598232321c64c804f00b204ca08bc21110e9042e05d812b0ace33d40ac40e182f230c2057c0a306fa042c0618083002a0b3401280af0485037639a8132815f01e401b82c1059a047400b811700e61484057804f01ba0e0409980e10596206c1e740af806e0c94057411d87020a3416541178702083a085c2c1002a0b3401b824301fb2fa45fe8dc5009e04cc35b825281e701ec07e885081bb086c61d8c61030e06a464f401d803a076204dc2b70003026c01e82cd07020002046c5090a4a04c2000c08d01ba000410783c101e6115c21084890ede168c2d382d881e70374165837d074a005434982c0800303cc1218001023e03441d28c99009e04cc1298047058103ce00080430485023612183c101ba011404683730002047c085811d01e601a402782cb022e0a246c2411d8002047c0688c9901c601cc07082cb078201140468373009e361409682d70fbe307c41b410b87820114046837300861bac079c0e303c204f43f880ef80e60386237813281bb090c02080008087301c02140d58186050205ac0c3059d0006000808281570c940554001813600f400040ab845a03ba032c1270d8e3442000c00104f2064c1d2806481330814364406585820e04032806b0596025c0958098814b080c08e4065870202d41be8065049e0f041658015021610b41d58073014a083c129845d015502d61c0837d059634bc00a40af840a0352055c119046219242ba8199071e0e8a032c06500f1026e000827880cb064c1d28193013600945fe8be918e2371403280fb03fe0b04099804f04a608d40bb812700f620aa04dc1930782036c160809b01460b04079825281370f040068119193202ac09940998782116421c82c1074202f41cb879b034e1f82000c1d70002020a043c15d0375021619280ee80e300ac5f040518e46055c38e4011860201c2000c051010e0f0403580790146004416680250002025c04d809919ba013c08c8203015d000606e82c1010e01e421c84cd0c6618c40298bd717de00040aa4011878201ac1bc809700220de404b808700f20374160823300a2028c27983c100d6038405a824904220c9404280ae8477050c38241bb83c61cb206ec1bb078201ac06e80970d22026a06ec0dd03760c941198439021a36fc1298115043222946ac8cdd03fe013c0928345026506ee06e8233010e13cc1e0806b059a143c1bc809701360484034823b009d0076093801c81bb021c03c405183ae014404140c186f22a1a028c087018206ec03c80dd00a204cc1608c0304ab0e940c9424386f2025a0ddc0c1008a021c27983c100f208cc35d80dd0c2e04cc21b8c031b4e143c05b4155800e3192085c4a707820d540dd408797fa021a080c3970581021e043822504c60554060804503ae0f0412183fb0872040409982530df2036c1d082c1072e1e6c3c4845f0a7e042c10385a10d8a013a085c439018200cc1cb810b0d320ffc19086970d362f5c60e806f1c0e06520aac1d70105021e1668263006609540608087057610e40808253022a05540278245193204ca15dc0870486) (ReplayFast.packedGroup 6 0x1ec155408580d600bc124817f060206b4042824680a3019c090811f003200bc035821f014a0aac1408233041a0c9402840a5830a0484044821f00ce046408f80fb003200bc0358291014e08fc0e7820d064a029406580ab803a0dec0f240a78522008c0c281210112087c0338119023e00640358127014a02ac3e680a70faa057417c85b30fad02ae017806b1102050c369837b02e6323c58940a783c62cfc2d984ed09de1f5c2f382f10a9a1f4a052c20d064a1f3459f8802811333340b7816880cf0464090811f01f60064017800105ee0a1412b8a711436008c1488233041a01ec6bd82d106f6099401b8bf10d6e18440c68053043e01fc06583951aca057200ccd5700ce336c08c8a1b1ae20524019800104ae08946ad8285005e0bdc0c2806b015e0dec0a0853d0d6e13ac276818d08f20062033c2251ab635c401780a504e60aac6628021017609b4033802f01f6046411f829106520222052c2251ab635c40178185000601ac0e58cc5014a0a7414a8cdb01f60464128812f024e0ab4078837b056205f40ea82f50a7a03dc3628019915a006405340a59ae2029466d81190156035c11b819117e6194c0f483030c5603ca052c61117ea014c6b8819119b6046405280ab82320852053c2251ab615846ab8d710b6a16b42008403014e159415c82a701b20fd2053c20107260ecc1c340a5836631141234011824e01ac017824905ae03943158615002202ac170401180d6004204cc1bd037d01163d8816f0f55000e0228c0701320614001804504460b7c66d409986f2017e0998c0305990136225805e808b01140418099009a08e400140998002026415b404d8582028c14182ca808b088c001802b1a39000e02286f90005011603c8001009a029c1bc80b3016a011417d81c1014a095a05ac04d014e0de4059806b005e092401480790466007411d40b380f200a400080c30166011417d81c1028a07dc35d40b385ca02d460186bb179e065a053c37900060004053804500e20b8a053c04d000601c4172404d844600a403c809d0c222fd4001802b000207cc026825705f6046c2ee856b0381027611986bb1a5a335c0f480c30615013603c8029000607cc2078233005e01ac308862717ea013409680e900ee020c015811b019a300c2b58ccf0492052c382404d8056286c08d8c030ad608740c88246800701e402684dd000602746018029000203d40b581f3008a2af204ec0290466013426e8003005e01ac0c2820d010607cc192809d00a20a4410f82490e5a0b14395409d800209f402282ac809b000c617802900020de406082e303e60114172400386f20b34001803303e100e666e821f1b56004e0b78ccd09dd000e0148079046600bc0358013014e000c04e802d0071000e03c80a7043e004c17f80c3009a094c106802917de185c21b86110c7e08cc6bf8d7b01c20a740058003037a062c17380ec809b013416540a7802601e40148bef0c2208cc05380b30139029e03c802917de18445fa802f00d604da04ec09d0439004e03c802917de18445fa811119ba004c05980a7019d02ce5fa80290322013a009c11119ba01e4017806b043e15ac00986d30d5a093415182930582043c6d58132814f04fc014409d816601340828abc807f009401f405f8b22150402f409986f20112037c0bb1a1a19f2022c2cd009a02740148c03009e087c09580450066051c452837b014e02640c186d3045601bc3098c1d0cd203dc256814104ea338436682f481ef11e470440a7914a00cc5f186d3045601bc3098c1d010601141608079017603da04cc04d01060554026814706f6029c362895d0ae600bc10f8181094a229414383fb04ea04342dc82dd03f6006407c81250132005a086c2af058216442d4810d006602ec15a81330aca0a4413d83950126123c3048e1b00920d340db84e082ab01340a3837b014e1b143bd895c814f087c452853d0a7e05040aa80a702de0114256836f0e71029e0b48ccd014d05561358410814f055c0aa817d02f6029c5a74157957e0bd45c080a78522029a0aacd1503aa02ca0a0c0f504ca07540e4412b809a013c0958140828f01340a0c3fb0cea01c4091412b809a013c0958415029104ae02788a50256105414e412b9806028c0998d710052013c095820d00f104ae6b8810d02560c9403c412b9ae201e4148837b043e09d4065c2331afa2fc4284861109da19bc6ff409d809a00bc0658029046e04ac1bd80250282089c03c809d0c22196c0378bf10012099410183251b420a3c12c8517169e06dc0da8b48813b01e413a808317ea349c30b86bd056600dc66e8227004a08dc035802f03ce092410185dd064a2f94154872d02e606dc0f181a1034a06d42bc809d04ce258c0a3414180f20dec01481410c222fc400a414197ea04fe1fb81328257028c0148237006601bc601861117ea04cc1fb8078819700bc13c8d71014608dc11281e7009a00cc03786110c4e032c10c808304a608d43b640cb809a020c1608237006601bc3098c1d0c222fd46b88ce1069a064409981a306f612b2026cc07005e01ac1608029009a01e40f880db003e18443138bf5044604dc09983f7009e087c065825300f604ac3ae40cb822230a4065413780f200b466e8039022204dc02782350fed04ae16a812b0266317c11a412b97ea00cc01483f7009e))) (q (q (ReplayFast.packedGroup 6 0x1c051803b05220424011808b064a093c0c2802500ae01541f2836903ea01cc005862300fe025412980771b8a0e0c00d80970596077c2138824801719142ff81dd0015002600380a30522042404986230c3e10dc2ff86350011002e02c82cd04f21054179400980220c940a98125070a1b941c1827904560fdc0e3804f082a09a2003c2910212008c10681bd0176001c049818b091e002430480488003020c00080a3000a0084160801f017600a403c8033001a04cc0de8291000e062c004800b009218741de40078176190c322848f0c160ef40038194801b00cc00080a301760b2c03c832518a6094c084801f005a00dc027803f09ba089c0068187012e109c0ad86330c6a014c5fa8c1d03d60024005817300dd00fe0008079014602ec165832518a6094c01b803302120b340468379012e1924675841f0b42097c0ad80770c6618e43588053086e137c33e826108d60a2c0d84037805a086c6018187032500ce03c8211041a017a010c083000a00cc01f807900420b2c01b82530002028c0158211064a0de404b81211ab6010413081bd038a04cc039821b009e041c6d882790866083c00b404181fe04a432d865f0c4e30cc0738c411bb500fe0418005006600dc03c808b00b20b3413c800f020d00de00080a300f200ac08a8c590102028401b8059059a09e443e806119ba067c1e18cab012100de2698242806700ac68e8254805f01e4014c01106fe0e1400a806304f1009e00282ca80431374046400d80b209e4166822b045e0afa002c3830021000600c8021004a004401880c30076020c03c813304f200340008c71074a347c07d82c104a60a4403d83250752013c20a83830596134408586290202001430f859701720ef2006c1ff1b9d0006000801100620064006837f002a09e4010813300f2030c0418243059a0e0c20a804f052e05dc1fb810700e619444b183690c820b04625802300b90086008803100f2030c0418025003209e400e8d1f1b9e086c1c18106803b300c0c94019870a004600082c2801f01c4160400381460b2c160862504a500060088003049e00640f880290002000c007808306f607f400a40198006003c014851104661aec30b8437016e020c04d8001000600a4119800f0a221aec30b8437022e005c14c88af0066316c08f8561058204cc039802700d2016a001c00300030004165400380f22ff400e80370136004462d81330582000c04185bd01a204e41294003801e007400c80030266026c0088c5b05820084051802f002e168c014803f0c06008c01b80bb048a0124069804f0312094c10b81190212011201fc0290022003c5eb864f100a013c068821701061b04688812508ee094a017c213001d000e099809b0022316c001802900220b040ed804f01a2020a001c0190136004462d8029001e0b0400180168043007401080110136316c1604021802200dc07e401997fa04cc00c802f0022026c1048c5b0536003c0108d88805f03bc00740218522003c109802909ba076c027821701c6202200cc2b50136158401780190042028a00cc09b0b221504026801104120062010c0830136004462d800f007e08846c48011005a061c0108252807f026c008820918b6003c14d803f058200846c2403f8136004462d800f1b12004408c810917a604ca017c04d06d2032401f4019888a003c26e8c2d005a01d400c81cd08c50086081807b01763444032861100a6189c33e82e701e500761bd8014800714340dc40018006025c1d280008033047c70e83eb0fe500060018097003a0004007802f0052020c287801900f10076160801d014600945f48bfd1a3e05b200ec2c10066000400780830ace1844313802909a2094c08c8c990266091402782170162053a000c2c1029a007400080110082047403c4001801e00040108d850b3a0b02010c24f03e10006000840f001e00bc26e8003004215140988079081e003c01784dd04d2000c0108111001e07c409e80da80030b04207800f005e137400185d90002008408080790ac209e4013c0030042053400e84550222003c11980110c9208c42d585b1072a0e640f880db056a1594019801f115e184430b82110266014c21b885700d211ec12e81b7009e044c06386d500ee0a2c17580948043010c04b401d800601ac025802680031764088800f005e137400180010a1204c4021833304de0b6c285845516da1bf42cd401984660542009c0130fc5003e02f82cd001e00460018096801f014433a8011003200bc00e82e1001e05fc1d2820d006600840de817705560a440c584610c7900760088051003201ac09d801d01aa06b401980de803b00441d28c7900a20064106801d00ce06f435d849d0c22146c5fa83f715e1019e0d581b2803b000c0358185039611442d9809f1a7a1d441ca80670c220072033c05317ea0fdc09a8247004603aa00ec6bb013a0b3a008c01100a20064017800105ee095c538818d02ee0a3c336825a8023014400c802f030a00040a68011074a02c400e827705c20aac3368325052205c200ec06b029a00bc1248003039604ec3368086802300640a6802f00020044042823f05f620040e78177051e03c40d781ed003a1724133401181fe0e94008405180ce0464090811f01f600640178051010a004411f81cf01e209040554011810a00bc093801101e2) (ReplayFast.packedGroup 4 0xa4c164806c80370b34000801b005a30b4121401b809e04cc0068177002a0004008825300f6003c00f801b006a17ec32883f7003209e2007c00f0001005600382c0801b003400a400f801e07c2008cc7f0021006e007807880271514007cbfd00120004005800f185a004c06e8011001200040078c2d0026057c01880a3180e0de40cd80c5008e0a82009c01102be002c01880a314860ba417780470579003e008802b02be002c007804f0056082c6c4801300163612009c2d71b5e18b42ff81ef02ee04ca007ca4305d20bbc71489ec801b0dfc00840098006001e60380008007300c00582d31806000c10f801102be1054005800901521a8c0518007026601e40de820d0e150026044801102be087c20a800b14e2286c142814901ea040c004803905220834091801303c22404267815d1005002e0088c7f000100260568a70800f132c0f04003829a00060038133003a001c099802d003209e40418bfd00f20004113821b059a143c0278d9f1a3e094a000c083000e04cc008802d00020e546ad81871b9e0e0c0014007805e001c1608009074a025a004c0070012003c11140098012094c041804f02ea009a004c007058204540418223007a229413c8c71009e028c1fb822f0c9e196404c4007810600041ca8009017202f415b8011072a)) (q (ReplayFast.packedGroup 2 0x4165801504f2170c3e580110206094a009c019001617640048012801f047c000400b8016001c0068017089e0024000801504a6006c08f807d003a308c099400d80020024006807d003500360078005074a004415782cb02660adc00a8253017e040c148807b011e186c33d87490019007e2288000803b) (ReplayFast.packedGroup 1 0x70006064c006801f000a006400585d90012173c000811f0811002600280190016002400780130a46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25003 : (runProg 6 (evenMask 217) (s25003,get4 s25003 0) p25003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h30 h34 h38 h70 h72 h94 h98 h103 h104
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5409,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1096,(R Z7270 u104 104),Z1096,Z1096⟩,Z2371,Z3341⟩,⟨⟨(R u65 Z437 65),(R (R Z6312 u34 34) u98 98),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7447 u34 34) u98 98),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2580,Z3651⟩,⟨⟨Z675,Z6815,Z675,Z675⟩,⟨(R u30 Z1520 30),(R Z7609 u104 104),(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u103 Z2838 103),(R (R Z4768 u8 8) u72 72)⟩,⟨⟨(R u65 Z868 65),(R (R Z7108 u34 34) u98 98),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u103 (R u101 Z1998 101) 103),(R (R Z7765 u34 34) u98 98),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,(R u57 (R u27 Z3014 27) 57),Z4908⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5538,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u70 Z1133 70),Z7311,(R u70 Z1133 70),(R u70 Z1133 70)⟩,Z2436,Z3417⟩,⟨⟨Z507,(R (R Z6554 u34 34) u98 98),Z507,Z507⟩,⟨(R u91 Z1379 91),Z7492,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2644,Z3754⟩,⟨⟨(R u70 Z715 70),(R (R Z6847 u34 34) u98 98),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1606,(R (R Z7650 u34 34) u98 98),Z1606,Z1606⟩,Z2872,(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z930,(R Z7147 u104 104),Z930,Z930⟩,⟨(R Z2165 u98 98),Z7793,(R Z2165 u98 98),(R Z2165 u98 98)⟩,Z3158,Z5039⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5749,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1182,(R (R Z7358 u34 34) u98 98),Z1182,Z1182⟩,Z2453,Z3491⟩,⟨⟨Z583,Z6739,Z583,Z583⟩,⟨(R u27 Z1401 27),(R (R Z7528 u34 34) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2677,Z3830⟩,⟨⟨Z771,Z6881,Z771,Z771⟩,⟨Z1775,(R (R (R Z7733 u34 34) u98 98) u104 104),Z1775,Z1775⟩,Z2903,(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z1003,Z7210,Z1003,Z1003⟩,⟨Z2223,(R Z7817 u104 104),Z2223,Z2223⟩,Z3211,Z5123⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z5994,(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨(R Z1227 u8 8),Z7399,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u57 Z2490 57),Z3550⟩,⟨⟨Z616,Z6775,Z616,Z616⟩,⟨(R Z1495 u94 94),(R (R Z7588 u34 34) u98 98),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2790,(R (R Z4741 u8 8) u72 72)⟩,⟨⟨Z815,(R Z7074 u104 104),Z815,Z815⟩,⟨Z1838,(R (R Z7749 u34 34) u98 98),Z1838,Z1838⟩,(R u121 Z2943 121),(R (R Z4868 u8 8) u72 72)⟩,⟨⟨Z1038,(R (R Z7248 u34 34) u98 98),Z1038,Z1038⟩,Z2253,Z3288,Z5278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5437,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1102,Z7280,Z1102,Z1102⟩,(R (R Z2379 u102 102) u109 109),Z3355⟩,⟨⟨Z455,(R Z6420 u104 104),Z455,Z455⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7451 u34 34) u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R Z2590 u98 98),Z3692⟩,⟨⟨(R u30 Z683 30),(R Z6821 u104 104),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 Z1526 30),Z7617,(R u30 Z1526 30),(R u30 Z1526 30)⟩,Z2859,(R (R Z4780 u8 8) u72 72)⟩,⟨⟨Z898,(R (R (R Z7129 u34 34) u98 98) u104 104),Z898,Z898⟩,⟨(R (R Z2036 u8 8) u39 39),(R Z7769 u104 104),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,(R u121 (R u91 Z3040 91) 121),Z4957⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5606,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1143 u94 94),(R (R Z7322 u34 34) u98 98),(R Z1143 u94 94),(R Z1143 u94 94)⟩,Z2440,Z3445⟩,⟨⟨Z511,(R (R Z6560 u34 34) u98 98),Z511,Z511⟩,⟨(R u91 Z1383 91),(R (R Z7502 u34 34) u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2648,Z3775⟩,⟨⟨Z728,(R Z6856 u104 104),Z728,Z728⟩,⟨(R u30 Z1622 30),Z7655,(R u30 Z1622 30),(R u30 Z1622 30)⟩,Z2876,(R (R Z4809 u8 8) u72 72)⟩,⟨⟨Z934,Z7174,Z934,Z934⟩,⟨Z2172,(R Z7800 u104 104),Z2172,Z2172⟩,Z3186,Z5084⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5774,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1197,(R Z7362 u104 104),Z1197,Z1197⟩,Z2465,Z3509⟩,⟨⟨Z600,Z6746,Z600,Z600⟩,⟨(R u91 Z1423 91),Z7534,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2685,Z3859⟩,⟨⟨Z775,Z7044,Z775,Z775⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z7737 u34 34) u98 98),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R Z2911 u104 104),(R (R Z4853 u8 8) u72 72)⟩,⟨⟨Z1018,Z7218,Z1018,Z1018⟩,⟨Z2229,Z7836,Z2229,Z2229⟩,Z3240,Z5174⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R Z6132 u34 34) u98 98),(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨Z1234,Z7411,Z1234,Z1234⟩,(R (R Z2537 u97 97) u117 117),Z3577⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z6784,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u30 Z1502 30),(R (R Z7592 u34 34) u98 98),(R u30 Z1502 30),(R u30 Z1502 30)⟩,(R (R Z2800 u102 102) u117 117),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),Z7081,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1864,(R (R Z7753 u34 34) u98 98),Z1864,Z1864⟩,(R u57 Z2949 57),(R (R Z4884 u8 8) u72 72)⟩,⟨⟨(R Z1063 u5 5),(R (R Z7252 u34 34) u98 98),(R Z1063 u5 5),(R Z1063 u5 5)⟩,Z2262,Z3306,Z5342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1110 30),Z7286,(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z2389,Z3384⟩,⟨⟨Z481,(R (R Z6534 u34 34) u98 98),Z481,Z481⟩,⟨(R u30 Z1324 30),(R Z7463 u104 104),(R u30 Z1324 30),(R u30 Z1324 30)⟩,Z2594,Z3722⟩,⟨⟨(R u70 Z699 70),(R (R Z6839 u34 34) u98 98),(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u91 Z1585 91),Z7632,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2863,(R (R Z4787 u8 8) u72 72)⟩,⟨⟨Z907,(R (R Z7133 u34 34) u98 98),Z907,Z907⟩,⟨(R u121 Z2106 121),(R Z7773 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3095,Z5013⟩⟩,⟨⟨⟨Z88,Z5643,Z88,Z88⟩,⟨Z1156,(R (R Z7333 u34 34) u98 98),Z1156,Z1156⟩,Z2444,Z3469⟩,⟨⟨(R u91 Z550 91),(R Z6610 u104 104),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),Z7507,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2655,Z3811⟩,⟨⟨Z753,(R Z6860 u104 104),Z753,Z753⟩,⟨Z1641,(R Z7663 u104 104),Z1641,Z1641⟩,Z2887,(R (R Z4819 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),Z7190,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2197,(R Z7807 u104 104),Z2197,Z2197⟩,Z3196,Z5100⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5820,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1206,(R Z7371 u104 104),Z1206,Z1206⟩,Z2474,Z3521⟩,⟨⟨Z606,Z6758,Z606,Z606⟩,⟨(R u91 Z1428 91),(R Z7543 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2691,Z3875⟩,⟨⟨Z783,Z7055,Z783,Z783⟩,⟨Z1824,(R (R (R Z7741 u34 34) u98 98) u104 104),Z1824,Z1824⟩,(R u121 Z2932 121),(R (R Z4859 u8 8) u72 72)⟩,⟨⟨Z1028,Z7226,Z1028,Z1028⟩,Z2233,Z3259,Z5211⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z6204 u104 104),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1242,(R (R Z7424 u34 34) u98 98),Z1242,Z1242⟩,Z2559,Z3602⟩,⟨⟨(R Z665 u69 69),(R (R Z6796 u34 34) u98 98),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u30 Z1509 30),(R (R Z7596 u34 34) u98 98),(R u30 Z1509 30),(R u30 Z1509 30)⟩,(R Z2805 u102 102),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),Z7086,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1869 u104 104),(R (R Z7757 u34 34) u98 98),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u121 Z2976 121),(R (R Z4889 u8 8) u72 72)⟩,⟨⟨(R (R Z1068 u5 5) u53 53),(R (R Z7256 u34 34) u98 98),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,Z2268,Z3315,Z5376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5493,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1125,Z7292,Z1125,Z1125⟩,(R (R Z2406 u39 39) u45 45),Z3390⟩,⟨⟨Z497,(R (R (R Z6540 u34 34) u98 98) u104 104),Z497,Z497⟩,⟨Z1357,Z7469,Z1357,Z1357⟩,Z2616,Z3743⟩,⟨⟨(R u70 Z706 70),(R (R Z6843 u34 34) u98 98),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u91 Z1592 91),(R (R Z7646 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2867,(R (R Z4795 u8 8) u72 72)⟩,⟨⟨Z914,(R Z7137 u104 104),Z914,Z914⟩,⟨Z2144,Z7783,Z2144,Z2144⟩,(R u57 Z3106 57),Z5018⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5718,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1175,(R (R (R Z7354 u34 34) u98 98) u104 104),Z1175,Z1175⟩,Z2448,Z3473⟩,⟨⟨Z565,Z6732,Z565,Z565⟩,⟨(R u91 Z1392 91),(R (R Z7524 u34 34) u98 98),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2661,Z3821⟩,⟨⟨Z758,Z6870,Z758,Z758⟩,⟨(R Z1658 u94 94),Z7678,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2894,(R (R Z4828 u8 8) u72 72)⟩,⟨⟨Z992,Z7199,Z992,Z992⟩,⟨Z2219,(R Z7811 u104 104),Z2219,Z2219⟩,(R Z3207 u94 94),Z5116⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5970,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1222 u8 8),(R Z7376 u104 104),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R Z2483 u104 104),Z3545⟩,⟨⟨Z612,Z6767,Z612,Z612⟩,⟨(R u30 Z1456 30),(R (R Z7568 u34 34) u98 98),(R u30 Z1456 30),(R u30 Z1456 30)⟩,Z2698,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨(R Z802 u8 8),Z7065,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1828,(R (R (R Z7745 u34 34) u98 98) u104 104),Z1828,Z1828⟩,(R u121 Z2939 121),(R (R Z4864 u8 8) u72 72)⟩,⟨⟨Z1034,Z7231,Z1034,Z1034⟩,Z2242,Z3264,Z5248⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z6262 u104 104),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1251 u72 72),Z7432,(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2568,Z3620⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z6804,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u30 Z1515 30),Z7601,(R u30 Z1515 30),(R u30 Z1515 30)⟩,Z2824,(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R u1 Z840 1),Z7094,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R Z7761 u34 34) u98 98),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,(R u121 Z2981 121),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R (R Z1092 u69 69) u117 117),(R Z7265 u104 104),(R (R Z1092 u69 69) u117 117),(R (R Z1092 u69 69) u117 117)⟩,Z2275,Z3320,Z5380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5432,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u30 Z1097 30),(R Z7271 u104 104),(R u30 Z1097 30),(R u30 Z1097 30)⟩,Z2374,Z3351⟩,⟨⟨(R u65 Z441 65),(R (R Z6362 u34 34) u98 98),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7448 u34 34) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2582,Z3689⟩,⟨⟨(R u30 Z677 30),Z6816,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1521 30),(R Z7610 u104 104),(R u30 Z1521 30),(R u30 Z1521 30)⟩,(R u103 Z2849 103),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R u65 Z875 65),Z7109,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u103 (R u101 Z1999 101) 103),(R (R Z7766 u34 34) u98 98),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,(R u57 (R u27 Z3015 27) 57),Z4911⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5547,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1134,(R Z7312 u104 104),Z1134,Z1134⟩,Z2437,Z3418⟩,⟨⟨Z508,(R (R Z6557 u34 34) u98 98),Z508,Z508⟩,⟨(R u91 Z1380 91),(R Z7493 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2645,Z3756⟩,⟨⟨(R Z720 u94 94),(R Z6848 u104 104),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1614,(R (R Z7651 u34 34) u98 98),Z1614,Z1614⟩,Z2873,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z931,(R Z7148 u104 104),Z931,Z931⟩,⟨(R Z2167 u98 98),(R Z7797 u104 104),(R Z2167 u98 98),(R Z2167 u98 98)⟩,(R u30 Z3173 30),Z5062⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5761,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1190,(R (R Z7359 u34 34) u98 98),Z1190,Z1190⟩,Z2455,Z3493⟩,⟨⟨Z593,(R Z6740 u104 104),Z593,Z593⟩,⟨(R u27 Z1403 27),(R (R Z7529 u34 34) u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2679,Z3835⟩,⟨⟨Z772,Z7038,Z772,Z772⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z7734 u34 34) u98 98),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R Z2908 u104 104),(R (R Z4845 u8 8) u72 72)⟩,⟨⟨Z1005,Z7212,Z1005,Z1005⟩,⟨Z2226,Z7818,Z2226,Z2226⟩,Z3219,Z5144⟩⟩,⟨⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R Z6000 u104 104),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨Z1228,(R (R Z7401 u34 34) u98 98),Z1228,Z1228⟩,(R u121 Z2516 121),Z3551⟩,⟨⟨Z617,Z6776,Z617,Z617⟩,⟨(R Z1496 u94 94),(R (R (R Z7589 u34 34) u98 98) u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2792,(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z816,Z7077,Z816,Z816⟩,⟨Z1852,(R (R Z7750 u34 34) u98 98),Z1852,Z1852⟩,(R u121 Z2944 121),(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z1039,(R (R (R Z7249 u34 34) u98 98) u104 104),Z1039,Z1039⟩,Z2254,Z3298,Z5314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5439,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u30 Z1104 30),Z7281,(R u30 Z1104 30),(R u30 Z1104 30)⟩,(R (R Z2380 u102 102) u109 109),Z3357⟩,⟨⟨Z459,(R (R Z6454 u34 34) u98 98),Z459,Z459⟩,⟨Z1307,(R (R Z7452 u34 34) u98 98),Z1307,Z1307⟩,(R Z2591 u98 98),Z3694⟩,⟨⟨Z684,Z6823,Z684,Z684⟩,⟨(R u27 Z1572 27),Z7624,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2860,(R (R Z4784 u8 8) u72 72)⟩,⟨⟨Z904,(R (R Z7130 u34 34) u98 98),Z904,Z904⟩,⟨(R u57 Z2067 57),(R Z7770 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3041 91) 121),Z4962⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z5613,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1148,Z7323,Z1148,Z1148⟩,Z2441,Z3446⟩,⟨⟨(R u27 Z531 27),(R (R Z6564 u34 34) u98 98),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1384 91),Z7503,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2649,Z3776⟩,⟨⟨Z733,(R Z6857 u104 104),Z733,Z733⟩,⟨Z1623,Z7656,Z1623,Z1623⟩,Z2878,(R (R Z4813 u8 8) u72 72)⟩,⟨⟨Z935,(R (R Z7178 u34 34) u98 98),Z935,Z935⟩,⟨Z2175,(R Z7801 u104 104),Z2175,Z2175⟩,Z3187,Z5089⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5776,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1198,Z7365,Z1198,Z1198⟩,Z2467,Z3512⟩,⟨⟨Z602,Z6747,Z602,Z602⟩,⟨(R u91 Z1424 91),(R Z7539 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2686,Z3862⟩,⟨⟨Z776,(R Z7045 u104 104),Z776,Z776⟩,⟨(R Z1815 u97 97),(R (R Z7738 u34 34) u98 98),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u57 Z2929 57),(R (R Z4855 u8 8) u72 72)⟩,⟨⟨Z1021,(R Z7219 u104 104),Z1021,Z1021⟩,⟨Z2230,Z7848,Z2230,Z2230⟩,Z3245,Z5189⟩⟩,⟨⟨⟨Z300,(R (R Z6194 u34 34) u98 98),Z300,Z300⟩,⟨Z1236,(R (R Z7413 u34 34) u98 98),Z1236,Z1236⟩,Z2541,Z3579⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R Z6785 u104 104),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u30 Z1503 30),(R (R Z7593 u34 34) u98 98),(R u30 Z1503 30),(R u30 Z1503 30)⟩,(R (R Z2802 u102 102) u117 117),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z826,Z7082,Z826,Z826⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z7754 u34 34) u98 98),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,(R u57 Z2950 57),(R (R Z4885 u8 8) u72 72)⟩,⟨⟨(R (R Z1065 u5 5) u53 53),(R (R Z7253 u34 34) u98 98),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,Z2264,Z3310,Z5353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5468,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u30 Z1113 30),Z7287,(R u30 Z1113 30),(R u30 Z1113 30)⟩,Z2392,Z3385⟩,⟨⟨Z482,(R (R (R Z6537 u34 34) u98 98) u104 104),Z482,Z482⟩,⟨(R Z1354 u94 94),(R Z7464 u104 104),(R Z1354 u94 94),(R Z1354 u94 94)⟩,Z2600,Z3724⟩,⟨⟨Z701,(R (R (R Z6840 u34 34) u98 98) u104 104),Z701,Z701⟩,⟨(R u91 Z1586 91),(R (R Z7643 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2864,(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z908,(R (R Z7134 u34 34) u98 98),Z908,Z908⟩,⟨(R (R Z2112 u97 97) u109 109),Z7777,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3099,Z5014⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5659,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1158,Z7334,Z1158,Z1158⟩,Z2445,Z3470⟩,⟨⟨(R u91 Z554 91),Z6666,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1389 91),Z7510,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2656,Z3817⟩,⟨⟨Z754,(R Z6861 u104 104),Z754,Z754⟩,⟨Z1652,(R Z7664 u104 104),Z1652,Z1652⟩,Z2889,(R (R Z4822 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),(R (R Z7192 u34 34) u98 98),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2198,(R Z7808 u104 104),Z2198,Z2198⟩,Z3198,Z5103⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5849,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1208,(R Z7372 u104 104),Z1208,Z1208⟩,Z2477,Z3522⟩,⟨⟨Z608,Z6760,Z608,Z608⟩,⟨(R u91 Z1430 91),(R Z7545 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2692,Z3885⟩,⟨⟨(R Z798 u8 8),(R (R Z7058 u34 34) u98 98),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1825,(R (R (R Z7742 u34 34) u98 98) u104 104),Z1825,Z1825⟩,(R u121 Z2933 121),(R (R Z4861 u8 8) u72 72)⟩,⟨⟨Z1031,(R (R Z7228 u34 34) u98 98),Z1031,Z1031⟩,Z2234,Z3260,Z5235⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z6226,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1245,(R Z7426 u104 104),Z1245,Z1245⟩,(R Z2562 u34 34),Z3603⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z6798 u104 104),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u30 Z1511 30),(R Z7597 u104 104),(R u30 Z1511 30),(R u30 Z1511 30)⟩,Z2806,(R (R Z4758 u8 8) u72 72)⟩,⟨⟨Z830,(R Z7087 u104 104),Z830,Z830⟩,⟨(R (R Z1870 u98 98) u104 104),(R (R Z7758 u34 34) u98 98),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,(R u121 Z2977 121),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨Z1070,(R Z7257 u104 104),Z1070,Z1070⟩,Z2270,Z3316,Z5377⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5494,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u70 Z1127 70),(R (R Z7297 u34 34) u98 98),(R u70 Z1127 70),(R u70 Z1127 70)⟩,Z2418,Z3412⟩,⟨⟨Z501,(R (R Z6546 u34 34) u98 98),Z501,Z501⟩,⟨(R Z1358 u94 94),Z7471,(R Z1358 u94 94),(R Z1358 u94 94)⟩,Z2621,Z3745⟩,⟨⟨(R u70 Z708 70),(R (R Z6844 u34 34) u98 98),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u91 Z1596 91),(R (R Z7647 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2868,(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z920,Z7138,Z920,Z920⟩,⟨Z2147,Z7784,Z2147,Z2147⟩,(R u121 Z3132 121),Z5022⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5734,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1177,(R (R Z7355 u34 34) u98 98),Z1177,Z1177⟩,Z2450,Z3475⟩,⟨⟨Z576,Z6735,Z576,Z576⟩,⟨(R u91 Z1393 91),(R (R Z7525 u34 34) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2662,Z3823⟩,⟨⟨Z760,Z6875,Z760,Z760⟩,⟨Z1765,Z7680,Z1765,Z1765⟩,Z2896,(R (R Z4831 u8 8) u72 72)⟩,⟨⟨Z1000,Z7200,Z1000,Z1000⟩,⟨Z2220,(R Z7812 u104 104),Z2220,Z2220⟩,(R Z3208 u94 94),Z5117⟩⟩,⟨⟨⟨Z191,Z5974,Z191,Z191⟩,⟨(R Z1224 u8 8),Z7377,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R Z2485 u104 104),Z3546⟩,⟨⟨Z613,(R (R Z6769 u34 34) u98 98),Z613,Z613⟩,⟨Z1487,Z7569,Z1487,Z1487⟩,Z2699,(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R Z803 u8 8),Z7069,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1835,(R (R (R Z7746 u34 34) u98 98) u104 104),Z1835,Z1835⟩,(R u121 Z2940 121),(R (R Z4865 u8 8) u72 72)⟩,⟨⟨Z1035,Z7233,Z1035,Z1035⟩,Z2243,Z3273,Z5261⟩⟩,⟨⟨⟨(R u1 Z411 1),Z6286,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1252 u72 72),(R (R Z7444 u34 34) u98 98),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2571,Z3642⟩,⟨⟨Z671,(R (R Z6808 u34 34) u98 98),Z671,Z671⟩,⟨(R u30 Z1517 30),(R Z7605 u104 104),(R u30 Z1517 30),(R u30 Z1517 30)⟩,(R (R Z2827 u39 39) u53 53),(R (R Z4764 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),(R (R Z7097 u34 34) u98 98),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R Z7762 u34 34) u98 98),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,(R u121 Z2982 121),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨(R (R Z1093 u69 69) u117 117),(R Z7266 u104 104),(R (R Z1093 u69 69) u117 117),(R (R Z1093 u69 69) u117 117)⟩,Z2329,Z3321,Z5403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5433,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1099,Z7272,Z1099,Z1099⟩,(R (R Z2376 u102 102) u109 109),Z3352⟩,⟨⟨(R u65 Z443 65),(R Z6372 u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7449 u34 34) u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2585,Z3690⟩,⟨⟨Z678,Z6817,Z678,Z678⟩,⟨(R u30 Z1522 30),(R Z7611 u104 104),(R u30 Z1522 30),(R u30 Z1522 30)⟩,(R u103 Z2851 103),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨Z883,(R Z7110 u104 104),Z883,Z883⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z7767 u34 34) u98 98),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,(R u121 (R u91 Z3029 91) 121),Z4953⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z5601,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1137 70),Z7317,(R u70 Z1137 70),(R u70 Z1137 70)⟩,Z2438,Z3441⟩,⟨⟨Z509,(R (R Z6558 u34 34) u98 98),Z509,Z509⟩,⟨(R u91 Z1381 91),Z7498,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2646,Z3757⟩,⟨⟨Z724,Z6849,Z724,Z724⟩,⟨(R u30 Z1620 30),(R Z7652 u104 104),(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2874,(R (R Z4803 u8 8) u72 72)⟩,⟨⟨Z932,Z7154,Z932,Z932⟩,⟨(R Z2169 u98 98),(R Z7798 u104 104),(R Z2169 u98 98),(R Z2169 u98 98)⟩,(R u30 Z3174 30),Z5069⟩⟩,⟨⟨⟨Z141,Z5765,Z141,Z141⟩,⟨Z1195,(R (R Z7360 u34 34) u98 98),Z1195,Z1195⟩,Z2462,Z3495⟩,⟨⟨Z596,Z6744,Z596,Z596⟩,⟨(R u91 Z1421 91),(R (R Z7530 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2680,Z3854⟩,⟨⟨Z773,Z7039,Z773,Z773⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z7735 u34 34) u98 98),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R Z2909 u104 104),(R (R Z4849 u8 8) u72 72)⟩,⟨⟨Z1008,Z7214,Z1008,Z1008⟩,⟨Z2227,Z7823,Z2227,Z2227⟩,Z3234,Z5150⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),Z6022,(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨Z1231,(R Z7403 u104 104),Z1231,Z1231⟩,(R u121 Z2523 121),Z3572⟩,⟨⟨(R Z639 u5 5),Z6777,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1498 u94 94),(R (R Z7590 u34 34) u98 98),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2794,(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z819,Z7078,Z819,Z819⟩,⟨Z1853,(R (R Z7751 u34 34) u98 98),Z1853,Z1853⟩,(R u121 Z2945 121),(R (R Z4879 u8 8) u72 72)⟩,⟨⟨Z1041,(R (R Z7250 u34 34) u98 98),Z1041,Z1041⟩,Z2260,Z3304,Z5317⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z5457,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u30 Z1106 30),Z7284,(R u30 Z1106 30),(R u30 Z1106 30)⟩,(R Z2381 u102 102),Z3359⟩,⟨⟨Z462,(R (R Z6456 u34 34) u98 98),Z462,Z462⟩,⟨(R u30 Z1318 30),(R Z7453 u104 104),(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R Z2592 u98 98),Z3696⟩,⟨⟨(R u30 Z687 30),Z6824,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1580 91),Z7630,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2861,(R (R Z4785 u8 8) u72 72)⟩,⟨⟨Z905,(R (R Z7131 u34 34) u98 98),Z905,Z905⟩,⟨(R u121 Z2093 121),(R Z7771 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3074,Z4981⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z5634,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1151,(R Z7324 u104 104),Z1151,Z1151⟩,Z2442,Z3447⟩,⟨⟨(R u91 Z544 91),Z6578,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1385 91),(R Z7504 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2650,Z3780⟩,⟨⟨Z739,(R Z6858 u104 104),Z739,Z739⟩,⟨Z1626,(R Z7660 u104 104),Z1626,Z1626⟩,Z2879,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),(R Z7180 u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2179,(R Z7803 u104 104),Z2179,Z2179⟩,Z3192,Z5091⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5779,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1199,Z7366,Z1199,Z1199⟩,Z2468,Z3517⟩,⟨⟨Z604,(R (R Z6754 u34 34) u98 98),Z604,Z604⟩,⟨(R u91 Z1425 91),(R Z7540 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2689,Z3866⟩,⟨⟨Z777,Z7050,Z777,Z777⟩,⟨Z1818,(R (R Z7739 u34 34) u98 98),Z1818,Z1818⟩,(R u121 Z2930 121),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z1022,Z7222,Z1022,Z1022⟩,⟨Z2231,Z7849,Z2231,Z2231⟩,Z3247,Z5209⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z6198,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1238,(R Z7415 u104 104),Z1238,Z1238⟩,Z2548,Z3598⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z6791,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u30 Z1506 30),(R (R Z7594 u34 34) u98 98),(R u30 Z1506 30),(R u30 Z1506 30)⟩,(R (R Z2803 u102 102) u117 117),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),Z7083,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z7755 u34 34) u98 98),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,(R u57 Z2954 57),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R (R Z1066 u5 5) u53 53),(R (R Z7254 u34 34) u98 98),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,Z2265,Z3311,Z5363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5490,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1122,Z7290,Z1122,Z1122⟩,Z2401,Z3386⟩,⟨⟨Z484,(R (R (R Z6538 u34 34) u98 98) u104 104),Z484,Z484⟩,⟨(R Z1355 u94 94),(R Z7466 u104 104),(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2606,Z3727⟩,⟨⟨(R u70 Z702 70),(R (R Z6841 u34 34) u98 98),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u91 Z1590 91),(R (R (R Z7644 u34 34) u98 98) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2865,(R (R Z4789 u8 8) u72 72)⟩,⟨⟨Z909,(R (R Z7135 u34 34) u98 98),Z909,Z909⟩,⟨Z2117,Z7778,Z2117,Z2117⟩,Z3100,Z5015⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5663,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1163,(R Z7335 u104 104),Z1163,Z1163⟩,Z2446,Z3471⟩,⟨⟨(R u91 Z555 91),Z6682,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),(R (R Z7522 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2657,Z3818⟩,⟨⟨Z755,(R Z6862 u104 104),Z755,Z755⟩,⟨(R Z1653 u94 94),(R Z7665 u104 104),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2890,(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),(R Z7194 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2203,(R Z7809 u104 104),Z2203,Z2203⟩,Z3201,Z5104⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5853,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1210,(R Z7373 u104 104),Z1210,Z1210⟩,Z2480,Z3524⟩,⟨⟨Z609,Z6761,Z609,Z609⟩,⟨Z1447,Z7551,Z1447,Z1447⟩,Z2695,Z3890⟩,⟨⟨(R Z799 u8 8),Z7059,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1826,(R (R (R Z7743 u34 34) u98 98) u104 104),Z1826,Z1826⟩,(R u121 Z2934 121),(R (R Z4862 u8 8) u72 72)⟩,⟨⟨Z1032,Z7229,Z1032,Z1032⟩,Z2240,Z3262,Z5236⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z6254 u34 34) u98 98),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1249,Z7429,Z1249,Z1249⟩,(R Z2564 u34 34),Z3604⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z6800,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u30 Z1512 30),Z7598,(R u30 Z1512 30),(R u30 Z1512 30)⟩,Z2811,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u1 Z833 1),Z7088,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u38 (R u37 Z1907 37) 38),(R (R Z7759 u34 34) u98 98),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,(R u121 Z2978 121),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨Z1073,Z7260,Z1073,Z1073⟩,Z2272,Z3317,Z5378⟩⟩⟩,⟨⟨⟨⟨Z35,Z5517,Z35,Z35⟩,⟨Z1128,Z7307,Z1128,Z1128⟩,(R Z2431 u109 109),Z3413⟩,⟨⟨Z504,(R (R Z6548 u34 34) u98 98),Z504,Z504⟩,⟨(R u27 Z1377 27),Z7474,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2623,Z3752⟩,⟨⟨Z710,(R (R Z6845 u34 34) u98 98),Z710,Z710⟩,⟨(R u91 Z1597 91),(R (R Z7648 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2869,(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z925,Z7141,Z925,Z925⟩,⟨Z2155,Z7787,Z2155,Z2155⟩,(R u121 Z3138 121),Z5029⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5736,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1178,(R (R Z7356 u34 34) u98 98),Z1178,Z1178⟩,Z2451,Z3488⟩,⟨⟨Z578,Z6736,Z578,Z578⟩,⟨(R u27 Z1398 27),(R (R Z7526 u34 34) u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2663,Z3824⟩,⟨⟨Z761,Z6877,Z761,Z761⟩,⟨Z1773,Z7682,Z1773,Z1773⟩,Z2898,(R (R Z4832 u8 8) u72 72)⟩,⟨⟨Z1001,(R (R Z7205 u34 34) u98 98),Z1001,Z1001⟩,⟨Z2221,(R Z7813 u104 104),Z2221,Z2221⟩,(R Z3209 u94 94),Z5119⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z5990 u34 34) u98 98),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1225 u8 8),Z7388,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R Z2486 u104 104),Z3547⟩,⟨⟨Z614,Z6770,Z614,Z614⟩,⟨Z1493,(R Z7570 u104 104),Z1493,Z1493⟩,Z2753,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z804,Z7070,Z804,Z804⟩,⟨Z1836,(R (R (R Z7747 u34 34) u98 98) u104 104),Z1836,Z1836⟩,(R u121 Z2941 121),(R (R Z4866 u8 8) u72 72)⟩,⟨⟨Z1036,Z7234,Z1036,Z1036⟩,Z2245,Z3274,Z5264⟩⟩,⟨⟨⟨(R u1 Z415 1),Z6294,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1253 u72 72),(R (R (R Z7445 u34 34) u98 98) u104 104),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2574,Z3645⟩,⟨⟨Z672,Z6809,Z672,Z672⟩,⟨(R u30 Z1518 30),(R Z7606 u104 104),(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R (R Z2829 u39 39) u53 53),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R u65 Z862 65),(R Z7099 u104 104),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R Z7763 u34 34) u98 98),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨(R (R Z1094 u69 69) u117 117),(R Z7267 u104 104),(R (R Z1094 u69 69) u117 117),(R (R Z1094 u69 69) u117 117)⟩,(R u38 Z2346 38),Z3323,Z5404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5436,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u30 Z1100 30),Z7275,(R u30 Z1100 30),(R u30 Z1100 30)⟩,(R (R Z2377 u102 102) u109 109),Z3353⟩,⟨⟨(R u65 Z450 65),(R (R Z6410 u34 34) u98 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7450 u34 34) u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R Z2588 u98 98),Z3691⟩,⟨⟨(R u30 Z681 30),(R (R Z6819 u34 34) u98 98),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1524 30),Z7614,(R u30 Z1524 30),(R u30 Z1524 30)⟩,(R Z2854 u117 117),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨Z896,(R (R Z7128 u34 34) u98 98),Z896,Z896⟩,⟨(R (R u103 Z2009 103) u104 104),(R (R Z7768 u34 34) u98 98),(R (R u103 Z2009 103) u104 104),(R (R u103 Z2009 103) u104 104)⟩,(R u121 (R u91 Z3038 91) 121),Z4956⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5604,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u70 Z1140 70),Z7318,(R u70 Z1140 70),(R u70 Z1140 70)⟩,Z2439,Z3443⟩,⟨⟨Z510,(R (R Z6559 u34 34) u98 98),Z510,Z510⟩,⟨(R u91 Z1382 91),Z7500,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2647,Z3763⟩,⟨⟨Z726,Z6851,Z726,Z726⟩,⟨(R u30 Z1621 30),Z7653,(R u30 Z1621 30),(R u30 Z1621 30)⟩,Z2875,(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z933,Z7166,Z933,Z933⟩,⟨Z2170,(R Z7799 u104 104),Z2170,Z2170⟩,(R u30 Z3178 30),Z5078⟩⟩,⟨⟨⟨Z149,Z5771,Z149,Z149⟩,⟨Z1196,(R (R Z7361 u34 34) u98 98),Z1196,Z1196⟩,Z2464,Z3496⟩,⟨⟨Z598,Z6745,Z598,Z598⟩,⟨(R u91 Z1422 91),(R Z7531 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2684,Z3858⟩,⟨⟨Z774,(R (R Z7043 u34 34) u98 98),Z774,Z774⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7736 u34 34) u98 98),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R Z2910 u104 104),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z1013,(R (R Z7217 u34 34) u98 98),Z1013,Z1013⟩,⟨Z2228,Z7826,Z2228,Z2228⟩,Z3239,Z5153⟩⟩,⟨⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R Z6130 u34 34) u98 98),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨Z1232,Z7406,Z1232,Z1232⟩,(R u121 Z2529 121),Z3574⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z6783 u34 34) u98 98),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u30 Z1501 30),(R (R Z7591 u34 34) u98 98),(R u30 Z1501 30),(R u30 Z1501 30)⟩,Z2797,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),Z7080,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1854,(R (R Z7752 u34 34) u98 98),Z1854,Z1854⟩,(R u57 Z2948 57),(R (R Z4883 u8 8) u72 72)⟩,⟨⟨Z1042,(R (R Z7251 u34 34) u98 98),Z1042,Z1042⟩,Z2261,Z3305,Z5330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5464,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,Z7285,Z1108,Z1108⟩,Z2382,Z3382⟩,⟨⟨Z480,(R Z6464 u104 104),Z480,Z480⟩,⟨Z1321,(R Z7461 u104 104),Z1321,Z1321⟩,(R Z2593 u98 98),Z3721⟩,⟨⟨(R u30 Z690 30),Z6827,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1584 91),Z7631,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2862,(R (R Z4786 u8 8) u72 72)⟩,⟨⟨Z906,(R (R Z7132 u34 34) u98 98),Z906,Z906⟩,⟨(R u121 Z2100 121),(R Z7772 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3076,Z5012⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5636,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1152,Z7329,Z1152,Z1152⟩,Z2443,Z3449⟩,⟨⟨(R u91 Z548 91),Z6582,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1387 91),Z7506,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2651,Z3789⟩,⟨⟨Z752,(R Z6859 u104 104),Z752,Z752⟩,⟨Z1640,(R Z7662 u104 104),Z1640,Z1640⟩,Z2886,(R (R Z4816 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),Z7185,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2193,(R Z7806 u104 104),Z2193,Z2193⟩,Z3195,Z5098⟩⟩,⟨⟨⟨Z165,Z5780,Z165,Z165⟩,⟨Z1201,(R Z7370 u104 104),Z1201,Z1201⟩,Z2473,Z3519⟩,⟨⟨Z605,(R Z6756 u104 104),Z605,Z605⟩,⟨(R u91 Z1426 91),(R Z7541 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2690,Z3868⟩,⟨⟨Z781,Z7054,Z781,Z781⟩,⟨Z1823,(R (R Z7740 u34 34) u98 98),Z1823,Z1823⟩,(R u121 Z2931 121),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z1025,Z7224,Z1025,Z1025⟩,Z2232,Z3258,Z5210⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z6202 u104 104),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1240,Z7421,Z1240,Z1240⟩,Z2554,Z3599⟩,⟨⟨Z645,Z6794,Z645,Z645⟩,⟨(R u30 Z1507 30),(R (R Z7595 u34 34) u98 98),(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R (R Z2804 u102 102) u117 117),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),(R (R Z7085 u34 34) u98 98),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z7756 u34 34) u98 98),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,(R u121 Z2975 121),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨(R (R Z1067 u5 5) u53 53),(R (R Z7255 u34 34) u98 98),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,Z2267,Z3314,Z5375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5492,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1124 70),Z7291,(R u70 Z1124 70),(R u70 Z1124 70)⟩,(R (R Z2404 u39 39) u45 45),Z3388⟩,⟨⟨Z485,(R (R (R Z6539 u34 34) u98 98) u104 104),Z485,Z485⟩,⟨(R Z1356 u94 94),(R Z7467 u104 104),(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2613,Z3742⟩,⟨⟨Z704,(R (R Z6842 u34 34) u98 98),Z704,Z704⟩,⟨(R u91 Z1591 91),(R (R Z7645 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2866,(R (R Z4792 u8 8) u72 72)⟩,⟨⟨Z913,(R (R Z7136 u34 34) u98 98),Z913,Z913⟩,⟨Z2130,Z7782,Z2130,Z2130⟩,Z3103,Z5017⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5666,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1164,(R (R Z7353 u34 34) u98 98),Z1164,Z1164⟩,Z2447,Z3472⟩,⟨⟨Z560,Z6731,Z560,Z560⟩,⟨(R u91 Z1391 91),(R (R (R Z7523 u34 34) u98 98) u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2659,Z3820⟩,⟨⟨Z757,Z6868,Z757,Z757⟩,⟨(R Z1656 u94 94),Z7674,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2892,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z989,Z7197,Z989,Z989⟩,⟨Z2217,(R Z7810 u104 104),Z2217,Z2217⟩,(R Z3206 u94 94),Z5111⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5854,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1219,(R Z7375 u104 104),Z1219,Z1219⟩,(R Z2482 u104 104),Z3525⟩,⟨⟨Z611,Z6763,Z611,Z611⟩,⟨(R u30 Z1455 30),Z7566,(R u30 Z1455 30),(R u30 Z1455 30)⟩,Z2697,Z3891⟩,⟨⟨(R Z801 u8 8),(R Z7060 u104 104),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1827,(R (R (R Z7744 u34 34) u98 98) u104 104),Z1827,Z1827⟩,(R u121 Z2937 121),(R (R Z4863 u8 8) u72 72)⟩,⟨⟨Z1033,(R Z7230 u104 104),Z1033,Z1033⟩,Z2241,Z3263,Z5245⟩⟩,⟨⟨⟨Z406,Z6258,Z406,Z406⟩,⟨(R Z1250 u72 72),Z7431,(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R Z2567 u34 34),Z3613⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z6803,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u30 Z1513 30),Z7600,(R u30 Z1513 30),(R u30 Z1513 30)⟩,Z2813,(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R u1 Z836 1),Z7093,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u38 (R u37 Z1908 37) 38),(R (R Z7760 u34 34) u98 98),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,(R u121 Z2979 121),(R (R Z4900 u8 8) u72 72)⟩,⟨⟨(R (R Z1091 u69 69) u117 117),Z7261,(R (R Z1091 u69 69) u117 117),(R (R Z1091 u69 69) u117 117)⟩,Z2274,Z3319,Z5379⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5535,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u70 Z1131 70),(R (R Z7310 u34 34) u98 98),(R u70 Z1131 70),(R u70 Z1131 70)⟩,Z2435,Z3415⟩,⟨⟨Z506,(R (R Z6552 u34 34) u98 98),Z506,Z506⟩,⟨(R u91 Z1378 91),(R (R Z7491 u34 34) u98 98),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2642,Z3753⟩,⟨⟨(R u70 Z712 70),(R (R Z6846 u34 34) u98 98),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u91 Z1598 91),(R (R Z7649 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2871,(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z927,(R Z7145 u104 104),Z927,Z927⟩,⟨Z2156,Z7790,Z2156,Z2156⟩,(R u121 Z3144 121),Z5033⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5748,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1180,(R (R Z7357 u34 34) u98 98),Z1180,Z1180⟩,Z2452,Z3489⟩,⟨⟨Z580,(R (R Z6738 u34 34) u98 98),Z580,Z580⟩,⟨(R u27 Z1399 27),(R (R Z7527 u34 34) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2667,Z3825⟩,⟨⟨Z764,Z6879,Z764,Z764⟩,⟨Z1774,Z7683,Z1774,Z1774⟩,Z2900,(R (R Z4834 u8 8) u72 72)⟩,⟨⟨Z1002,(R Z7207 u104 104),Z1002,Z1002⟩,⟨Z2222,(R Z7815 u104 104),Z2222,Z2222⟩,(R Z3210 u94 94),Z5122⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z5992 u34 34) u98 98),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1226 u8 8),Z7390,(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R Z2487 u104 104),Z3548⟩,⟨⟨Z615,(R Z6771 u104 104),Z615,Z615⟩,⟨(R Z1494 u94 94),Z7574,(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R Z2775 u53 53),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z810,(R (R Z7072 u34 34) u98 98),Z810,Z810⟩,⟨Z1837,(R (R Z7748 u34 34) u98 98),Z1837,Z1837⟩,(R u121 Z2942 121),(R (R Z4867 u8 8) u72 72)⟩,⟨⟨Z1037,Z7235,Z1037,Z1037⟩,Z2248,Z3283,Z5271⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z6310 u34 34) u98 98),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7446 u34 34) u98 98),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2578,Z3649⟩,⟨⟨(R u30 Z674 30),(R Z6810 u104 104),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u30 Z1519 30),(R Z7607 u104 104),(R u30 Z1519 30),(R u30 Z1519 30)⟩,(R (R Z2830 u39 39) u53 53),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),Z7104,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u103 (R u101 Z1997 101) 103),(R (R Z7764 u34 34) u98 98),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,(R u57 (R u27 Z3012 27) 57),Z4907⟩,⟨⟨Z1095,(R Z7268 u104 104),Z1095,Z1095⟩,(R Z2352 u45 45),Z3326,Z5405⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25003 ok25003)
