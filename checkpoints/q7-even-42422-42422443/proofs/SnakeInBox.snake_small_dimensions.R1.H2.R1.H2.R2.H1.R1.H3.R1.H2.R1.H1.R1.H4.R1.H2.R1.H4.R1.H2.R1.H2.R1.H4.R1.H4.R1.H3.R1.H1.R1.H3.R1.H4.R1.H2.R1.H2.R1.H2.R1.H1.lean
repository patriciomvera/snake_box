import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s38647 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 1062971565098647572) (lf 57349)) (node (lf 57727112224777) (lf 1144021520621748288) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575583) (lf 9150593972437638709312) (lf 12953575583) (lf 12953575583)) (node (lf 66528037642281) (lf 6493893499862860808200) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 900812294652502150) (lf 3309885) (lf 891802892078989348) (lf 900812294652502150)) (node (lf 97318390243469) (lf 1026904285441196056) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925325) (lf 9298276029010826690656) (lf 1925325) (lf 1925325)) (node (lf 62129856897071) (lf 8781650052977196253192) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10330573028832560988168) (lf 3285391) (lf 999907975236354118) (lf 10330573028832560988168)) (node (lf 1482805) (lf 9371954881531346681884) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 999876089398845452) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549861) (lf 891789697939456012) (lf 16980549861) (lf 16980549861))) (node (node (lf 15101075613) (lf 878304192522305566) (lf 15101075613) (lf 15101075613)) (node (lf 16845856923) (lf 8412553061706957799468) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161194654) (lf 999897535378866224) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1153060609204256956) (lf 8781496933888400261134) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1597575) (lf 3440913) (lf 8781388854094412939290) (lf 1597575)) (node (lf 128104984289445) (lf 1135023667417153620) (lf 128104984289445) (lf 128104984289445)) (node (lf 12953575613) (lf 1144030867007455316) (lf 12953575613) (lf 12953575613)) (node (lf 1117020816129425608) (lf 1044909887320129544) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5301854223) (lf 3162439) (lf 9445777891021384646692) (lf 5301854223)) (node (lf 11879702671) (lf 6641602571436743295004) (lf 11879702671) (lf 11879702671)) (node (lf 6375989263) (lf 630578722608611336) (lf 6375989263) (lf 6375989263)) (node (lf 1144045712696787118) (lf 8559928838321111941132) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 981886983818403986) (lf 3449251) (lf 1071984262045827160) (lf 981886983818403986)) (node (lf 319511) (lf 900825489194090526) (lf 319511) (lf 319511)) (node (lf 12691900407449987481624) (lf 78073311690766) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 66528306077785) (lf 8781695091172493295628) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 29140078338083) (lf 1035935127954047016) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738221912093) (lf 954857686519414828) (lf 35738221912093) (lf 35738221912093)) (node (lf 15504023779) (lf 1153057306910392380) (lf 15504023779) (lf 15504023779)) (node (lf 9408965512754617893054) (lf 8781695092272004923406) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 8191246166121964421146) (lf 9463472261)) (node (lf 15772016813) (lf 1144039662764933220) (lf 15772016813) (lf 15772016813)) (node (lf 1859779) (lf 1135043458961997944) (lf 1859779) (lf 1859779)) (node (lf 16846282987) (lf 738665111585325064) (lf 16846282987) (lf 16846282987))) (node (node (lf 1812111379) (lf 3277145) (lf 1044931877553242160) (lf 1812111379)) (node (lf 26941189365801) (lf 7084360458003596869660) (lf 26941189365801) (lf 26941189365801)) (node (lf 13826097352) (lf 1112497968739041288) (lf 13826097352) (lf 13826097352)) (node (lf 111830139851395718072385586) (lf 6493947545257412608012) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914386186381) (lf 3211649) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515577) (lf 8412580081105698816040) (lf 1515577) (lf 1515577)) (node (lf 8389353501) (lf 127555362160660) (lf 8389353501) (lf 8389353501)) (node (lf 8523849851) (lf 6051225688587089690638) (lf 8523849851) (lf 8523849851))) (node (node (lf 99517413531813) (lf 1035935128356700206) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021045) (lf 954858786031042606) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307766132901) (lf 1071978769118249054) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889525313) (lf 90165859352596) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 9445777885523826507802) (lf 13355835527)) (node (lf 59927477723173) (lf 7822230218754297856024) (lf 59927477723173) (lf 59927477723173)) (node (lf 8486430125394151096454) (lf 9371972926716181774420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314407980) (lf 8560136001704948105224) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5838725143) (lf 3424613) (lf 9445624781828193304636) (lf 5838725143)) (node (lf 106114751783085) (lf 1035937875927810076) (lf 106114751783085) (lf 106114751783085)) (node (lf 696341) (lf 639588120886624268) (lf 696341) (lf 696341)) (node (lf 9224480056518695862450) (lf 8781388846397831544844) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14966579343) (lf 878294296783290396) (lf 14966579343) (lf 14966579343)) (node (lf 12953526425) (lf 8412724196293774934056) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 846775147242684452) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8658067565) (lf 8707601871202370748430) (lf 8658067565) (lf 8658067565))) (node (node (lf 3154452519) (lf 954870335869190202) (lf 3154452519) (lf 3154452519)) (node (lf 9298023808194401632412) (lf 8265096210403906191418) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407143297191) (lf 5239505895649074839560) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224751809) (lf 1044938474622779412) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 90119) (lf 3260681) (lf 1071984262045827092) (lf 90119)) (node (lf 89464347790445215167578120) (lf 126457260564582) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 17114325179) (lf 1116998268758130752) (lf 17114325179) (lf 17114325179)) (node (lf 13282196226605860044840) (lf 8190993954647226564616) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 221195) (lf 3408193) (lf 8781541981979301953572) (lf 221195)) (node (lf 130304007577741) (lf 8264852999531353325596) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794243) (lf 1117018059967430756) (lf 1794243) (lf 1794243)) (node (lf 110621361578709332567834702) (lf 9445777875628221857800) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1269787) (lf 3482023) (lf 8707863110767084290118) (lf 1269787)) (node (lf 93091568007182266614972436) (lf 9371972895929856196636) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526426882133) (lf 1112516660705427468) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443547829) (lf 8781541968785162420236) (lf 16443547829) (lf 16443547829))) (node (node (lf 1008911880251736216) (lf 1035935127282958366) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 35738222026797) (lf 9150449846254446313516) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338137) (lf 1071953475719815216) (lf 6510338137) (lf 6510338137)) (node (lf 115457138711704186634747998) (lf 8707754993589701623822) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 873787397950718084) (lf 3195157) (lf 792718202718519322) (lf 873787397950718084)) (node (lf 101716705222793) (lf 1117010368419266646) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115557171377) (lf 1144037464077221984) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117020815994978472) (lf 6051225685288554807304) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 113260302033030) (lf 3293511) (lf 846773492874969136) (lf 113260302033030)) (node (lf 105015240155279) (lf 7822194192156302082076) (lf 105015240155279) (lf 105015240155279)) (node (lf 1958095) (lf 639585921863368712) (lf 1958095) (lf 1958095)) (node (lf 62129856946225) (lf 693631310173995020) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 33537051025429) (lf 3187075) (lf 1153052355081388120) (lf 33537051025429)) (node (lf 1515687) (lf 1026907583976079390) (lf 1515687) (lf 1515687)) (node (lf 1007707) (lf 1112485874513608718) (lf 1007707) (lf 1007707)) (node (lf 113643749955258445950943288) (lf 9445804899425009385484) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 55528894341157) (lf 1144021519011135528) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570810925) (lf 9150548925446248644652) (lf 68723570810925) (lf 68723570810925)) (node (lf 8634112179769926238370) (lf 1071965574978715718) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841377) (lf 9445804900524521013262) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1105927) (lf 3260709) (lf 9445624763136495632410) (lf 1105927)) (node (lf 128654538801314) (lf 1144040762276560998) (lf 128654538801314) (lf 128654538801314)) (node (lf 178127595274244) (lf 8412679184486756958292) (lf 178127595274244) (lf 178127595274244)) (node (lf 1941613) (lf 8781388844198808289288) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 3277149) (lf 8560289146082511536176) (lf 29139004497941)) (node (lf 3288719401) (lf 7084387479601361141788) (lf 3288719401) (lf 3288719401)) (node (lf 5839167571) (lf 1112516660436992008) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 8191048000041778364428) (lf 2007251) (lf 2007251))) (node (node (lf 52228882915343) (lf 878300893584719896) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639541) (lf 1035937876733116456) (lf 8120639541) (lf 8120639541)) (node (lf 8389304349) (lf 130849266098196) (lf 8389304349) (lf 8389304349)) (node (lf 17114833147) (lf 693632413846421518) (lf 17114833147) (lf 17114833147))) (node (node (lf 125906229469349) (lf 1144021519413788718) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557138589) (lf 8412553066105004310580) (lf 106115557138589) (lf 106115557138589)) (node (lf 1062977070778040484) (lf 1062977067421630568) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926620958785) (lf 1071946878649925652) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 2751668233) (lf 3522869) (lf 792723700276658212) (lf 2751668233)) (node (lf 11068532865974057410572) (lf 1026930676404617240) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 13490512009) (lf 1144030862041284692) (lf 13490512009) (lf 13490512009)) (node (lf 139104127639725) (lf 891787498916200456) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429659287) (lf 3424615) (lf 1071960072789884988) (lf 14429659287)) (node (lf 97318457409704) (lf 8265096193911231774748) (lf 97318457409704) (lf 97318457409704)) (node (lf 16376307922) (lf 806229005090111500) (lf 16376307922) (lf 16376307922)) (node (lf 8121131093) (lf 792710506137124876) (lf 8121131093) (lf 8121131093))) (node (node (lf 122608365592731) (lf 878307490923020316) (lf 122608365592731) (lf 122608365592731)) (node (lf 16711622809) (lf 8486529186987256873000) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862875) (lf 999897534573559844) (lf 140202833862875) (lf 140202833862875)) (node (lf 8389500989) (lf 7305703364793423233038) (lf 8389500989) (lf 8389500989))) (node (node (lf 11745435815) (lf 1116999922454822970) (lf 11745435815) (lf 11745435815)) (node (lf 4362592315) (lf 1135009369001164858) (lf 4362592315) (lf 4362592315)) (node (lf 9076870068535266164902) (lf 6493884492663606050824) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1157564759124410560) (lf 108857557303316) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 1153052355081388052) (lf 286739)) (node (lf 97318121824421) (lf 139651400097918) (lf 97318121824421) (lf 97318121824421)) (node (lf 1581121) (lf 9372062987713613070400) (lf 1581121) (lf 1581121)) (node (lf 128108608659625) (lf 9445372551661757775880) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 94568470126724) (lf 3522881) (lf 1071946878650351652) (lf 94568470126724)) (node (lf 130304812884109) (lf 9371657643955939688476) (lf 130304812884109) (lf 130304812884109)) (node (lf 1941709) (lf 1144040757645934694) (lf 1941709) (lf 1941709)) (node (lf 110621361574202983892762670) (lf 639588114242846732) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 85232590957988797898440714) (lf 3424627) (lf 9445777909713082318918) (lf 85232590957988797898440714)) (node (lf 9002857885867424759972) (lf 1134992876326748188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882073) (lf 1112518859728715788) (lf 66526426882073) (lf 66526426882073)) (node (lf 1040503) (lf 1062926485121859596) (lf 1040503) (lf 1040503))) (node (node (lf 1335331) (lf 1144021518340046878) (lf 1335331) (lf 1335331)) (node (lf 33539064504349) (lf 1026930677746794540) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585337444088922200) (lf 1153018270221000752) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 141304358887615) (lf 1062927584633487374) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 8781442897289941483546) (lf 2483101701)) (node (lf 6789194545579406164104) (lf 123152819290123) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 17248559293) (lf 1135032463845720164) (lf 17248559293) (lf 17248559293)) (node (lf 8255283307) (lf 8191047997842755108872) (lf 8255283307) (lf 8255283307))) (node (node (lf 1006739465) (lf 3244363) (lf 8781496952580097933360) (lf 1006739465)) (node (lf 16040452263) (lf 9150359765465805717532) (lf 16040452263) (lf 16040452263)) (node (lf 13893165199) (lf 806234502379896840) (lf 13893165199) (lf 13893165199)) (node (lf 70926084186217) (lf 891789696731086860) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 4093878299) (lf 3416479) (lf 8781713150650979549278) (lf 4093878299)) (node (lf 1466519) (lf 7084333443002902364200) (lf 1466519) (lf 1466519)) (node (lf 16846151899) (lf 1044933529370951694) (lf 16846151899) (lf 16846151899)) (node (lf 136905641238713) (lf 846754799297921038) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88255274414891845003001860) (lf 1026927928967725100) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 95509714816837451367415836) (lf 1116987273641852972) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 59930430971941) (lf 129754385449048) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023808577) (lf 84668301131796) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764917767) (lf 3408169) (lf 1071941381092212762) (lf 4764917767)) (node (lf 1417261) (lf 1135043458626453624) (lf 1417261) (lf 1417261)) (node (lf 1468220762757849094) (lf 9371909876321398472788) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 59930565189677) (lf 792708307113869320) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 83417800140907063963435012) (lf 3211615) (lf 8707908134668730171440) (lf 83417800140907063963435012)) (node (lf 4362477613) (lf 837755300114546716) (lf 4362477613) (lf 4362477613)) (node (lf 14698602707) (lf 1112518859460280328) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 9445426597056309575692) (lf 2023635) (lf 2023635))) (node (node (lf 10551960982613777367054) (lf 963877532842246168) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 3825541145) (lf 7896161319033439420456) (lf 3825541145) (lf 3825541145)) (node (lf 1567320846086340636) (lf 98416626171930) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 17114816747) (lf 8781343811501069385742) (lf 17114816747) (lf 17114816747))) (node (node (lf 125906229436549) (lf 954870335466537012) (lf 125906229436549) (lf 125906229436549)) (node (lf 139101174472861) (lf 1144024268595511348) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 1112519965414375528) (lf 1892455) (lf 1892455)) (node (lf 116061638510494949099438144) (lf 96762929217556) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 110512261111943) (lf 3522871) (lf 8781442902787499622436) (lf 110512261111943)) (node (lf 15906250925) (lf 8265096191712208519192) (lf 15906250925) (lf 15906250925)) (node (lf 745551) (lf 9150593984532266614870) (lf 745551) (lf 745551)) (node (lf 1135037413930598604) (lf 9445624753240890982408) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14429708439) (lf 3244397) (lf 8781650081564498575420) (lf 14429708439)) (node (lf 434227) (lf 9298113862040845713436) (lf 434227) (lf 434227)) (node (lf 52232775721043) (lf 806241099718197260) (lf 52232775721043) (lf 52232775721043)) (node (lf 8389566517) (lf 8781442889593360089100) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671595673) (lf 1026927927893983260) (lf 10671595673) (lf 10671595673)) (node (lf 94905178124558541550665754) (lf 1035920280788975656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862863) (lf 1071955128611618852) (lf 140202833862863) (lf 140202833862863)) (node (lf 139105067180221) (lf 8707655914397899292686) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11745419399) (lf 954870336271843392) (lf 11745419399) (lf 11745419399)) (node (lf 4228341807) (lf 1144024269400817728) (lf 4228341807) (lf 4228341807)) (node (lf 66527500755045) (lf 8190984947447971807240) (lf 66527500755045) (lf 66527500755045)) (node (lf 1157563659344150720) (lf 1071965570347876372) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 738675007189975066) (lf 1335429)) (node (lf 128104984289447) (lf 1035944475614822484) (lf 128104984289447) (lf 128104984289447)) (node (lf 11806492703664705601592) (lf 1026937276695609428) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136904835899593) (lf 846751500763037704) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828892453707908) (lf 3227973) (lf 8781650068370359042084) (lf 918828892453707908)) (node (lf 11142112670088899641358) (lf 8486258964412544385052) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6375989319) (lf 9372081032898448162936) (lf 6375989319) (lf 6375989319)) (node (lf 140203773255855) (lf 6936615359831718608908) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 120409073901723) (lf 3252619) (lf 1062971565098647640) (lf 120409073901723)) (node (lf 516153) (lf 9372080982320913285148) (lf 516153) (lf 516153)) (node (lf 66526963769369) (lf 1112519959240359948) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089207) (lf 8707863078881247084556) (lf 2089207) (lf 2089207))) (node (node (lf 1368227) (lf 878304193193394216) (lf 1368227) (lf 1368227)) (node (lf 68723570860061) (lf 1144024268058640428) (lf 68723570860061) (lf 68723570860061)) (node (lf 2105569) (lf 1071960072789655603) (lf 2105569) (lf 2105569)) (node (lf 9445881521099734106334) (lf 8707863079980758712334) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 106501) (lf 3195163) (lf 8560136011600552755226) (lf 106501)) (node (lf 8560118009301034123400) (lf 1035953271707844708) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 17248559281) (lf 1144040762612105318) (lf 17248559281) (lf 17248559281)) (node (lf 15906726115) (lf 9445426594857286320136) (lf 15906726115) (lf 15906726115))) (node (node (lf 149534520999944) (lf 3162451) (lf 8560181059691454447664) (lf 149534520999944)) (node (lf 131403384938639) (lf 8264925057125391384604) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101190345) (lf 806241099449761800) (lf 15101190345) (lf 15101190345)) (node (lf 111225898279995991999184944) (lf 1062926485121302540) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 4093878285) (lf 3441023) (lf 9445795942803289505896) (lf 4093878285)) (node (lf 1368215) (lf 9297969753449839362088) (lf 1368215) (lf 1368215)) (node (lf 1126021967331868826) (lf 1112519959374577678) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153058410315284664) (lf 1044913185855012878) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99517145063587) (lf 1144021519279570988) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557187741) (lf 954873083842953262) (lf 106115557187741) (lf 106115557187741)) (node (lf 107598678076773038304280612) (lf 140754065293400) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926889590897) (lf 1153006175592333332) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 11208302727) (lf 3457325) (lf 8781650062872800903194) (lf 11208302727)) (node (lf 33538393350157) (lf 900814493674995736) (lf 33538393350157) (lf 33538393350157)) (node (lf 127007083520135) (lf 9298167936022699835476) (lf 127007083520135) (lf 127007083520135)) (node (lf 68727060930605) (lf 8781442887394336833544) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 83418980840616371454885892) (lf 3490145) (lf 891816086218522684) (lf 83418980840616371454885892)) (node (lf 7583703081) (lf 7822284264148849655836) (lf 7583703081) (lf 7583703081)) (node (lf 729173) (lf 1153019920025387016) (lf 729173) (lf 729173)) (node (lf 2056371) (lf 738667310608580620) (lf 2056371) (lf 2056371))) (node (node (lf 14966579355) (lf 1116999920173121560) (lf 14966579355) (lf 14966579355)) (node (lf 12416622761) (lf 9150539916047970631720) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001951) (lf 1112518860668239898) (lf 53332690001951) (lf 53332690001951)) (node (lf 9372081034554964132026) (lf 7305649321597894688782) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8412526037914533249156) (lf 107214464221236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100905906333) (lf 9150449853951027707962) (lf 139100905906333) (lf 139100905906333)) (node (lf 108203214782563847118798886) (lf 1071986465699643500) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969569) (lf 1071953475719790612) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 110512261243017) (lf 3506491) (lf 8560136017098110894116) (lf 110512261243017)) (node (lf 12684992653) (lf 9298113859841822457880) (lf 12684992653) (lf 12684992653)) (node (lf 1486246157188972554) (lf 9298185957018279116896) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 9298226494919463764140) (lf 1071931485487562760) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 48929945346057) (lf 3162479) (lf 9445777904215524180028) (lf 48929945346057)) (node (lf 1482931) (lf 8412724189696705167388) (lf 1482931) (lf 1482931)) (node (lf 122609976631495) (lf 891811141905858572) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980582645) (lf 8191201122429109239820) (lf 16980582645) (lf 16980582645))) (node (node (lf 15100797081) (lf 1144021518205829148) (lf 15100797081) (lf 15100797081)) (node (lf 12685107355) (lf 6862999537914772619308) (lf 12685107355) (lf 12685107355)) (node (lf 140202699612319) (lf 891811144321777712) (lf 140202699612319) (lf 140202699612319)) (node (lf 1153060609606975724) (lf 846754801177296910) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1384489) (lf 1035935129564659776) (lf 1384489) (lf 1384489)) (node (lf 8523341871) (lf 9150539929242110165056) (lf 8523341871) (lf 8523341871)) (node (lf 66527500754985) (lf 9445363544462503018504) (lf 66527500754985) (lf 66527500754985)) (node (lf 3252619) (lf 129749620555796) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 1071978764487606292) (lf 90117)) (node (lf 57727649128457) (lf 116561655005195) (lf 57727649128457) (lf 57727649128457)) (node (lf 17114341567) (lf 9371954901322555981888) (lf 17114341567) (lf 17114341567)) (node (lf 13282196226605860044900) (lf 6936615357632695353352) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 900812294652502148) (lf 3326269) (lf 8191246171619522560036) (lf 900812294652502148)) (node (lf 130304007577765) (lf 9372080980121890029592) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695939) (lf 9372063005305799114848) (lf 1695939) (lf 1695939)) (node (lf 69826572574767) (lf 9445732839631948070920) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268893321) (lf 3309935) (lf 1062958370959065158) (lf 10268893321)) (node (lf 33538661720085) (lf 1026906484464451612) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553853078) (lf 999897532962947084) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549845) (lf 8191246158425383026700) (lf 16980549845) (lf 16980549845))) (node (node (lf 15101075609) (lf 878307491057238046) (lf 15101075609) (lf 15101075609)) (node (lf 9224227824150620029082) (lf 900825490133614636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161129118) (lf 1112511165563125808) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2089087) (lf 9445579720543152078862) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3457297) (lf 9445471640749164757018) (lf 1335443)) (node (lf 101716168319113) (lf 1144030866671910996) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953575601) (lf 1008923977697722454) (lf 12953575601) (lf 12953575601)) (node (lf 1117020816129425576) (lf 1062924286098046984) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 81605370723245044522893318) (lf 3211591) (lf 8781713118765142343716) (lf 81605370723245044522893318)) (node (lf 16040468655) (lf 6862963500321660567580) (lf 16040468655) (lf 16040468655)) (node (lf 7449731087) (lf 1112466082901360648) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712428351662) (lf 8707502790911056789516) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 981886983952621714) (lf 3473785) (lf 1153049056546455640) (lf 981886983952621714)) (node (lf 93696104730989123072213014) (lf 954873082769211422) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 806234502782550030) (lf 1794139) (lf 1794139)) (node (lf 70926621024345) (lf 9445777877827245113356) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 29140078370853) (lf 107213658914856) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311917) (lf 9150539918246993887276) (lf 68723839311917) (lf 68723839311917)) (node (lf 15772459235) (lf 1112516664597741638) (lf 15772459235) (lf 15772459235)) (node (lf 2105473) (lf 9445777878926756741134) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 8560181047596826542106) (lf 11074084997)) (node (lf 15772115117) (lf 126456924340326) (lf 15772115117) (lf 15772115117)) (node (lf 21744091220) (lf 1144050658216755320) (lf 21744091220) (lf 21744091220)) (node (lf 1958123) (lf 8191093033839028895752) (lf 1958123) (lf 1958123))) (node (node (lf 10403111059) (lf 3178845) (lf 1062946276331159600) (lf 10403111059)) (node (lf 35737416622125) (lf 8412526031313100505116) (lf 35737416622125) (lf 35737416622125)) (node (lf 15034073292) (lf 98415418212360) (lf 15034073292) (lf 15034073292)) (node (lf 2023669) (lf 6936669403027247153164) (lf 2023669) (lf 2023669))) (node (node (lf 12684861581) (lf 3309953) (lf 12684861581) (lf 12684861581)) (node (lf 4362543157) (lf 864783494948585512) (lf 4362543157) (lf 4362543157)) (node (lf 8389402709) (lf 135805256138772) (lf 8389402709) (lf 8389402709)) (node (lf 8389615723) (lf 6493947546356924235790) (lf 8389615723) (lf 8389615723))) (node (node (lf 95119098552453) (lf 107214061568046) (lf 95119098552453) (lf 95119098552453)) (node (lf 103916399599773) (lf 1008901981559586862) (lf 103916399599773) (lf 103916399599773)) (node (lf 134706081079461) (lf 1112519964743286878) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889394241) (lf 999889283538255892) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 8781713113267584204826) (lf 13355901063)) (node (lf 59926403915789) (lf 9150395792063801491480) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 1035944470044786772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788191944845590572) (lf 8707709954294892953608) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10268893331) (lf 3457381) (lf 999902477678215228) (lf 10268893331)) (node (lf 106114751783081) (lf 109961632677916) (lf 106114751783081) (lf 106114751783081)) (node (lf 16376307922) (lf 1112467182681440268) (lf 16376307922) (lf 16376307922)) (node (lf 2007157) (lf 9445471633052583362572) (lf 2007157) (lf 2007157))) (node (node (lf 14966841503) (lf 878297595318222876) (lf 14966841503) (lf 14966841503)) (node (lf 16711688377) (lf 1008898683024703528) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 1112497970618089508) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492541) (lf 8781388847497343172622) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6912548903) (lf 963877535123947578) (lf 6912548903) (lf 6912548903)) (node (lf 9298010295745849426076) (lf 9150539925943575281722) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076870068535266394310) (lf 630578715964833800) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224555201) (lf 1062952873400696852) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 155655) (lf 3326217) (lf 1153049056546455572) (lf 155655)) (node (lf 89464347826474012186542088) (lf 13423370352) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12819226783) (lf 1135012667536048192) (lf 12819226783) (lf 12819226783)) (node (lf 13282196226605860028456) (lf 8559928836122088685576) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1155085) (lf 3440961) (lf 999889283538681892) (lf 1155085)) (node (lf 103915460010125) (lf 8412426952121298173980) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925315) (lf 1135032458745348196) (lf 1925315) (lf 1925315)) (node (lf 110620845065368920025317422) (lf 8781713103371979554824) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 32437673631771) (lf 3539313) (lf 8781650087062056714310) (lf 32437673631771)) (node (lf 103916265447589) (lf 1035913683719208988) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106603545) (lf 1062926485121556492) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443416757) (lf 9445624755439914237964) (lf 16443416757) (lf 16443416757))) (node (node (lf 123158188507292) (lf 107212987826206) (lf 123158188507292) (lf 123158188507292)) (node (lf 35738222026781) (lf 9371810775139363586092) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657838175) (lf 1071955129416925232) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711704186634747966) (lf 9445624756539425865742) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1089541) (lf 3227925) (lf 8191147086930162090010) (lf 1089541)) (node (lf 128105521225897) (lf 1135024766928781398) (lf 128105521225897) (lf 128105521225897)) (node (lf 12953559225) (lf 1035953272043389028) (lf 12953559225) (lf 12953559225)) (node (lf 1925227) (lf 6493947543058389352456) (lf 1925227) (lf 1925227))) (node (node (lf 113261375774854) (lf 3342663) (lf 8191201142220318539824) (lf 113261375774854)) (node (lf 131404458762415) (lf 8264916049926136627228) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695887) (lf 1112467182413004808) (lf 1695887) (lf 1695887)) (node (lf 70926084202601) (lf 738667307118788620) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1946378261) (lf 3219847) (lf 8707908159957497610334) (lf 1946378261)) (node (lf 1515671) (lf 8412490009113151242280) (lf 1515671) (lf 1515671)) (node (lf 745499) (lf 135799216209934) (lf 745499) (lf 745499)) (node (lf 113643749955258445950812216) (lf 693632409685622798) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 88253503491431971867082756) (lf 878300894926897196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570810909) (lf 1008900882047959084) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 122057803939928) (lf 1876069) (lf 1876069)) (node (lf 70927023841345) (lf 792718200033984532) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 999883785980543002) (lf 1006706695)) (node (lf 128655344124076) (lf 136352529055856) (lf 128655344124076) (lf 128655344124076)) (node (lf 178127595274244) (lf 963886876006727764) (lf 178127595274244) (lf 178127595274244)) (node (lf 68727060930667) (lf 9445471630853560107016) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 46731190542357) (lf 3293533) (lf 8707863098672456384560) (lf 46731190542357)) (node (lf 4362477615) (lf 7822257242551085383708) (lf 4362477615) (lf 4362477615)) (node (lf 12470404365078758055954) (lf 1062924286098300936) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 2007219) (lf 8559982881516640485388) (lf 2007219) (lf 2007219))) (node (node (lf 52228882882575) (lf 878304192119652376) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362543145) (lf 109962437984296) (lf 4362543145) (lf 4362543145)) (node (lf 1567320846489043028) (lf 130853897093140) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 16980599019) (lf 8191048001141289992206) (lf 16980599019) (lf 16980599019))) (node (node (lf 125905424130181) (lf 878304193998700596) (lf 125905424130181) (lf 125905424130181)) (node (lf 139101174472885) (lf 900825490670485556) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099005867797004452) (lf 1112518865902731368) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926084087873) (lf 1153011673150554132) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 9740061028098481635332) (lf 3359031) (lf 8191147092427720228900) (lf 9740061028098481635332)) (node (lf 11879686309) (lf 109961364242456) (lf 11879686309) (lf 11879686309)) (node (lf 128106595147913) (lf 9298276022413756923988) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590605) (lf 8191246156226359771144) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546515) (lf 3309929) (lf 1153024867290513468) (lf 10671546515)) (node (lf 105564995961004) (lf 8412670146501176623132) (lf 105564995961004) (lf 105564995961004)) (node (lf 16376307922) (lf 1112473779751305228) (lf 16376307922) (lf 16376307922)) (node (lf 8121131061) (lf 8191147079233580695564) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218043535) (lf 109964250284060) (lf 122606218043535) (lf 122606218043535)) (node (lf 9150449853405299277976) (lf 1026913081534218280) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025195679) (lf 1112511164757819428) (lf 123710025195679) (lf 123710025195679)) (node (lf 114852675792889672658419772) (lf 792711605648752654) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15503532199) (lf 1135014320964337722) (lf 15503532199) (lf 15503532199)) (node (lf 4362592303) (lf 954873085050912832) (lf 4362592303) (lf 4362592303)) (node (lf 9076870067985174806694) (lf 6936606350433440595976) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9482770506747171569856) (lf 999907975236206612) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 9518673074317735018500) (lf 3260685) (lf 6493992588950267789338) (lf 9518673074317735018500)) (node (lf 92919941079177) (lf 963886881576763476) (lf 92919941079177) (lf 92919941079177)) (node (lf 70922862567473) (lf 9372081002112122585152) (lf 70922862567473) (lf 70922862567473)) (node (lf 136904835915977) (lf 693629111150739464) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112160656171140) (lf 3547567) (lf 1153011673150980132) (lf 112160656171140)) (node (lf 8707709976289488437388) (lf 7822176177757792567324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679501) (lf 1135043453861691504) (lf 1679501) (lf 1679501)) (node (lf 131407411994799) (lf 5682236762817187397644) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85232590957989897410068490) (lf 3473779) (lf 8781713137456840015942) (lf 85232590957989897410068490)) (node (lf 1098981675520925874) (lf 1144000075715706908) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 66526963769429) (lf 1071933684510515212) (lf 66526963769429) (lf 66526963769429)) (node (lf 974951) (lf 1071933684510818316) (lf 974951) (lf 974951))) (node (node (lf 11208532131) (lf 878296496611885096) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860085) (lf 109962706419756) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821471) (lf 103366106218556) (lf 17248821471) (lf 17248821471)) (node (lf 141304358756543) (lf 1071934784022446094) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 73733) (lf 3424537) (lf 9445525683944693301274) (lf 73733)) (node (lf 8560118009301034123428) (lf 123158389456992) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12953526449) (lf 1144039663100477540) (lf 12953526449) (lf 12953526449)) (node (lf 7449960547) (lf 8559982879317617229832) (lf 7449960547) (lf 7449960547))) (node (node (lf 3288457229) (lf 3260747) (lf 9445579739234849751088) (lf 3288457229)) (node (lf 12819226767) (lf 9297933718055750565916) (lf 12819226767) (lf 12819226767)) (node (lf 16040845519) (lf 738665113665699848) (lf 16040845519) (lf 16040845519)) (node (lf 62129722695729) (lf 76971719688204) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 33537050976269) (lf 3539325) (lf 9445795937305731367006) (lf 33537050976269)) (node (lf 1564839) (lf 783718701655769128) (lf 1564839) (lf 1564839)) (node (lf 14967070875) (lf 1112516660839645198) (lf 14967070875) (lf 14967070875)) (node (lf 141303956185273) (lf 891790796242714638) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88255274414894044026257412) (lf 107213927350316) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 95509714830349899516968988) (lf 1135001672419770412) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7047258149) (lf 135805524607064) (lf 7047258149) (lf 7047258149)) (node (lf 70927023743073) (lf 999883785980035092) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4765048839) (lf 3424553) (lf 1153006175592841242) (lf 4765048839)) (node (lf 33538393350181) (lf 1144050657881211000) (lf 33538393350181) (lf 33538393350181)) (node (lf 1468229558850871302) (lf 8412724220483030745172) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 68726792478765) (lf 8191147077034557440008) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 83418980732527781374738436) (lf 3277151) (lf 8781695110963702595632) (lf 83418980732527781374738436)) (node (lf 7583703085) (lf 9150422815860589019164) (lf 7583703085) (lf 7583703085)) (node (lf 14430134419) (lf 1071931485487259656) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 6493992581253686394892) (lf 2023603) (lf 2023603))) (node (node (lf 10671579287) (lf 1026927927625547800) (lf 10671579287) (lf 10671579287)) (node (lf 8120639529) (lf 8265096200508301541416) (lf 8120639529) (lf 8120639529)) (node (lf 1567320846488993820) (lf 999897533902471194) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 17114816731) (lf 9445426598155821203470) (lf 17114816731) (lf 17114816731))) (node (node (lf 6641602578041397330052) (lf 963877534721294388) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 103915996946589) (lf 8265096207105371308084) (lf 103915996946589) (lf 103915996946589)) (node (lf 57731273482311) (lf 1153049059969204328) (lf 57731273482311) (lf 57731273482311)) (node (lf 141304359002361) (lf 999895880608120852) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 92919001325701) (lf 3359035) (lf 9445525689442251440164) (lf 92919001325701)) (node (lf 12684992677) (lf 8412670144302153367576) (lf 12684992677) (lf 12684992677)) (node (lf 876623) (lf 1026938370301657174) (lf 876623) (lf 876623)) (node (lf 1135037413930598572) (lf 999873890375893000) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14429642887) (lf 3260781) (lf 9445732868219250393148) (lf 14429642887)) (node (lf 483379) (lf 9371900838335818137628) (lf 483379) (lf 483379)) (node (lf 48934106587207) (lf 792710508217499660) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852564565) (lf 9445525676248111906828) (lf 7852564565) (lf 7852564565))) (node (node (lf 12953313437) (lf 107212853608476) (lf 12953313437) (lf 12953313437)) (node (lf 11585104750433446281242) (lf 9150620980841263448104) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 140202833862815) (lf 1112519960850972708) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719037) (lf 8781442890692871716878) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15503581351) (lf 963877535526600768) (lf 15503581351) (lf 15503581351)) (node (lf 4228341791) (lf 8265096213702441074752) (lf 4228341791) (lf 4228341791)) (node (lf 57731273498665) (lf 8559919828922833928200) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162371) (lf 1153030364848504852) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 8191093043734633545754) (lf 1597573)) (node (lf 128104447402121) (lf 116555749425163) (lf 128104447402121) (lf 128104447402121)) (node (lf 11806492703664705601584) (lf 116561655234644) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 136904835899561) (lf 891787497707831304) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1171471) (lf 3260741) (lf 9445732855025110859812) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 756690506821730332) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731143) (lf 135805524607027) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712696983758) (lf 7305550241306580729868) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 837756402579759250) (lf 3375481) (lf 1071978764487606360) (lf 837756402579759250)) (node (lf 466983) (lf 756691606333358110) (lf 466983) (lf 466983)) (node (lf 12691900407449987498068) (lf 1153019920293822476) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2023655) (lf 8781650055176219508748) (lf 2023655) (lf 2023655))) (node (node (lf 1859747) (lf 878307491728326696) (lf 1859747) (lf 1859747)) (node (lf 35738221977645) (lf 7896161321232462676012) (lf 35738221977645) (lf 35738221977645)) (node (lf 6913040483) (lf 1071960077420576828) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106302) (lf 8781650056275731136526) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483200005) (lf 3244315) (lf 8707709964190497603610) (lf 2483200005)) (node (lf 8560118009301034107016) (lf 125357412712548) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9445602264933595545776) (lf 136352864600176) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16846266603) (lf 6493992579054663139336) (lf 16846266603) (lf 16846266603))) (node (node (lf 149536802717704) (lf 3195219) (lf 8707755012281399296048) (lf 149536802717704)) (node (lf 131404458745999) (lf 8412499009715336232988) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101173961) (lf 792708309194244104) (lf 15101173961) (lf 15101173961)) (node (lf 13577380161132323209264) (lf 1071933684510261260) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10478020865789331144716) (lf 3473791) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2023591) (lf 8412553059507934543912) (lf 2023591) (lf 2023591)) (node (lf 8389402715) (lf 98418102239252) (lf 8389402715) (lf 8389402715)) (node (lf 1121531563521933496) (lf 1062927584632930318) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 125905424130211) (lf 878307492130979886) (lf 125905424130211) (lf 125905424130211)) (node (lf 139101174472891) (lf 1144024268192858158) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307766132963) (lf 1112516666208354398) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889590881) (lf 792723697592205332) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13355786375) (lf 3440943) (lf 9445732849527552720922) (lf 13355786375)) (node (lf 59927477755949) (lf 7822194189957278826520) (lf 59927477755949) (lf 59927477755949)) (node (lf 127008023044231) (lf 1026937270790029396) (lf 127008023044231) (lf 127008023044231)) (node (lf 68726792429613) (lf 7305757404690416893960) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980840616371656237060) (lf 3514795) (lf 8191246184813662093372) (lf 83418980840616371656237060)) (node (lf 7583834161) (lf 9298023790048298139676) (lf 7583834161) (lf 7583834161)) (node (lf 5973385237) (lf 1153057303420731400) (lf 5973385237) (lf 5973385237)) (node (lf 1859795) (lf 8191093036038052151308) (lf 1859795) (lf 1859795))) (node (node (lf 10671546511) (lf 1135014318682636312) (lf 10671546511) (lf 10671546511)) (node (lf 12416622745) (lf 9298113868637915480104) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 1071941381091909658) (lf 69825498701855) (lf 69825498701855)) (node (lf 2072701) (lf 738668410120208398) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113556504708) (lf 1116999922052169780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7084401006900703232156) (lf 954873084648259642) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407277777095) (lf 1112519965682810988) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358969537) (lf 1153018270220419092) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 756688309476966532) (lf 3522875) (lf 8707709969688055742500) (lf 756688309476966532)) (node (lf 15906349229) (lf 8265105198911463276568) (lf 15906349229) (lf 15906349229)) (node (lf 1695949) (lf 1117015860944175200) (lf 1695949) (lf 1695949)) (node (lf 1135037413527748780) (lf 1152996279988191240) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 48929945329673) (lf 3211631) (lf 8781713131959281877052) (lf 48929945329673)) (node (lf 1532083) (lf 1008892085954936860) (lf 1532083) (lf 1532083)) (node (lf 122609976631447) (lf 1112497969007476748) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114405) (lf 8560136003903971360780) (lf 16712114405) (lf 16712114405))) (node (node (lf 15101075615) (lf 878294296917508126) (lf 15101075615) (lf 15101075615)) (node (lf 16845873339) (lf 7084360466799689891884) (lf 16845873339) (lf 16845873339)) (node (lf 140202699579551) (lf 1112497971423395888) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153060609606975676) (lf 8191201123528620867598) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 26940786647049) (lf 107215269527616) (lf 26940786647049) (lf 26940786647049)) (node (lf 8523341855) (lf 9298113881832055013440) (lf 8523341855) (lf 8523341855)) (node (lf 66528037642341) (lf 639585915219591176) (lf 66528037642341) (lf 66528037642341)) (node (lf 3318163) (lf 130849266401300) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 1153043558988234772) (lf 155653)) (node (lf 89462576903014139050622984) (lf 116561655914580) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12819325103) (lf 1026926275673751616) (lf 12819325103) (lf 12819325103)) (node (lf 13282160193960349040680) (lf 7305550239107557474312) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 106507) (lf 3350935) (lf 8560181053094384680996) (lf 106507)) (node (lf 103915728511117) (lf 7822131141761518780444) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794255) (lf 1035953266137808996) (lf 1794255) (lf 1794255)) (node (lf 69826438324327) (lf 8707908112678497615880) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12416393353) (lf 3441009) (lf 1071965570348023878) (lf 12416393353)) (node (lf 93091568025198314593337380) (lf 9150611967044938924060) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 1112511163147206668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 8560181039900245147660) (lf 16980549813) (lf 16980549813))) (node (node (lf 105563720745112) (lf 954870333990141982) (lf 105563720745112) (lf 105563720745112)) (node (lf 1548349) (lf 8412580083304722071596) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 1044933531652653104) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023726687) (lf 891790797451083790) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597587) (lf 3490065) (lf 6936768489915630878746) (lf 1597587)) (node (lf 128105521160357) (lf 1026938375871692886) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197744817) (lf 1035945575461994582) (lf 141300197744817) (lf 141300197744817)) (node (lf 1049465172316979368) (lf 1071931485487005704) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96217938911367) (lf 3227975) (lf 9445804912619148918820) (lf 96217938911367)) (node (lf 97318524477583) (lf 7084324429206577840156) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695943) (lf 639585917299965960) (lf 1695943) (lf 1695943)) (node (lf 62129856946281) (lf 8781289767206029213708) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286173) (lf 3506553) (lf 1071986461069115480) (lf 1286173)) (node (lf 1515699) (lf 1144024267119116318) (lf 1515699) (lf 1515699)) (node (lf 778331) (lf 1112479277443743758) (lf 778331) (lf 778331)) (node (lf 66527500640313) (lf 8781713105571002810380) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 55528357437477) (lf 1116999921246863400) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723839311901) (lf 9298113870836938735660) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772475619) (lf 1112518863621029958) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841401) (lf 8781713106670514438158) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11074117765) (lf 3490079) (lf 8707755000186771390490) (lf 11074117765)) (node (lf 15772115119) (lf 1117019164512288870) (lf 15772115119) (lf 15772115119)) (node (lf 21743960068) (lf 1144052857240010876) (lf 21743960068) (lf 21743960068)) (node (lf 1925347) (lf 8560027915313891016712) (lf 1925347) (lf 1925347))) (node (node (lf 14161240211) (lf 3195229) (lf 1071953475720118320) (lf 14161240211)) (node (lf 3288719405) (lf 810733702350274588) (lf 3288719405) (lf 3288719405)) (node (lf 15034073288) (lf 135798813556744) (lf 15034073288) (lf 15034073288)) (node (lf 2056437) (lf 7305604284502109274124) (lf 2056437) (lf 2056437))) (node (node (lf 103364630364300) (lf 878287699444989976) (lf 103364630364300) (lf 103364630364300)) (node (lf 3825639465) (lf 954873083440300072) (lf 3825639465) (lf 3825639465)) (node (lf 6510256157) (lf 129754385448980) (lf 6510256157) (lf 6510256157)) (node (lf 8389615675) (lf 6936669404126758780942) (lf 8389615675) (lf 8389615675))) (node (node (lf 125905692598437) (lf 1116999921649516590) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021021) (lf 1116988373153480750) (lf 139100906021021) (lf 139100906021021)) (node (lf 1099008067021611234) (lf 1153043562411065438) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926621089889) (lf 1044925280483049492) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 13356032135) (lf 3473717) (lf 6936768495413189017636) (lf 13356032135)) (node (lf 59927477723149) (lf 900825488791437336) (lf 59927477723149) (lf 59927477723149)) (node (lf 8486466157489704943750) (lf 1117009263874408532) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314358828) (lf 8781496930589865377800) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10671562903) (lf 3359079) (lf 1044938474623008828) (lf 10671562903)) (node (lf 106114751766697) (lf 1117002669220626460) (lf 106114751766697) (lf 106114751766697)) (node (lf 1745106) (lf 98415686090764) (lf 1745106) (lf 1745106)) (node (lf 8389599349) (lf 6936768482219049484300) (lf 8389599349) (lf 8389599349))) (node (node (lf 87421577519247) (lf 878300893853155356) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416524441) (lf 9150593959243499175976) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424395685918) (lf 98417297260580) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8658067517) (lf 9445471634152094990350) (lf 8658067517) (lf 8658067517))) (node (node (lf 6912598055) (lf 1026927929907249210) (lf 6912598055) (lf 6912598055)) (node (lf 9298023808193998979228) (lf 9298113878533520130106) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076870068535266394278) (lf 5682227753418909384712) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303956119745) (lf 1071960072789655572) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 286727) (lf 3178765) (lf 1071986461069115412) (lf 286727)) (node (lf 89464347826477860678582280) (lf 136352865214584) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 17114325167) (lf 1144019866925006912) (lf 17114325167) (lf 17114325167)) (node (lf 136904835916005) (lf 8707502788712033533960) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3020136461) (lf 3473729) (lf 1044925280483475492) (lf 3020136461)) (node (lf 130304812884133) (lf 711654510547943452) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925339) (lf 9298276031209849946212) (lf 1925339) (lf 1925339)) (node (lf 110621361578709332567638062) (lf 9445795890026731372552) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 85232590831888008332066826) (lf 3359091) (lf 9445732873716808532038) (lf 85232590831888008332066826)) (node (lf 134702859460773) (lf 9150620974244193681436) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526963769431) (lf 1062947927746248716) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 999876089399148556) (lf 2023543) (lf 2023543))) (node (node (lf 123158188507288) (lf 1116999920575774750) (lf 123158188507288) (lf 123158188507288)) (node (lf 68723839311931) (lf 954873083708735532) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329689) (lf 1112519961656279088) (lf 70925010329689) (lf 70925010329689)) (node (lf 115457138711704186634616894) (lf 999877188910776334) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 872488965) (lf 3277077) (lf 8560081968405024210970) (lf 872488965)) (node (lf 128104984289417) (lf 1144031966183538774) (lf 128104984289417) (lf 128104984289417)) (node (lf 12953559217) (lf 125357748256868) (lf 12953559217) (lf 12953559217)) (node (lf 7449976939) (lf 6936669400828223897608) (lf 7449976939) (lf 7449976939))) (node (node (lf 113261375897743) (lf 3162443) (lf 8560136023695180660784) (lf 113261375897743)) (node (lf 131403519221903) (lf 8412490002516081475612) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966972615) (lf 98415417655304) (lf 14966972615) (lf 14966972615)) (node (lf 62129856913457) (lf 792710503452540940) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 33537051025421) (lf 3375485) (lf 8781695136252470034526) (lf 33537051025421)) (node (lf 1564851) (lf 774711502401011752) (lf 1564851) (lf 1564851)) (node (lf 6376087579) (lf 999897533097164814) (lf 6376087579) (lf 6376087579)) (node (lf 113643491687329514818043960) (lf 738668406630416398) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88255274414894044227608610) (lf 878307491996762156) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 68723570745373) (lf 9298167914032467279916) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693667) (lf 127555362160728) (lf 7315693667) (lf 7315693667)) (node (lf 70927023808625) (lf 846761396367736852) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 1044919782925336602) (lf 4764803079)) (node (lf 128655344107682) (lf 138551552344176) (lf 128655344107682) (lf 128655344107682)) (node (lf 1630279) (lf 9150548947436481200212) (lf 1630279) (lf 1630279)) (node (lf 62129722712109) (lf 6936768480020026228744) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 46732801155093) (lf 3342685) (lf 8781650074967428808752) (lf 46732801155093)) (node (lf 7583703087) (lf 8264979100320919928860) (lf 7583703087) (lf 7583703087)) (node (lf 14430150867) (lf 1062947927477813256) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 8707556834106585333772) (lf 2056439) (lf 2056439))) (node (node (lf 52231030431759) (lf 878307490654584856) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362543129) (lf 1117002670025932840) (lf 4362543129) (lf 4362543129)) (node (lf 1567305452923551772) (lf 140749501890580) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 16980599003) (lf 8559982882616152113166) (lf 16980599003) (lf 16980599003))) (node (node (lf 99517413499013) (lf 878307492533633076) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557073053) (lf 8412580087702768582708) (lf 106115557073053) (lf 106115557073053)) (node (lf 1099008066820260004) (lf 1071984262045827123) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 116061638510497148659695712) (lf 846773490995822612) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 92919001325703) (lf 3408183) (lf 8560081973902582349860) (lf 92919001325703)) (node (lf 12685025453) (lf 1144024266716463128) (lf 12685025453) (lf 12685025453)) (node (lf 15638012041) (lf 9372062998708729348180) (lf 15638012041) (lf 15638012041)) (node (lf 139104127590573) (lf 8707754990291166740488) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429642899) (lf 3178861) (lf 8560289152679581302844) (lf 14429642899)) (node (lf 105564995961000) (lf 954848890426392604) (lf 105564995961000) (lf 105564995961000)) (node (lf 1999061) (lf 806234502648332300) (lf 1999061) (lf 1999061)) (node (lf 8389566565) (lf 8560081960708442816524) (lf 8389566565) (lf 8389566565))) (node (node (lf 122608365592719) (lf 954870333855924252) (lf 122608365592719) (lf 122608365592719)) (node (lf 1531963) (lf 9150611973642008690728) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 1062947929356861476) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768237) (lf 8191147080333092323342) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11745419427) (lf 1144021520219095098) (lf 11745419427) (lf 11745419427)) (node (lf 4362592287) (lf 109964048597056) (lf 4362592287) (lf 4362592287)) (node (lf 1908841) (lf 7305541231908302716936) (lf 1908841) (lf 1908841)) (node (lf 1157564759124213952) (lf 1044943972181000212) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 6936714446720102334490) (lf 1106053)) (node (lf 128104447402149) (lf 1026937269984591883) (lf 128104447402149) (lf 128104447402149)) (node (lf 11806208975238779568176) (lf 963886881912307796) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 136904835915945) (lf 738665108095533064) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112161729912964) (lf 3178821) (lf 8560289139485441769508) (lf 112161729912964)) (node (lf 1433647) (lf 8264898035527627112476) (lf 1433647) (lf 1433647)) (node (lf 15906480269) (lf 1144050653250650224) (lf 15906480269) (lf 15906480269)) (node (lf 140203773485231) (lf 6051171644292049518604) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 102815008792731) (lf 3506547) (lf 9445804931310846591046) (lf 102815008792731)) (node (lf 1098979476296319140) (lf 9298275991627431346204) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287332377) (lf 1071955127001006092) (lf 53332287332377) (lf 53332287332377)) (node (lf 974935) (lf 1152998479011446796) (lf 974935) (lf 974935))) (node (node (lf 1351843) (lf 878297596123529256) (lf 1351843) (lf 1351843)) (node (lf 33539064438813) (lf 1117002670294368300) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843423) (lf 1062952878165819452) (lf 1843423) (lf 1843423)) (node (lf 140204578824415) (lf 1152999578523074574) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 846761398247063578) (lf 1409392645)) (node (lf 8560081976655523119240) (lf 1117015865977405536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 141300197695665) (lf 126457259884646) (lf 141300197695665) (lf 141300197695665)) (node (lf 8255299691) (lf 8707556831907562078216) (lf 8255299691) (lf 8255299691))) (node (node (lf 3288457225) (lf 3293515) (lf 891809489148756016) (lf 3288457225)) (node (lf 16040583343) (lf 9371720694350722990108) (lf 16040583343) (lf 16040583343)) (node (lf 14966972559) (lf 1112479277041090568) (lf 14966972559) (lf 14966972559)) (node (lf 70926084186161) (lf 999876089398591500) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1946329101) (lf 3359103) (lf 9445804944504986124382) (lf 1946329101)) (node (lf 1564823) (lf 8412526037910170271784) (lf 1564823) (lf 1564823)) (node (lf 14698569883) (lf 1071934784022142990) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284712) (lf 78071231315982) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88255274414894044227608580) (lf 1116999921515298860) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557187765) (lf 1144008871808729132) (lf 106115557187765) (lf 106115557187765)) (node (lf 7852630117) (lf 130853897093208) (lf 7852630117) (lf 7852630117)) (node (lf 70927023743041) (lf 1062934181702746132) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 9597689991) (lf 3457321) (lf 8560289133987883630618) (lf 9597689991)) (node (lf 26941055082509) (lf 1144052856904466556) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736550504854511622) (lf 1008922872280514644) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 68727060930661) (lf 8560081958509419560968) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 83418980840616371656237074) (lf 3318163) (lf 8781713125362212110384) (lf 83418980840616371656237074)) (node (lf 4362477609) (lf 9297996768450533867548) (lf 4362477609) (lf 4362477609)) (node (lf 14698569875) (lf 1071955126732570632) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 6936714439023520940044) (lf 2056419) (lf 2056419))) (node (node (lf 10671579279) (lf 1035935126880305176) (lf 10671579279) (lf 10671579279)) (node (lf 8120639513) (lf 8412670153098246389800) (lf 8120639513) (lf 8120639513)) (node (lf 1826911) (lf 1112516661644951578) (lf 1826911) (lf 1826911)) (node (lf 17114816699) (lf 6493992582353198022670) (lf 17114816699) (lf 17114816699))) (node (node (lf 8412526040113757855906) (lf 1026927929504596020) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139100905971885) (lf 9150539922645040398388) (lf 139100905971885) (lf 139100905971885)) (node (lf 61029942616135) (lf 1153057309863182440) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002337) (lf 1044931877552914452) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 110511187370117) (lf 3391803) (lf 846766895805202468) (lf 110511187370117)) (node (lf 11611185293) (lf 954846691403137048) (lf 11611185293) (lf 11611185293)) (node (lf 876635) (lf 1144031961552912470) (lf 876635) (lf 876635)) (node (lf 1067481769849749676) (lf 1044909887320686600) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7895918115861830975622) (lf 3309933) (lf 8707908141265799938108) (lf 7895918115861830975622)) (node (lf 417827) (lf 8265105201110486532124) (lf 417827) (lf 417827)) (node (lf 52232775721031) (lf 1112485874379390988) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564533) (lf 7305757406889440149516) (lf 7852564533) (lf 7852564533))) (node (node (lf 15100797085) (lf 1116999920441557020) (lf 15100797085) (lf 15100797085)) (node (lf 12819341499) (lf 1116985074618597416) (lf 12819341499) (lf 12819341499)) (node (lf 140202699612375) (lf 846775148047990832) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224653501) (lf 9445525677347623534606) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15503515783) (lf 1008913531800387648) (lf 15503515783) (lf 15503515783)) (node (lf 8523341883) (lf 8412670166292385923136) (lf 8523341883) (lf 8523341883)) (node (lf 66528037642343) (lf 8707493781512778776584) (lf 66528037642343) (lf 66528037642343)) (node (lf 3187075) (lf 122052099637268) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3326223) (lf 8560027925209495666714) (lf 1204359)) (node (lf 101716705222821) (lf 116561319690324) (lf 101716705222821) (lf 101716705222821)) (node (lf 11806492703664705568816) (lf 1117009269243183188) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 128108474212521) (lf 74772696432648) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2080497671) (lf 3293509) (lf 8707908128071660404772) (lf 2080497671)) (node (lf 11879702695) (lf 9150341751067296202780) (lf 11879702695) (lf 11879702695)) (node (lf 5302181903) (lf 630578718045208584) (lf 5302181903) (lf 5302181903)) (node (lf 1144045712696983726) (lf 639588118806249484) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 981871590655615122) (lf 3408249) (lf 1153043558988234840) (lf 981871590655615122)) (node (lf 466967) (lf 900814494077648926) (lf 466967) (lf 466967)) (node (lf 12691792317210438565912) (lf 1153057303689166860) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2023639) (lf 9445732841830971326476) (lf 2023639) (lf 2023639))) (node (node (lf 1351717) (lf 954870334661230632) (lf 1351717) (lf 1351717)) (node (lf 35738221977629) (lf 8265096202707324796972) (lf 35738221977629) (lf 35738221977629)) (node (lf 7181475939) (lf 1071960073394044988) (lf 7181475939) (lf 7181475939)) (node (lf 9445881521099733975230) (lf 9445732842930482954254) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 172037) (lf 3277083) (lf 8781496940485470027802) (lf 172037)) (node (lf 11745468579) (lf 1117018065000661092) (lf 11745468579) (lf 11745468579)) (node (lf 1630403) (lf 138551887888496) (lf 1630403) (lf 1630403)) (node (lf 1941739) (lf 6936714436824497684488) (lf 1941739) (lf 1941739))) (node (node (lf 149536802701320) (lf 3359063) (lf 8781541988576371720240) (lf 149536802701320)) (node (lf 8781505959783715618958) (lf 9297942725255005323292) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123159128408264) (lf 846775145363636232) (lf 123159128408264) (lf 123159128408264)) (node (lf 13577380161132188991536) (lf 1152998479010889740) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 10537361549) (lf 3506559) (lf 10537361549) (lf 10537361549)) (node (lf 2023575) (lf 837761897184313384) (lf 2023575) (lf 2023575)) (node (lf 8389353557) (lf 12013207572) (lf 8389353557) (lf 8389353557)) (node (lf 1153058410315186360) (lf 1071934784021889038) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 99517413499043) (lf 963877534318641198) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399665325) (lf 8265096203806836424750) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307497681061) (lf 1062971569863491678) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889590849) (lf 846766893925957652) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 10134610055) (lf 3309873) (lf 8707908122574102265882) (lf 10134610055)) (node (lf 59926672416781) (lf 7895981166252251250712) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466157489772093634) (lf 9150611997831264501844) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788193594314408036) (lf 846751502642413576) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2080579607) (lf 3375461) (lf 8707755018878469062716) (lf 2080579607)) (node (lf 91882494649641645491191848) (lf 9371810766343270563868) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5973385237) (lf 639588116323221516) (lf 5973385237) (lf 5973385237)) (node (lf 1859763) (lf 8560027917512914272268) (lf 1859763) (lf 1859763))) (node (node (lf 14966579351) (lf 1144021517937393688) (lf 14966579351) (lf 14966579351)) (node (lf 16711622837) (lf 8265105207707556298792) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 1153019921233346586) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889607277) (lf 8191093037137563779086) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 8412526040113757855876) (lf 1135014320561684532) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298023808194401697964) (lf 1117002671233892410) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407277777063) (lf 1153052358504087662) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358772929) (lf 103359999082516) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 900803497552822404) (lf 3195197) (lf 8781496945983028166692) (lf 900803497552822404)) (node (lf 15906218125) (lf 9150548914451132366872) (lf 15906218125) (lf 15906218125)) (node (lf 1679555) (lf 1135030259722092640) (lf 1679555) (lf 1679555)) (node (lf 1957999) (lf 8560289124092278980616) (lf 1957999) (lf 1957999))) (node (node (lf 10330428896601853558792) (lf 3244399) (lf 9445795918614033694780) (lf 10330428896601853558792)) (node (lf 1466531) (lf 9150593952646429409308) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951430) (lf 98415686647820) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114389) (lf 8707709956493916209164) (lf 16712114389) (lf 16712114389))) (node (node (lf 12953297049) (lf 878297595452440606) (lf 12953297049) (lf 12953297049)) (node (lf 12819325083) (lf 8412526040109193527340) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918371161194702) (lf 98418102566960) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1153060609606910140) (lf 8560136005003482988558) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 57727649128485) (lf 1116999922857476160) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575611) (lf 9371900858127027437632) (lf 12953575611) (lf 12953575611)) (node (lf 62129454227497) (lf 5682236760618164142088) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326211) (lf 140746079010836) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 1062977062656868372) (lf 286725)) (node (lf 89464347826477860678582308) (lf 125357748936804) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12819325087) (lf 9371972915721065496640) (lf 12819325087) (lf 12819325087)) (node (lf 13282196222757368004648) (lf 639585919782993928) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 122891) (lf 3375425) (lf 8707755005684329529380) (lf 122891)) (node (lf 130304812916909) (lf 7895918118056491204636) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925327) (lf 9150621013826612281444) (lf 1925327) (lf 1925327)) (node (lf 69826438291503) (lf 8781695088973470040072) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101165338640520) (lf 3457393) (lf 1153030364848652358) (lf 101165338640520)) (node (lf 93091568025198314593337364) (lf 9298185919634883772444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 1044933529236733964) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443547861) (lf 8707754992490189996044) (lf 16443547861) (lf 16443547861))) (node (node (lf 123155906789528) (lf 1026927928028200990) (lf 123155906789528) (lf 123155906789528)) (node (lf 35738222026805) (lf 864785693971841068) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 1062947930162167856) (lf 1843297) (lf 1843297)) (node (lf 70927023726655) (lf 8191246159524894654478) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1597603) (lf 3522833) (lf 7305703371390492999706) (lf 1597603)) (node (lf 128104447385737) (lf 117660831318102) (lf 128104447385737) (lf 128104447385737)) (node (lf 17248559295) (lf 1144031966519083094) (lf 17248559295) (lf 17248559295)) (node (lf 1117020816129196200) (lf 1152996279987634184) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 95668115988614) (lf 3260743) (lf 7305757426680649449520) (lf 95668115988614)) (node (lf 131403519221927) (lf 900814493943431196) (lf 131403519221927) (lf 131403519221927)) (node (lf 1827023) (lf 806222407751811080) (lf 1827023) (lf 1827023)) (node (lf 70926084202605) (lf 9445372553860781031436) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 15944730714125) (lf 3539321) (lf 1153051255569743960) (lf 15944730714125)) (node (lf 1564857) (lf 8265096195010743402526) (lf 1564857) (lf 1564857)) (node (lf 745555) (lf 806241099852414990) (lf 745555) (lf 745555)) (node (lf 113643749955258445950943320) (lf 9445795892225754628108) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 55528894308389) (lf 1135014319756378152) (lf 55528894308389) (lf 55528894308389)) (node (lf 33538661785629) (lf 9371900847131911159852) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504007331) (lf 1071965570347876403) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841393) (lf 9445795893325266255886) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 90169349832837) (lf 3227941) (lf 8781541976481743814682) (lf 90169349832837)) (node (lf 102266259734690) (lf 1135033563021803622) (lf 102266259734690) (lf 102266259734690)) (node (lf 21744091140) (lf 8265105231896812109908) (lf 21744091140) (lf 21744091140)) (node (lf 2056427) (lf 8707601867903835865096) (lf 2056427) (lf 2056427))) (node (node (lf 945853788618670227) (lf 3244381) (lf 1153018270220746800) (lf 945853788618670227)) (node (lf 35737416622121) (lf 9297969746852769595420) (lf 35737416622121) (lf 35737416622121)) (node (lf 15034056904) (lf 1044933528968298504) (lf 15034056904) (lf 15034056904)) (node (lf 2007267) (lf 693631314334793740) (lf 2007267) (lf 2007267))) (node (node (lf 1302559) (lf 878294296514854936) (lf 1302559) (lf 1302559)) (node (lf 3825639449) (lf 1026930677478359080) (lf 3825639449) (lf 3825639449)) (node (lf 8389402653) (lf 135805524606996) (lf 8389402653) (lf 8389402653)) (node (lf 8523833403) (lf 7305604285601620901902) (lf 8523833403) (lf 8523833403))) (node (node (lf 99517145063557) (lf 1135014320159031342) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115557138605) (lf 7084387492795500675124) (lf 106115557138605) (lf 106115557138605)) (node (lf 9003074085041039229092) (lf 1153057309192093790) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926621089857) (lf 1062939679260966932) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1122313) (lf 3506485) (lf 7305703376888051138596) (lf 1122313)) (node (lf 11068316686594672459788) (lf 954873082366558232) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 15638012103) (lf 1135023662652325972) (lf 15638012103) (lf 15638012103)) (node (lf 139104127639781) (lf 9445579717244617195528) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10268893319) (lf 3408231) (lf 1062952873400926268) (lf 10268893319)) (node (lf 864788446912544936) (lf 1144024266984898588) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16376307922) (lf 135799081435148) (lf 16376307922) (lf 16376307922)) (node (lf 8121131109) (lf 7305703363693911605260) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218076303) (lf 878304192388087836) (lf 122606218076303) (lf 122606218076303)) (node (lf 16711622825) (lf 9298167911833444024360) (lf 16711622825) (lf 16711622825)) (node (lf 123710025195735) (lf 135800692604964) (lf 123710025195735) (lf 123710025195735)) (node (lf 8389566573) (lf 6936768483318561112078) (lf 8389566573) (lf 8389566573))) (node (node (lf 11342766243) (lf 107214866874426) (lf 11342766243) (lf 11342766243)) (node (lf 1564735) (lf 9150611983537613340730) (lf 1564735) (lf 1564735)) (node (lf 9076843046387410583718) (lf 6051162634893771505672) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1157564759124410592) (lf 1153024867290284052) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 286731) (lf 3195149) (lf 1153051255569743892) (lf 286731)) (node (lf 89464347826477860678565896) (lf 138551888470140) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 17114325151) (lf 9298276011418640646208) (lf 17114325151) (lf 17114325151)) (node (lf 128108608659657) (lf 8781289765007005958152) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9887652997285959254020) (lf 3506497) (lf 1062939679261392932) (lf 9887652997285959254020)) (node (lf 130303739076749) (lf 9297870667660967264284) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053962173398220994) (lf 1117019159479058534) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 110621361578709332299202606) (lf 9445804897225986129928) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 85232590957989897477251082) (lf 3391859) (lf 8781695123058330501190) (lf 85232590957989897477251082)) (node (lf 846777897163571364) (lf 1116978477548830748) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332287348761) (lf 1062926485860220940) (lf 53332287348761) (lf 53332287348761)) (node (lf 991351) (lf 1044912086343942156) (lf 991351) (lf 991351))) (node (node (lf 123158188490904) (lf 1135014319085289502) (lf 123158188490904) (lf 123158188490904)) (node (lf 33539064504365) (lf 963880282963492908) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838169) (lf 1153018270220443696) (lf 8657838169) (lf 8657838169)) (node (lf 141304358887647) (lf 1044913185855569934) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1409359877) (lf 3326229) (lf 8707655920994969059354) (lf 1409359877)) (node (lf 128105521160329) (lf 1026943873429831776) (lf 128105521160329) (lf 128105521160329)) (node (lf 141300197728433) (lf 1117018065336205412) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315742819) (lf 693629115311538184) (lf 7315742819) (lf 7315742819))) (node (node (lf 927837191354310790) (lf 3195211) (lf 8707709976285125509168) (lf 927837191354310790)) (node (lf 11745419407) (lf 774704905331245084) (lf 11745419407) (lf 11745419407)) (node (lf 16040714439) (lf 738665109102297096) (lf 16040714439) (lf 16040714439)) (node (lf 70926084202545) (lf 846753699786293260) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1946378253) (lf 3391869) (lf 9445777922907221852254) (lf 1946378253)) (node (lf 1466535) (lf 9371720700947792756776) (lf 1466535) (lf 1466535)) (node (lf 14967070931) (lf 1112511163281424398) (lf 14967070931) (lf 14967070931)) (node (lf 141303956283625) (lf 792711602964168718) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88255274378863047984037892) (lf 109964250415148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 95507501207548606221221916) (lf 1026915280557473836) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7315726437) (lf 135805256138840) (lf 7315726437) (lf 7315726437)) (node (lf 70927023808609) (lf 891797393312530452) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4764852231) (lf 3375401) (lf 1062934181703254042) (lf 4764852231)) (node (lf 128655344124066) (lf 139651063988336) (lf 128655344124066) (lf 128655344124066)) (node (lf 1468229559387799623) (lf 9298122900026426048596) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 68726792478821) (lf 7305703361494888349704) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 46732801187861) (lf 3162463) (lf 9445732861622180626480) (lf 46732801187861)) (node (lf 3288703017) (lf 8412553052910864777244) (lf 3288703017) (lf 3288703017)) (node (lf 14698586323) (lf 1062924286836965384) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 8781343810401557757964) (lf 2023651) (lf 2023651))) (node (node (lf 10551960982613777399830) (lf 954870333587488792) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8120705081) (lf 1144024267790204968) (lf 8120705081) (lf 8120705081)) (node (lf 1567320846489042972) (lf 806241100657721370) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 16980598971) (lf 8707556835206096961550) (lf 16980598971) (lf 16980598971))) (node (node (lf 125906229502117) (lf 109964250480692) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472877) (lf 954873084245606452) (lf 139101174472877) (lf 139101174472877)) (node (lf 1099008067021611172) (lf 1071984266676387944) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 116061638510497148122693696) (lf 891809487940616212) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 110511187370119) (lf 3424567) (lf 8707655926492527198244) (lf 110511187370119)) (node (lf 11879686285) (lf 7896161310237346398232) (lf 11879686285) (lf 11879686285)) (node (lf 127556839325832) (lf 9372081013107238862932) (lf 127556839325832) (lf 127556839325832)) (node (lf 130307497500845) (lf 8781541966586139164680) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546503) (lf 3195245) (lf 8707863105269526151228) (lf 10671546503)) (node (lf 105564995944616) (lf 9150539909450900865052) (lf 105564995944616) (lf 105564995944616)) (node (lf 1761367) (lf 792710503654096908) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 8707655913298387664908) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191210140077751713934) (lf 963877533110681628) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11585104751533025091634) (lf 9298185926231953539112) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123710025162911) (lf 1071946878650048548) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224768189) (lf 8560081961807954444302) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 15503515811) (lf 109964250579008) (lf 15503515811) (lf 15503515811)) (node (lf 8523358271) (lf 1117002671636545600) (lf 8523358271) (lf 8523358271)) (node (lf 62129454243941) (lf 630578720528236552) (lf 62129454243941) (lf 62129454243941)) (node (lf 1157564758855778496) (lf 1062958370958917652) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 7305649328194964455450) (lf 1204357)) (node (lf 97318121824393) (lf 1026937276360065108) (lf 97318121824393) (lf 97318121824393)) (node (lf 96718788228421268288241712) (lf 1008922878186094676) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108608430249) (lf 792708304429285384) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112161730035853) (lf 3195205) (lf 8707863092075386617892) (lf 112161730035853)) (node (lf 61026184060943) (lf 8412471988117571960860) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695823) (lf 1144052852273938544) (lf 1695823) (lf 1695823)) (node (lf 140203773452463) (lf 6493893502061884063756) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120407060603027) (lf 3539315) (lf 1044957166320730200) (lf 120407060603027)) (node (lf 1098981675319574692) (lf 9372062967922403770396) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 66526426865689) (lf 1071933685114978316) (lf 66526426865689) (lf 66526426865689)) (node (lf 2040055) (lf 8560289126291302236172) (lf 2040055) (lf 2040055))) (node (node (lf 15235063971) (lf 878300894658461736) (lf 15235063971) (lf 15235063971)) (node (lf 68723570860077) (lf 1135017068803883052) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821471) (lf 1112518862949941308) (lf 17248821471) (lf 17248821471)) (node (lf 140203773386943) (lf 8560289127390813863950) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483134469) (lf 3162395) (lf 8191201130125690634266) (lf 2483134469)) (node (lf 8560118005452542083208) (lf 1135030264486920288) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 17248559289) (lf 1117019164847833190) (lf 17248559289) (lf 17248559289)) (node (lf 16040960235) (lf 8781343808202534502408) (lf 16040960235) (lf 16040960235))) (node (node (lf 3288440841) (lf 3342667) (lf 8191246178216592326704) (lf 3288440841)) (node (lf 16040452239) (lf 7822203199355556839452) (lf 16040452239) (lf 16040452239)) (node (lf 16040714383) (lf 792708304630841352) (lf 16040714383) (lf 16040714383)) (node (lf 70926084153393) (lf 1044912086343385100) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 4093878293) (lf 3383707) (lf 8781713156148537688168) (lf 4093878293)) (node (lf 2023615) (lf 810740299420041256) (lf 2023615) (lf 2023615)) (node (lf 16846119067) (lf 1071955127135223822) (lf 16846119067) (lf 16846119067)) (node (lf 9445854497302812360888) (lf 999877188910219278) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 95119098552483) (lf 1135014320024813612) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557187757) (lf 9298276000423524368428) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315693605) (lf 135805658841176) (lf 7315693605) (lf 7315693605)) (node (lf 70927023611969) (lf 1071941381091704852) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134560903) (lf 3522857) (lf 8707863086577828479002) (lf 10134560903)) (node (lf 59926672416805) (lf 7822176175558769311768) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023060679) (lf 9150593983432754987092) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722662957) (lf 8707655911099364409352) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 83418980840614172431630340) (lf 3342687) (lf 9445795912016963928112) (lf 83418980840614172431630340)) (node (lf 62126769446953) (lf 9371783744745506291740) (lf 62126769446953) (lf 62126769446953)) (node (lf 696403) (lf 1112519958971924488) (lf 696403) (lf 696403)) (node (lf 2056403) (lf 7305649320498383061004) (lf 2056403) (lf 2056403))) (node (node (lf 12819095707) (lf 107212585173016) (lf 12819095707) (lf 12819095707)) (node (lf 12953526453) (lf 954855487496159272) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 1062947928685772826) (lf 69825498701911) (lf 69825498701911)) (node (lf 16846119099) (lf 6936714440123032567822) (lf 16846119099) (lf 16846119099))) (node (node (lf 8412490009117514285188) (lf 1035935128759353396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100905971869) (lf 900825491073138746) (lf 139100905971869) (lf 139100905971869)) (node (lf 61029942616103) (lf 1071986461069115443) (lf 61029942616103) (lf 61029942616103)) (node (lf 141304359002305) (lf 1062946276330831892) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 110512261111941) (lf 3440955) (lf 8191201135623248773156) (lf 110512261111941)) (node (lf 15906218149) (lf 9150539907251877609496) (lf 15906218149) (lf 15906218149)) (node (lf 745483) (lf 1026943867859796064) (lf 745483) (lf 745483)) (node (lf 1135037413930401964) (lf 1062924286098604040) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1253401) (lf 3342701) (lf 8781695117560772362300) (lf 1253401)) (node (lf 417811) (lf 9371909845535072895004) (lf 417811) (lf 417811)) (node (lf 103367511432038939215151126) (lf 846775145632071692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 846753701665669132) (lf 7852433461) (lf 7852433461))) (node (node (lf 12953313433) (lf 1135014318951071772) (lf 12953313433) (lf 12953313433)) (node (lf 105016045559963) (lf 1144006672785473576) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245099679) (lf 1112492473865175088) (lf 122610245099679) (lf 122610245099679)) (node (lf 139104664527037) (lf 7305757407988951777294) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8486285992611741450374) (lf 1026927930309902400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228243487) (lf 954868681635692608) (lf 4228243487) (lf 4228243487)) (node (lf 62129454243881) (lf 8781280757807751200776) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227907) (lf 127550328864788) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335431) (lf 3375377) (lf 8707601877799440515098) (lf 1335431)) (node (lf 97318121808009) (lf 1117009268907638868) (lf 97318121808009) (lf 97318121808009)) (node (lf 11806492703664571351088) (lf 1135023667752697940) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 136904835670185) (lf 999873890375335944) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3154370575) (lf 3342661) (lf 8781695104366632828964) (lf 3154370575)) (node (lf 12819243183) (lf 9297915703657241051164) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 806221308240166920) (lf 7449862223) (lf 7449862223)) (node (lf 1076488969238724782) (lf 8190993956846249820172) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 981886983952629915) (lf 3424633) (lf 1062977062656868440) (lf 981886983952629915)) (node (lf 516119) (lf 8486276979910565527582) (lf 516119) (lf 516119)) (node (lf 12691900403601495457816) (lf 78068748288014) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2039929) (lf 8707908114877520871436) (lf 2039929) (lf 2039929))) (node (node (lf 29139809902627) (lf 1026927928699289640) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723839311925) (lf 8412670155297269645356) (lf 68723839311925) (lf 68723839311925)) (node (lf 7181492323) (lf 1153024870713393212) (lf 7181492323) (lf 7181492323)) (node (lf 9445881518900173848766) (lf 8707908115977032499214) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 303109) (lf 3326235) (lf 9445579727140221845530) (lf 303109)) (node (lf 12550791341) (lf 1135032463510175844) (lf 12550791341) (lf 12550791341)) (node (lf 1728707) (lf 139651399532656) (lf 1728707) (lf 1728707)) (node (lf 16040943843) (lf 7305649318299359805448) (lf 16040943843) (lf 16040943843))) (node (node (lf 1204243) (lf 3211609) (lf 999895880608448560) (lf 1204243)) (node (lf 1450033) (lf 6862999529118679597084) (lf 1450033) (lf 1450033)) (node (lf 123159128408264) (lf 1112492471180820488) (lf 123159128408264) (lf 123159128408264)) (node (lf 1007733) (lf 6051225687487578062860) (lf 1007733) (lf 1007733))) (node (node (lf 12684861595) (lf 3539327) (lf 12684861595) (lf 12684861595)) (node (lf 9076653869361316282518) (lf 7822284270745919422504) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6107602973) (lf 16576610324) (lf 6107602973) (lf 6107602973)) (node (lf 2056315) (lf 1152999578522517518) (lf 2056315) (lf 2056315))) (node (node (lf 125906229436579) (lf 1026927929101942830) (lf 125906229436579) (lf 125906229436579)) (node (lf 103916399665309) (lf 8412670156396781273134) (lf 103916399665309) (lf 103916399665309)) (node (lf 134706081112293) (lf 1112518865231642718) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889525345) (lf 891802890870751252) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11208351879) (lf 3375413) (lf 8781695098869074690074) (lf 11208351879)) (node (lf 33538124849165) (lf 9150359763266782461976) (lf 33538124849165) (lf 33538124849165)) (node (lf 7896134315035445444742) (lf 9298185950421209350228) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429734148749317144620) (lf 8191201120230085984264) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5838675991) (lf 3391845) (lf 8781541995173441486908) (lf 5838675991)) (node (lf 97318524526761) (lf 954873082634993692) (lf 97318524526761) (lf 97318524526761)) (node (lf 958549) (lf 806222408020246540) (lf 958549) (lf 958549)) (node (lf 1728691) (lf 8707601870102859120652) (lf 1728691) (lf 1728691))) (node (node (lf 12819095695) (lf 878288799225069596) (lf 12819095695) (lf 12819095695)) (node (lf 12953526441) (lf 9150548923247225389096) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186958) (lf 806241101328810020) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8389615725) (lf 8560027918612425900046) (lf 8389615725) (lf 8389615725))) (node (node (lf 1368103) (lf 1144021519816441908) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401697948) (lf 1144024268998164538) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407143526599) (lf 1153057310265835630) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224751841) (lf 999902477677985812) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 900812293645844612) (lf 3277117) (lf 9445579732637779984420) (lf 900812293645844612)) (node (lf 103915728511141) (lf 9150593950447406153752) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794253) (lf 1144037459111051360) (lf 1794253) (lf 1794253)) (node (lf 69826572574823) (lf 8707863076682223829000) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10330573028832560988180) (lf 3260783) (lf 9445804925813288452156) (lf 10330573028832560988180)) (node (lf 1466515) (lf 9298167905236374257692) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951382) (lf 135799081992204) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114357) (lf 9445579719443640451084) (lf 16712114357) (lf 16712114357))) (node (node (lf 15100780697) (lf 878300893987373086) (lf 15100780697) (lf 15100780697)) (node (lf 16845889723) (lf 7084387488397454164012) (lf 16845889723) (lf 16845889723)) (node (lf 8265145767599913156766) (lf 135801497911344) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1139548161054703804) (lf 8707709957593427836942) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 57728185999397) (lf 1135014321366990912) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575599) (lf 1008911877164236864) (lf 12953575599) (lf 12953575599)) (node (lf 66527500738601) (lf 6051171642093026263048) (lf 66527500738601) (lf 66527500738601)) (node (lf 3514795) (lf 1044957166320730132) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p38647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a9e2c78c58a54b1364951c58f0a954a86299811ea4af165c92b47978f2e160a94fc043020a088c041529d8f1e1a8294dc6f90efd4a66022827501314a5e22086e0a52b190c247529384ea476a948c19503a54a3e2498092a50f04f4943809290fb24ac43e528d8b16153a945c23f02454a2602a9150a50f11fc08e52858b32130a941c58709854a060fd8ed6a4ff09d48e2527d8b26130a43fc90110fd49ee12d82591e0d205e4428816a4f30adc05548c59256231293bc015015149d615b92738c86476a938c055015149be321824ea4db14cc08e526b88fe11ec58fc71d0e3215f258ecb1d08ae2c7a934c5af0b66428a933c32f0dba1792932c5db0d3d498e01985b3040249864758446a4bf1fec44e525d855a02aa41ec9011079496e0ca8292a4b3065412752578f1e160a3b7c76f0ee61b8292ac48108f6176c34d525384e606540eb525184fe0b9a927c585119549362138437067d492e23e915585fe0bf4014485da2aa1982231c8d510b9079e21e914f067e118423181e7095a00a426984fea493056c0af833e91eb078c89d458591aa23d22c0c585090a1602923c0ed09fd47e638c840923f11e7638c879ca48b0be41ad8312a48716643f8524186560c9c0b748b7916e11e291fc40308751ce638b8738a36f1c5c8db52198162395a49ad219126923be49588eea2fb1c5c8be523d86d245f21b8c2f302160dc291dc2f306e124de49b8934a4731c5c1b38736a46f14b40a4810ca46b206c44bc92b112d48ce0869231a2ae20328dbc61f236d24ce40b8885113d224644888931265218e4908862a45f03341834873926e21ca916c1eb0bcd48ae4448414a45316ec3705227a40e0c1a8fac71706ce47d2486c90d060d489638b861b0e6d488e36b877aa443103434f48bd8e1e1ba427b872d243222f290fc705062921a609c8fe090032004434430785e20c1a90ec7190e921e6290dc2f907960d5c3828312a43324dc48d520d86a61c3c90648559212215290bc88b123f248448f52158e021dea909c09f05354846080920f8ffe249218bc2f9062d4836106872d241721544848922a4130be41ab8312a40f218448e52058daa1de27d6c12f1f59480e382877aa40320044484833924220ca8ffc7170df647ec1948736a3fb1c5c37f835d0e6d24368fe80fe9007200c48686c0a3fb218441851fb8b42179a430c93110c147e63aa879c90d7200c4358322a3ef222c429c92110a5239649b88e4a3eb1be439b49079212241a8f9c6d9067d47c63a486e0a3df1c2418a51ed910e10528f5c719081a1e743cf86d923d30a9c19f51e7850e1dea41ac0f5067d1ffe3ff8834a3cb0bec38c87550dc10c4617c8310862b0be418a51e38e8a0dbe179836ea3c324dc45e51df8e921e6a8eec63d23b7065412451d9905a034a8ebc0e9020d47560c981f6905b226c3c0c90110590c3e17c830e8efb1e04362877ca3a71c7407484cd09fd474638b86fb14f9473e38b91ce96bb1c5c5ae45cf8e3607bc2d385e48b93172436385cea39f0d9c37e873a98ff300c63f87c7190547361938333046d324e6048c930f5632528e5ce9f02723dea8e4c7dd08061e728e3c365047147160229152a387469c2d788eb913a18143fdc7fb11d547061478495008a02528dfc8f11133246444c51bd866610ea39ec3630e7922fe44b892b117d0a6e14d91bb8646216c490886e88c310f423051b98e2e46de1b3873c94ff29fc19a879e89db0d7c1b2818c89cb139436484eca36b1b1436b84e2a3670a0404a4b6586ca0bfc071914e94ff1c6427f86d70f3108ee0f585e8846b08d4194823a94fb0d9c39d4a7b94f629dc53e850714fd2d7e1b4873c96bb0da439d4b5196a22d7c5b2850716b12d465a88b5d0a122d4a5a8c50d0a262d4253dca6f14f614245384a6f8a1a144c53751b183e616842f251af8df61cd22bdc0f10af6103c27f86d70f3946b605480ab00fe01f4078840b06ca453a8d5c6b3234946a6151869ea34f16bc0198446a34b16bc32f51a38a9e4686409919f920223228cec5b7088d466e2db803f088d46660588f14a32f124401384a90c6e123a8cac587232712442615191913a212e46a884aa31f14bc370518d86ee055c08d518b8c6e19d28c4c28922a5461e25284c0a30b12ac26051838a66123a8c0c17f098945fe00c87f8a2fb1be439c517b803245e613e9152a2ef12ac8ba47f984de454a3fac89511321fd43fc88ad102223c423c808f0a82198a8bac2a1015545ce00f801922e308b403f516f86ce08c28b6c1550151243e498890ea2d7124c26048a1925222828b4c01f003201fa8b3c6a90cbd4596191885f126e21aa8b1c21f00fd4586113807ea2bf12448aec4a909811f5620787490fa9456e1418674903324a440c515982060cfa8abc929106d455647a88d51029454e2498094908f204448c8846a2a312ac05544c78902121c25f44c5898a11ec263431d863a0c7c20c48d991b6236227bc4c909ed1f5638c85730faa1e728a7c71b03d60cfa8a6c4090eaa0e0a057c4b7015d452e38c8697191f07cc2f54b73a296323c2fe8b72a29717bc2f98b74a29317bc61d514783d617928a2c5ef0b3616e28a1c34305e206a41cd8304a28303a427f513f8456086419f513d86860e1c20b513b8b3617620dbc1b7038600a2393c70f0e4d298e1a1834d14c5) (ReplayFast.packedGroup 6 0x554056539b8fe21fbc9ccc7490f414e5e20487550f4148a62df9228a72b16842f248b38b72238c459539388f6121c33a53918152017419f538fa5861d3c33b538d907a11e29c5c5ab0ce945660829158a6a714949a9538988a24e1e9c28444a70316cc9c05385914222529c1c5b3088d4e0622385d5112a2284229537f8b1e1c8c62b537d8b8219d29bdc29523b94de620292c2a6ef15849bac8d3114d180e30481a50c0520164508804a6bb4d749b65373808a0a040485349807a4d229b8c05b00f94dbe3c7857ca6db0304095810ca6d71d5c1c15369867e4d9e07580ef00514d96060810ca6c71d8435a8664a6c31c1c2e6535f89c200f432986510aa22324996535d906e4cb29adc6db0b994d6613792eaa6af176c22e5355a64222529a9c5890a99460e2599182a6a3016c014534f8ec21ad4330534d86da09320d0c04503414d2e97c807aa693197c8df932c834309d4048401381b206840095347891a1a6a9a2c2a305d94d0e15186a0a68310e40c6533f8dae140299ec29f067d4cee11682eca673149445b533789b2111299ac295262d4cce295810e927f10e4176487b90f624fa998c135006a023a997c019049124562998914a65b1384225532b8b42171a994c78f0fd94c9e0818216a64b09ac0eb532392061a2a990c52b10d94c76295930d81820442980c5d508a54b9e34592e3920622a296cc04325b14b7e10f82eea5b3087c03d529d88464c02932c643095e499293ec52d125d496e15082eca4af102c14e833ea46f0ab425b80aca467121c12445dd8bba07da8d6c64324de496c12551498c5a0a5c346513d8bb6118210bc21704520cfa89dc4b100c202a253fc22105dd29be02d843d2619250e09c92de926301548d6492f806a48ca495c25b25b122f628488bc925309ac98e492189524a1248cc4b324f9245e259929c922b12cc92b479789661e5a489c089246d23d638988f492231c6453f49098a3229ba480c7132275176638985d889ef1c5427b472b8e1e1caa394c70f0e511cb6387872c8f1b1c443c647898e221e223c5c7110f150dce179837282270224089411181120442087c089021d23862f89148821b0224086430585e20c12184c2f10611028e04380a291b70fa489e408f810a023a449c4b725c521ee449887a90af224c42b48279126209a45ac92111690c8e4908322910b24844704013910a004a441c88511052136442884c907f221441f482f910a20ba40ec8851039132e49584ca915b24ac456484191b62102412c8db1049238e48488e290b3242442c48239212208a47cc931125d237e49888de90eb24c443a48d591aa250a440c8d51101230648088c08fef24643fb48a592322292458c929116121b6494886c8fe724a43f948cf925223e245dc929119d1b0648b86c09173245436048b592221b02459c9130d81132e45d84ca916322e42654479916611e2457c8b108f122b6457847890df22d423c486d915a11e2191c86f06451ff6436832280271ff400947f78fee004a3f9c7f30025491e2d7803325e148f638b923ca45b1c6c916522589a6491a8efc71923bd47fe1b392248c1b18348ff51fb8e3647ea8e4c719239115ee38c857aa35f1c5c8d7473d8e2e1cf253ec71714f946c638d91b084771c6c11d4465887a119222ec43d08b91e6638c879894c70d3c53147a18e321e823cdc7190f351cee38b873a8e6f1c5c39b47358e2e1cd23cfc7190f3d031e17f80c686270be418945e78e36179a647c71b191d17ae38d85ea8bc71c6c2f151438dea450a8a3c71b228d179638d85e48bd31c6c2f4445f887a117a2d4c4410b51450638e914089fb1c7427e45058e3a141227fc71d09fd140e38e8502a4cf12dc97346d38da6499a98fc4ab24e1477613b91dca3a3186c8e8531d85420554056848723b54c6e03084b122e94c66346856311ff23fc469c90111a548ce0428127018248cc047531784d6476a98ac7230c154c4e44b8806a62312bc247530f8f0a3252986c043032a00a2985c4f508f21144457892b11454c26152833e92072354481530784d60a840ca824723b6121c323838301594c163c2868ca60712dc156869ea4bb12dc92e530188664be297fc0f725fb051c0c352f980ae4be297dc42305560bb297cc059067d4bde07b8186a5eb18b434652f384de025a978c447237e197a977c04101254bb60ca92ea901722144054083845a0206040801501054bae32182a304914ba63b4854e921f0c8c360890f10d90776112833e83ab077400c81d4a5cf017c15c80aaa5cb08bc19f48718646224c438529b8fda4a6c3f74839925620e2971c2b725694b8631486270b4217aa96fc1351e614b7605b8e02a5b3097496c480f9256203a96dc1c504694b66128825724ea3b528a6c2fb22994b5e01e847109c24b562a892d3888a2326464890111354b4605b8e10a59f04e40988ec8a59b1d4c3ce52cb8ed21982964c2b3067d0e0e17d8407070502be15b80aea58f007c8a84b5f8e2e2d7a962c49309854b0e17d8382a5830adc3218248a57f09d495ec19504994aee2c092b98a5e140638e850091d3248447452b78316061c1b0843aa56b190c35052b3803e075a958c123003a02a2422c8db108920a64958828a55f03dc0c6482b923220aa41bc83712522252956c19503b14aae926833f0e661fc2954c15924d9)) (q (ReplayFast.packedGroup 6 0x158a846c4a7098542161428096a0db005c049501d9176225242ec85d011d3f168bc8edd210a39140588f5f09563f1483684c29f8b45e476e90851c8a02c47af8fc5296a165484a908d0a4a533493888c3028e05548ab936d203941b68bc8edd210a39140588f5f016e41b47e28035296a124484e93a3113e205c047825104ca41e415094a5885a0baa842cfc522f23b7401a94b529763d7ca6e84a70b2a423426e84c509865294234849109ca225444d889f210a42744508781233e205c027849d29a2023ca268c550cb2154aa6ed08d212a3f148bc8edd006a52ec7af852509420214a5a84dd299a231c4668899102e112c047941904a216ac3158651213a536e2488674a9b313d4a6bc04f08a153560bc84c4a97745e476e8fc5296a4f8c98f94b3212a051c80e852d26ca455c46194baa9a3002c060901d29663d7c24e845109de13d484a84a7299714cc0ac857e88ab13d404293530b12149446188a1117621b422a86850abd52eea66908ca9474c7406c83930aa14bf63b48550a2f3532c44d919f1f8a52d4a68909d22f204f40a1901d20f214ac3b494a30aa145e6a68909d0926532c44d919f0f0222548ab8fc522f2391401794b50126005c27092fd203a52ec83c87690aa2148c292811d02b2425297ec0c10a56034c2a6936d01ee161c97e54d18926532c44a915722f239147e294d101264fcc00a906d016a3d7c25580a9028e055480e94d38a564db2a68d4cb112a455c7e294b5027a407498e836d22f609f4a67c63d0499532e7e291791c8a52a484651798082532c8bc54cd89b64d4aa65c0410926024c09e8143203a41e429587691f8a52d484684db007a5294a64c8c90aa1531e23484bea2f345e484e488391062332a62c83f1199530e2ca84c4a98320340475271895649c40568e45016e0a8483654bf89b252f622288c90a9952d6a5a8edd1f8a049409b812b20f24074a5dc49325de025c0498e45050a005483680b51ebe52e6255916ca96f09e404b54b5826a3f12a59c155263d52c6240847f06f252be09094ad80460932a55c04d08a152a601993a8a94f12aca0754a5888a528e26e908ca9430de4090467b8c3e29f2339c673090219eaa4fc1f30bc952763a4949b8ada47220f6c02922aa07b419f51f7a3ee1072080c0dd020152663a5874d091d525e1fc878aa92b17c44805493802a007c0ed42bb857652460af80aca91f11ac02d913ca91b1fbc3f686f914f9522e3219316a9131bac396548787fa4b0a9d5c061275552163a0878aa9071bbc1a6839f245d483e374851701fe483c39554818e0a1d3c9618327080a4774188547f87da1062a3ec3d72489516637485170f625164395547b8a261caaa3cc0dd0a2e51de06680fea8eb04541c1547387da51c63de834f0e56485c20c546f8c6e19daa36c7490f3951ae24884bca51b149494653078966123a302c5d50c0a1fec454492992524c1aa34c74f0499519e20787a0a8cb21b42a8862b0eb619daa31c86d11da19828d9c0452365518631b8670a8bf2154432545b840e516c2dc545d891a19d2a2dc8df10a1516690b8416a6df12cc9b75457825e14ac2a6545588f2514e8cf854aa8a31c5c311544f84420a0c177544d88a2505c28780d2a89712d40b080a8a8934d4c2929418a88f0a54056544581f6034aa21c43905dd213642688f6a8834c043169426a87f04940c7543d82c248daa1dd191088d50e62d786b325e1460e3219182a86f18dc35054258e1250929e0c643278150d63a792c2a867095c316942b282950c68c881aea85f09bca17416b82d602a2a17c2a1012a02ac240942d803e0922a15c58510dd50a601f85b70895509e45288aea84b073c188542389de117a498c4b100b624c2a10c3490e51507e45d88c2a83b1d54204879aa74700f49d1541b91f21daaa0cd19f08f1505e2838450a82b16dc8b35413902e023aa08c0f10a05459e3169166a81f01548ba48bf888a22fc28e52e584364b92a06c49f10d924c622f893108c14c26054930901554f769ee808e905f20bc46642b985720aec19f540b832a09dc0eb52c9855e4b22984c40b261150262698500a80f173c232530189364c02a02c01f03b1500e435884f04194c4621e9310a803010c03e53ff80ca0cfa9fec62d0d02197a992c19526494fee0cd85a8a7f3092412681e927ef101415e513d895e44f29fac58b0a950a3e2ed862481331254147804501314c4631b9310a7e712541448096a7e31e0440953ef905620ea9dec6ff27794fb60a4892ea7d713d49ef4c258baa30929f4c35f04654f9e09a8adea7cb0a7412453e382c212d493853e1896e499c9249270a7bf126c2ea844ea7bb24cc223530f8e464c3a9edc677091e1d6c2918550862f1c2418b53d98182049c48953d7a5d64f560cd85caa7a7074c0eb85c306254f4639186ab0c154f3e01180bf03a60c0406b53cd852a4f2e2e8869ea793229446353c78ff6182a9e2c4f508a14f0e1388674a7830adc12753bf89364e029dec35d0e714eee01181d6a77313bc22853b78c7a09c412453b58a6a1b829d9d237055a499c0af815b24924ec689f843305d94d960939364a2b718dc8ad53af8c7a19d29d6c495008209f404a53ab896202aa9d4c4dd08894e9e25b9278a74b085c03d53a389c211122bac4d10aea13fa9d0c7a10fd94e7e3ad8670a73b) (q (ReplayFast.packedGroup 6 0x56b2b0fc4a508bd5866256848eac1b586477f960d207e582e09e960b1f0605549438017002a586e08e848501515836b068fe709ba43aab06c033088a3f9c0958fe70182226c3c080332c1a034ab0cc0b7216602c47c180332c32586c4088899266e43aab0dc0b7216602c47c184ab2c36464c87e8033011e098c494907eac3b13649a9561b816e42cc0588f830066165487590f309b24cdc44d919f26a65866097903f2c2f0554150887aa52f10fc94b56158c86092ab09c6fd0e69584632191a8ac1f149424c886c8c831a7c34e840f0c8215cc3ce560d81f643aa9b5c63d0491046608c936aa86350c4223560ba51e010473380b52166582624992f2ac0f02cc8595605810e013ca20560382f201f2a06c5252819564e2539592ac03015498f817100f921ee25580ac8d470fd43a3836f10f61e2a34ec6a3090e1a72903d5e5240e508293bd28f095649da9e2c49927891a663cf91f908060f8234ac6950d32123aa45c2a3291557fe37687450caa1daaafbc6ed2bed54de2ac9536abfb1c2c922490183ca1a0448055fb8dce17fcafcc3530e5157de32d8745072e1daaa7bc35529ed57161fa95c4abeb1b9439555f381e205baaf8c0b31dfd57be439885eabdb3eac0978eacabd71bf433d55e98dca180439455e78de20c1a448c34f0dca0e343a2841911221daaaf2c6eb0609578e1ab95e18e0a0c42aefc7e106c645f2aeec7231e3d576e10f81d6abb31be439a55d783060bbaaeac40d0f3d574e0978f52aba33e0c0a490f2a36b46d491855cf8df62d72ae6c6130d35572e42381b2ab9304b40998fb0a8e31b94a38478d8e8e1e32ae3c3590e12072418a55c58e8e156c3c655c388ce44f2adfc6ff2b7d47de1a591f7040d57061ae8312ab7f0d7439d55bd86ba1bfc18855bb90fe204aadcc29505d956de3ba8676ab6b02cc05b8e06ab6704ac76355b1913222baa92c43d087e54923edc3630fb648fa943c155027a4a1c049801d08f602a2ad7c07f01de4b92ad6c4a5297556ae37e8b5cab5307cc15e55a78f26058c2c148ff8d1e23fc2af55a596be46e404055a3903a235aad0d1b716be01ea3e7c4130eca1f3aacfc0430616088c0e9559d80820242acdc33f25920dd4123559986f2046aa58c061005105060a094b1012d565e022828b0129565625880612276117c0a384ef0ac1564e2ca84beab230d6c187558f80b601faac6c04f2601562e26d851cab13122c0145587855a4eaaac2c25f011d48ce1379232a56700549595583803e173c230558189365562973c49b25ce5562abfc04326491fe602087f8aafb1294234957b80b61182402c80500d555e607b8587031955de07b8184aaeb01048a941538186054c08e409182860242ab9c27323b555c6146863d2ab555be2e185bd0dc14c6605480ab028e0a5498c545d88fe5172ab6c349061155ae252846eaad31da4316885caacf0d6c083556586f2092aa17c49109814cbe13b92bca4670a849978095002a006491980aaa65f0a8423d8481265e50ba9c7c26f092a18f404a80190492093414f938e852312541488096aac7124c8d955618082557e13c9152aabb00e422254e189de5382aadc19506f20932aacc04d08a5555e3ad865caaab11cc131865eaaa706541235551888a553e464854aaa9b02a40c6805d00be4932aa5c89d0b0a1972aa4c4cd2a8f03c427f55458b8219caaa1c1552275550624994c6aa7f11fc25f456780b611a422f8567097d54f60b0913aaa77231ca9cc899088510a6214821d05dd51de1a39476aa6f038427b553589264bba9ffc06327fd54ce3918c1caa63081ca97d20b0e5954b69568292aa57517c18455298bfe4832a93c0610962117a9abc4af26ad54960748500a80b501403d55238956130aa90c49d29ad547e924931eaa3b13d460a551b895602a2071c0e3018d53de28b86e90e5548c63818778978f15cc207879e96f72dec7af85af1ec12dee2d985b71f3d2d36387835501ba0c8a552c4ff14f52a860c984890086016401443a787420e9c1ca8bc6873b0e741c58aa1070e2a921c5c39d07160e445bd4b49a9ee2d342fa8b4896ff2e4c5c885fb17292de60608035022248c4047439d95462de41ce8b7eaa3334ec1818d5ea9d353a477355179836307c32c8b8caa2b4534350551381c222f2073c0e701c600a2a88c2b1056a0cfaa87c1fd16d554362e282770b95542e0fe83030369483e1a380cd01ba483a8ced19d2a1324cc0475507888e46440da55058096013c6f6550381da00a2a80c70b062953fe132826320c953f6a7e90af04be41baa7ec25904aa41ea76ecedd0b6e3c7a400c8010d81070e0e18232a9f7013c24e80a295872c1c5618393159d53e612e825704b63b52a10c6eb28412c2e2fc8b0aa9ef18042fb8c36a9eb123424294f38e361c6434d54f1809e012c7274c7180c6118253dca7b1212311e623850f0a16315a623cc4d0a2a31c2484c5171212144462354ef8c1e47eaa76cf9122323fe49f6904ea9d753aca768c2d0bfe30eaa76c5fd0c0230baa75cb4b169a17ec5a354e99dd613d477454e7895212f2a72c13f2961538e12e86a90cc153860a3857e821b04bc295810ca9bf46842a654dd912e4e8aa68c24d04921014158833ea977016c22f54b5809e114a077c0ef01ca01f29b6d19f0aa549c60209188a2f312ac25f50958f0a) (ReplayFast.packedGroup 6 0x18b4978566b896259aa965c25b25954ac625a81672561518e31686a928c5085600880d883bb08540ee484d807e16dc875884d035d21d62c28662828309e40a047fda47621d43fe56538112594a32fc5b704ae197ab41c2b727555a0602a804322a959fe02a806108dd59f615480ad08020baa9ddc017277559ee17c82fd03b559e664784670bc9115624d804d08a959de01c812f2ce659d68d0808e82d701740b556738a5604bc2a75671885a0f92b37c05f261159b6030913b02b64c22b35c71b0e3a01842325669827204bc81e566782661374b32c08f12661112b31c52b0a4a38c2b30d3a3106e534ab2fd1410dbe4562b2ec42d08725882b2dc43304560bbab2cc4e109b234f2b11d62327454f0e31e93c2acaf1c6c23255db88f6576ab2ac49b2955594e296886cac7b0874b1e56518c7a0a84125564f85fe0bec09055bb828e1e0c2b143af811e56ec1d7564d844601eab25c5d52b014ed629b93b4a6f309349bc82489b4f18f46d356498046046ab23c47f091a19e29d7c491275d59163918520ac8712448af861d2315590625a816101594b9e2ea92e6ac7f006c01381d2ac7b0c2c0ea563b8e120c42b1cc6c50daa172a9c8d249272158de38e80f1067d58d63ba946ca8a31c6ca28563385d20bac1af823683630bd417881b0a8774b1c12453d58c7a093499793d4a7af522c9eb41b1a87606c2982c49f260932462ea86ab0f0a3242b18c7010b9558be255962d88da50baa18c03f2861581624d9604aad30994ab4550b8076542aa2cc34f28b14d7601e935c912302249904699a43a1a621d3c7bd11210e2e1d3838aa7db14b49f64b79824e2de2a3cc34728f151ce3729472a77f00fc9df535f88ea4d7a8a4c6a9229145c62369170a40f0d24903562b89264a12ad3c5972b4d57a63dc95e8a9b31274a6c562780664cdaa7fc25d29fd242607b8908a8f71ba4a3d5383807e4e0ab12c03127055836141937ca65b00f4996560784ee589aa9bc46d22e53e0e13d8f828a0f141ca9b49018bde2402af2c3492bc952d624e94b48f1b0fd43c65541894a5502ab6c6eb2ad9556e139955aabe3124c04b548187825202a44c34929110aee25b82ba922b056448a531d82564c7247ac5f311e9578e1e595e2a65f18f4997523d8fbe48f29fdc64527f554061ad9500a8fb1c14a3e52258e3a48928ffc6fb23fd34d61d88d34abb7121c33b55d78c7a19e2ad7c42d05dd56b621e848ea2c7016c2349162a64f119c99354d7a77a188aa0ac4a723254fc6253859523254e06252936588d21302993c4a5285d48861ff82bca31b11b426250ff8c7a19da87ec227010143e629285609b9b1294234942e9b4f0de4a56811a9b3322ec2b14d898b1642526b7c2511bad352626c955c9a271c242e24cd385460baa424c2a32ac91fde910869a87630ec43fb8d130162334c0598d891bae373404380391b32013c6d384a508d2560c6a4813510921e0444d932d0b5616cc6b790f38086576a6ebc46d010608b4aeb84c49b3300e417b82f50fe622549d18d489ab72254223487f8b4218448a347f78762021caba849319a6454c04b804b00561fdc6a4484985ee0bc427080d88fef0bdc17a87f710760bcc092813d1ab50ec61d88d8904de344c1358d6f109204d46a44849876236241378d1304a200dc0478815109209c46eb484991020944879826d1b310ec687c82751ade00fc87c827d1bae09d46b7825104f2366405a8cd30b6e0bd417881b30ed2212443f82f305e20ec40929534a1f302cc68950f385e60bc409c8769076103469f880d09ab74c746ad50eb84ae5052870c13f231942ce859807d264e01fa859c05900ae456410b8080a0ff0eec1e281849fcf05647f3503f84da0dd414f82469fcf14cc09f811c9f0718f41ba824a9dff18dc34f4e678baa1a2a6cfd5ad1dfe58347338d9f1f06015498f944b2966051c879903f0a5a43ac7f3936509ba20ec44c955c9b3f583473390b308d23f9c25295ad1dfe00e46cf90f921c241fc2d98447113e205c9988263285e43f2870d60d1cce42cc234805b2b5a3bfc021807f043e581a859cd9f21f2438402790eb2be242cc9c0907f2b5e22544509301291643fa9c0d0eb21c2013c24e8d9f21f256b477f803927064e0444a90ff1032228425494d708a6536427785d121e61654261847f090215fc34f8147052a028aad7d5ad1dfe557426e8fe6a2c7010c8b14d9fab5a3bfcb1090b31b3e58926d0c4dd2851367ead68eff1fce00d487596292c1a399c2368da11b3e0154255931f251250bc20590fd2b5e010c83f85b709ba588c22555f1ab5a57c28b0c04322c158a6b1090b32b5a3bfcb068e6704a2097412a90fd20fe589e0218227032a17040eb562581663e0ab10d6212b5a3bfcb068e67007208b4236805b094a01fca17804321fa41fc7f385b704c64cb4b11c93326615886b068e6721d64384ad68eff007211b4116808101ee13142c384d9117e13d42ca90f2ac170da439c5601912e23eaae8c5d524c156b6b05903f1fce0304ad6960d1cce00f4a9a84692ba2049487590e11146137429593a3112a226c8ab8781233e534c069854d028e143c98f8f830142535aae8c89727463f9aad6d60b207e5834733852b21d6010424995352b2658047f390f32ba23e0ca6984a10b1220ec41c88a511a253642b090e109de)))) (q (q (ReplayFast.packedGroup 6 0x5ace1519730ab571d6c2a485470fe256ac6294d3980723d5c69c8e029ab73d7c13193311e7134e610096b29963522c01c8d5b0b5e111c44e87fb1962094421c82ef05d607e410e82110b325c6c315862d0c9a34dc69c860b032a0a7c38f824d067e1fbcae69396ae3710e46ad85af0072111c44e85850ff6522c658825105de07e42cc8211043a226c8cf971b04a20bac69b8d39011a0a7c19f95cd1f3658747c9572981ca062ab93c62d2e371a94305865d0e3e1d6c3f84d5b817632c41328251087200e40428d311a663df42cc8195291610a481f82ef1f420844316833f2b9a3e5c9fd940d1ab55736253815d0986063423f80e90afd4fee31682651efa021432d8f39274604d496b889510da50342958f971e9a0574b6d4cb180724fec2d78447113e205c047948b027204bcaaa8cb12d795556315862d1f02556c7a852478c5a1a9492353fb817632d6b118f3899631d6c09285990872063c0c587f106d2039408340bb8a8202ea3b7c62d09461fd22a0c46d2e7513ee27a90f888ab1e0c3f640bbae36115421c80bb2aaa1504128826304ca32d46588e3d0b325cec17582ef053e187c30b861d227e1fbc3f893fb0e921dbc3d084fb094e14bc0ae857e8feb02143fa4541ae76555421c80392b9a16dc8cd889d112a227c2c288191142205c04781250b32063c0c58541028e0394a5a94fb052a4ff41768cd519ae187c89f840f0fdd150601c919b113e205c04788950b6e02142338e6f0c5a128cb5e854110d95736b118e14aaab10e4b94973b0b3210e401c95552b9a466c44a889f1032228440b94b5011e1744092818f0316051c07294fb052a24fc34e81f9043208ac38c879128620cfc0c882fb24dd573621c84a91242120472095cd1a921e3c44a8e4311425362aaac439007255548cd889f102e023cb93813905465cc472d555588ce38fa05dd71b08aa37fc2db82632e76119c8cd8e0501765c6470740bb88aa166421c80392e3637fc131973b2336227c40b808f024a062c0a382bf0176209c4858895117622742c285b70bda1e8c33e84a912421aec24092f12aaa1994ae684750a8e1e0c3c785631c115d063b49676ae7f4ed4091573d82b25b6ab9dc599098911ae235958eae6f00e4b9b550982725422b9cd15926955cde26c81392cc95cd613f82eeaad304e4ab4573384d64b7ab98c26d05d55cbe26c8f78ae5b18a431385a10b995cae2db8662ad675acca18571b88725c6ab5cd6b911295c9e25785db2c215c5e7ad93c51eb911562cc84c508ce10e405884550952248424095cd0f1e5c9cb8b972984a2334ab93cf851f0e589c26c85890a4a226c460919f2c3a152c092875b031e1fc407b871f0a415c5e05897172e455c96aac971f8ba25842b8bc4550872166426284a912421204ae6878f0162589c44a88a12d6e588c79b55cdab9a1fba22ac0b10b321314233843900720214b8f825104c6023417781f904423d647ad8f63009a589c26c8455112a227cb8b880b031a03dc035571fae3e5c8eb118f34ae3f5c7cb13571b84425c6ab90c48308fa130ab8fc599098a119c01c889f102e023cb8f81351e655c7e2cc84390072227c40b808f024a063c07b818b1016225445080852d6e013403581f92e3a5c5c2db97191f3604bc0ac8f50ae3b10e4b8dc26b05dd5c6601c889f102e023c44a80850c5a5abc2a096bcae2f3d8cb578f5d02b214ac7a0571589b239eab89c4e11c495c4600b93ceae1f523c838570d825e542293cd2792789530609396e129815c2e21887ecae130154b2693e0ae0f447c2d9908ea34b18b435291a4ae0b16bcb805703807216bc223570180721a94ae852fd89c2149497e4189886204fc0c456ff826a1d8442e56fd8932594ab7dc05522c120064008304adf317fc58156f783e617a2229c00b08a55bd649a878a9073002c41c8112ade70554b6d56f186ae0cfab77cd811a9e49f469d56ed91324e0ab75c89723355ba683185d520b94d76295935c81230114048561badc22252943d61b250d5b9e26c94c92c4d5b96464961cadc718b4b70c49f2ca55b76b13852b2db94ea601e93a8adbf03ec09580d2adbb5abc44a56dbaab60de4b6cc13f091a047ab6bc6a90c5a4e8c8df92caadab1a5c31156d3ad9a5314a6956d1a49e1992b67d3a311925b32b0dc015002e055409e961aad9b14ac270812b0a995a8eb5188ac85170adcb20409185160242b65c71d0e32160212dc25b0ed21992b64d2e522b20202b63c7690262153ab62c24f04920a4c1db83c3031d477e3eb91dead8713d450956c187ca08fc1ef564d80860414b2656bf87fe10eab5ec4472d7746fc33156b991425ade02693c4ad6b18b4a0656b3801a01aab58c36d02215abe316849b10d95ab6316849b115949e625b804924f15aae26c9068ad5309e48a656a7a6da226a2d4d6272101065e0cb85a8821f20e408756a58c5a1982b51c475112e2314221864f0a955a860ca82730616076a991c62d0d525a5a160c49b0baa16bc354862d088e4bc4930889d05824c8ab4fc89d0b0a1992a18c5b728615a7636d85c4ad3713d426c88bead33030c014520ba4161ca2b4bc03f0b6e095c978569585f20bf40ec5693807a137445f569185f20bf436586dd0b8a0762b47c1250a995a361118213067d5a2e072833ead130004b43c8a1260149d61399274ad0b) (q (ReplayFast.packedGroup 6 0x205c0478125113a1614691862d19aa198c805875b024e09b41f0837920c1348eb11900899a719242e4825104c6099469c8cd3085a10cc83c8d9f0d62408c83e82a30c864bac254869f0336066461682e9245a11a411b4cd39a72099413182511a4641e46cf902319a641f2811c6b10072111c44e85852e31348e1288cd304c634e47e28039088e22742c28895010a5d547e590a50c5a128c352865d10da348c09f90230a765b3a691c2632eaa429469c8fc50d4a19242e48d22aeab098c69c8039088e22742c28fc5011a1ac43b0865d0c5a4d7c7e4469d8e321a72ba9c7bd0c155d4609c8e609ebf1ac47af572384da0a8c97582e703225c8aba7c6b12e9b1d84332574b8b6e16bc7e257198c5a4cf63b0865c9a7316bc1318fc48edf189432485c9017600e45bd876f085a34e47af933d2c463cfa99ec64916f65acc99e4f5f84da2eba69cc0390c9218945bd8447113a16142e480bb04c634e47af8f651e5a049435887612e034d7c32e476f807219243128b7b088e227c40b889d0b0a02ec3b7808f2e025c64ba4c1391b3d5c6601c8447113e205c04786b102723df2b80c6652c531d843b48d9ea67b1ac466a8fa09a73098c7af8f650d62348e0468b028edf098c1328f568c4b02ec691862504a2375c69c8263007202c40468e4b1c825c043b74d3984a2375c1328221196258a413280390162023472e84d90edf163c3b096a70889198617c82fb07b5189669180bb00725c643308d390c4a4cf42db919b01621dbc7474625807208b42368dd7098a0204081810503064cec312889f102e023c09c826d2c415d16b118fcaa67b02c47254661807234e499e86610b6e466c66a80b1113639e48cf87610b1e1364b5e966988ea152a330c0392cd21a9c31680b12e021d8422291bf0cc159a60588e48a67b34e401c822d08da375c262808102f205fc081810503064cec14a8625113a227c2c28903102e023c99e945104da59a411f811ea8a3121423f84c0a67b1a9c31684a325ea2fb43d586608c4b00e422384450b565964a28862503e64cf2b80c4d91c8134e63248d392e8e5c0269cc4a9045a11b4262808122ba040c082818309024ceca798d390d961ce4b96572383f250c2147c467051d5c666919719044232c4b80571984d6375ab80d7010162588c70c57018162588cb9b8e1caccf00e4b3352a584d60932692c6a70c5a5c8a691c0bb2e024a94128826304ca375c7b28d231a4a3d5c21696b305d60bbc7b18295053e44fc353862d2a123d743cf8785260a30fc47e8467114a5c5aa84c5952b994a96b8080bb2a124a92b8bcdff1eb20134b8b52a580725c643b097452e6a16dc8cd86a72d7a226c7c98475233e4a92b8cc039010a3e547b28fa9266e16dc31688952e3250347c58f9d2e5f119ca615509ae0202eca84972f2e8f10b4b595745ac463cb2b97c0391eae3de4b10972f0b6e466c3b0858f2e735af444d847528a5542601c97392a12466ab9cd7371eb55c0605d822119625c0412882652c52375c1748f791c060a8c7c0862d0d4e1924042877d2c4e1d842c7889518fa50342ca8f7aae6b16dcb4f919aae471d8c099885cae03088465880392e02023c40888991a925c8ab93c6a72d495c0609c96231e615a167bb96b71ef5495e2db8cd58d4e5a12658c42d2e6902ee65880bb087200e42cc973b08d25c0466a825104c64b7c17782eb03f201e414a9341028e3f142d78447113a22542c287fb10325c9ca7d82a32111335621c85992e865cecb90803919aa16bc223889f102e023c0929729031e062c082806f00f201d48aa925705d9335666a973b08d21664b9c8103020a01bc03c80752e8a3f14b1185b723363fb4b8c9008ae8b10e417685992e8624849258d38ae871c5c38c87eeae7310e401c818f024a5cc604788111132466c7e2570199625cec23480bb08721924b98825104c64b7c17782eb1ebe3d645bd81f905465c047b15731ae7632c42cc80bb0872192401c973116f6111c44f8817011e04940c7807905de588c09c826d1e615cce5ae87eeae6333546584cd782b2335ab8dc6cf0b8956aeacf97389c8b09b45cf4cd588725cca658c0bb1962335421c80390b3202c4ad5825104c60bbc1758e4503f20a8c2d78e49088e22742c287fb2e4d56ae2cc86490b9210e401c96231ab616bc223889f102e023c0928139031e5ca4ad596bd0c5618b471284a908720a8c175893f0d3e09b48e68365197a453aae7c159027e335e1bc92a099ab02ec658971b0b5e10e401c8447113a22542c287fb22ae1664ae7825104ca0bbc17580b103f2087410897272916335c66a8e65053e0cfcae697291d0204fc71b93d91c495ca6b94818eab9f166401c8447113e205c21c80b1011e4cc4092818f2b9e5af4a45862d1c49573e3ad95ab2b9e1fc2b8dd1e904a210e4042859905de0bac10e821101623324663948b053e3a1c19f862d2b9a39f4a06889527463882aabc30107b947a60588d5bac46388269cd2fb23d132c605d80390c9232c45bd8447113e205c44e85850872356c69c825104c6166417782eb03d20a8c11b8f6306ce18b435295570fe134e601c80bb196219245bd8447113e205c2e48439011e4cc40928599031e56acb5e8d390c5a3cf269cc0bb196200e43248b7b088e227c40588171ab6023c09c8439024a16640c780f71a72) (ReplayFast.packedGroup 6 0x422491bc27f2ad200e466a85af21da127caab5089a2760554a9e862d119e1d6c844876320714226b35842d2c7a59b417c82fb07b940e6876903929823f82467c6a70c5a5c9c42e88ed119e4c147ff812720a9301e6b982190176094460386b12111301e1288d73017612ac10c87a3007242242d78447113a16143fd82a122a25904056801f00be01740af879f0c924c5c603862b0cb94226150905e980f24a498b82e7048e10b432281f9043a0bec305959b0f4a1ef436185c5180d417e25580ad02aa051c8a8805d00be007c49482e7048e087417d959b1a8659846aa5017854202ea6b9c0bb0956086401c8d73202e1a9c358909f088e227c40b808f025e0a849ce905ea02f35cc10c8039202e427c223889d0b0a5d3280bc0392e9633526b9c0bb2636098c12880bb095600e46b985af088e225480b908905424544b2080ad003e42640aa8249093240843159652a02f2284255862d05424544b2080ad0092055498090172dc2420a6b9c26304323f126b4c21d05d916a61a99530843302ec10c82212719086605d87a311e24db498d82190b5123c625592368b5316a4b1187610f4602ec4788d690b1614946b9919b1136467c2a584d91ff535ce7249091211235aeb5c96269ad31d8401c9099223616dc8cd858f09b25ce2478c4ab02c21654b20816b09860aa423f85830afe4cfc3cd45a98ec200e466a97272aae16dc478849b113216a471f421989560944131933d2cfa596c9a2957f043235a46b58d731ae24e426b5c761010a18b4a0688c3011a4a326b4cd691ad64e42abfc25105420ba2aabc7610072021431686a72e4e217447688f110da226429f8444aaab12aca2581610b2a59040b58015003e017c95982a92d2a076419f82e106b606329fdd2f10c560a8498b538d996224a29aac92924a310b49285237855a48dc9aa848122ba130c0bd86410c2e0bb29aac2ad2c820aeca7993550d414db6236931f29aa020a9aad3b30db21e729a2c2a12c810b9e1738928a67b094492e801f25d50b9e21682a105cd42862db85af214124ce9988933265948ae430922aa13f16dc2d7909ea43f176c9ab8c710d361fdc27f86d70f3947a6aa79428a1ef1e1463450b387c2487c1ed507d894221b283cc7612e4d418644d878101b5408e00f801900f9402623c8fa1a33e1542664c0850a5a4e349ec4c05808642ca332c6d70ef118960938b00817702ec01c8665180a332431285af088e227444f8585102e4694047948b201118966648c050c4a588c01c8869011e204444c844509b23fda719c21f2afd3326332948b0cca09fc21692df180a332471980b1007216bc223889d0b0a4694b118e249c6700e46028cc90b5e111c44f8817011e22742c291a5070a199405d8e331e7a3ea409386b12aaa4bc2719d48b0cc9348eb4f844699931924312866504fe06546028cc9207e10b414e8e3323d1332660286251969301633286250176348c66490232916099401c85af088e22742c28d9f0d6230147d08fe4a0470994128819501623984021821f21e6074c384920925bd332601c8cc90b5e111c44e8585112a10b469182510cca189405d8649032a522c81f829d1c66418409f80b120f219240ca903f085a0a7471985af010a18b4251876f204621b2830c6490c4a19941288195207e02ec6918cc9085a0a7471980390b5e111c44a889d0b0a02c48304e338086087c87981d305f20c34b8d8e32a0c3522c2d78251010a418483cce8f1c4a1ac47d05061885a18b4251876f10da1d6c1f0837920471d842958e38999310b469182510cca189405d8195207e0a746648dd51ba638cc0588e889c67010c10f95aa9a731d846694cc98cca094421686251a4600e46648447113a1614a4580b10ec2334c96f8e869993522c0ca82510b56194432d963d21e6332409f8d39010a128c0588e211c663d7e9aa93a299930944216829d032a40fc04680b11c42331c9d184e12e52226c2c3936c998f3324663833e9a47099431280bb0072348c7988f7d1b3e16bc3588447113a16147d04d2384a2199405d8039085a348c2d78447113a225444d858522ae1e047af8f3f29163ea43b7875b2046049409f8f5309c2030498e80d906da555a811c42d07c20db41bc931d1ea53e863b081352e013d7e69186b1007216bc223889522ae22742c282650cca1d84a4581950cba1dbc23a862b2aaa3cf495281271a670304b584d3181ee036a691c6650c4a02ec01c8fa329163e8431686a71a461894332948b1f42065481f8d331a6210b412885ab2c7a0a749fd833e853b084414e82e69a7302c47434d23888e22742c2933c99a718b4353865c980b1d843b7c62d0d4a1972332c625017600e43b78cd32e96111c44f8817011e348c332842d2e9200e4223889d0b0a5d3a332cd230072334cba58447113e205c047889d0ff6161432485c91a723d7c9a281f92e921ac4332975318093d7e669974b1a4634e432485c92e463d7cba25009ae9e367c09990109a7300e4223889d0b0a4694ba796232021348e01c8cd32e96111c44f8817011e348c216962310d1348e669974b1f8a00e4223889f102e023c0588d232e460a8c32184a9268a1a84a7981f92ea250c40c8926f05f647e42049509042d348e01c8447113e205c0478d231a7233546cf8133201534e6804813321ed348e01c8447113e))) (q (ReplayFast.packedGroup 6 0x163c89c95af2b9a52343c982169adf138457496cf027e41723aad0f504be494484e43838eaa0e0c570c22d092211b46d1942f22be131404084871ade16ec2df8541020a060c39c8ae1267535be2488671247a18a2570cc8f0c4d0e0e3aa84911b462b84058838327e2588c6b74ae583da07c419f438395ca1d5457080b1011a0e0a571c4a7285d0e0e12880390b56111c44d919f112a22842e084911b464fc46b784e1276256bc571838304be013c72093c51c854ec630e942f098a576c2c38ddf8eb6154a6b7ce1b1c3e38749fd8d4895cb503c3aa4ae180722b846fd940f0b5617042df84471136467c6ef8dff194e32ac2488251011a097c31e8e030cee1d6c3ba87711c224a5c270928d27b6129c7044ae19ade588ca078d6f011a094401c85ab088e225445085c10922368c9f893b109ca097c57295af0c3a13145708587027e05fc9aa96cf1e914d5607d84dd14cd35be2488da300723ccc9f88f371e6a5adc451889726a91d5605280390eaa35bcb11846d098a161c116808101ee150408281030b2a05e40c18ff92002139499d84d923d622fc591855d18414bb6873825f1c66423a3aac0a50eaa4bb405896231c454bb605280b11c4639dc9d488951136455c450919f011a533473f84a70b2a130c262847f08ce39b4a9084ef0afe051c0ac94d31c691d5605280391e7638347c894a901f6137444d889f0f02467c4059623026a533412880db01a63e6405f800b0182129c2ca806b1e9e07e40d1853302b20bbc7b081230b06108c21c875525da1e6aabfc1391fc54db631e936caaaf0a7c10b5469a8d24de2aaad56b2b5a11ba734c6730cea462c17782e90c72577c6478622870700e41c18e5b1cd639a422281392dc954c61388676a6ab4d5422354c1807204e4b3a94938eca4a32a07c49127854fee9c294d8a76312449f88da32e2d4db61bc86770eee4f529aac5ab27852b8e57184911b464fc401c93c30b56111c44a88a115ca4d540588e5f29b239729aac0b11cb52b9670196851ef12b8e0528f7f0162398a570c4910c7a4f0c33b86110c3618743ba8ae315ca2b84b21942f094e487457387ad0cfe3ea29a2c29f1f054a7603d929d05dd4cf6a2e853524514c2636884e2a6071e145bb5095894614b40a49094a56b1e142af5251843e48260218e33032a074c384920905dd48deb438894a33b4ef439c86fb03b1445620186a0a14b11b48ae4e8f854e3a3a850c27f01c5427e2c984c4a1131b2c39c505f8e361c5c3135039885e0bba80bc2f905fa074a53fc42f14fd168e234958e81c7087c0218e33032a40fcacf81d305f20c342e286cf0db611042d1934b25f200a4aad80e29d1f0aac19f4ddfac4637ea6eec4a90d413756254848e9ba711bc2604dd188fe130a6d1c467230d35ce2c384c49ad30be4b784ac3854649ba478c2a325690e0e26c8e6881771f7c9de40a58176029480b92888487055409140a58176029415684b724ce0aec9d5964104860a94240869f0d42179c36a8ac30f39090e05d80a504330ab4478973b124224fc30b84812605029605280bb007208642559017275659048a880ad00be057c1218383088e16bc84f8dcf1ba235cc6b49390870722544508383158711bcb9d43839d1e445489a96b72251090e25580ad02be454402e805f2c820e0c6ee8ddf27624e4210cc219014a02ec324803905ce405cb20824309564544056805f02be35cc6d18dd3043a2b0c467859904fe5d0c9c886d928ce4a6a6e9d3550175368e05d80a5007208641738243202e12ac056915100be35cc0af964127560bb411b83671b4616649cd4da380720b9c31690a12222111c24d87f49ae710e42198ac39ba6375492442438176405cb2084ab015a057c1c18d7304850e0e21c973b0b320bb430f939a8487405c10c80bb095602b46d182ed04560bac052864904da58843be83830902090c26084c30c3a05d4ba2830f027216dc5614383895602b40af815522a2017c00f8c07049e4e4436683829b47029401c965d02724674ba24d7384424d52603c2fb05fa093a5d8d39b291a29f436287a085cf18b42d786a525e1086605280bb04a2098c10c9017176212ac8a888cf015a017c02e8ddd1bbe057c173821d067d2ec605288cf214908661328251014a02ec01c862d202e4eacb20821909564544056805f02aa58cc4678d9f24a207e45d885af2e0a111c824961b22192ec6128905e919f10e41754219acba0baa052c0bb0956503c05d84ab04321e8c05282ad24ce0aec9d59641054a120434f86a10bce1b543ce42a588de4572052c0bb007235cc60380a5054a16bc35893fa854b02ec25582191b9e374480b9151015a017c924821d26a902966038d730176086401c86a7014a590491b87a3017635cc60380a52c8212ac056815f0f3e454402f8015275600e466a85af0b560864959967b043a4e446dd878508de2e62052c03919aa16bc2d586a7017612ac10c87a305524224152879f246e0a543538bb1015205540528763119d2ec63d192b329260b8c8fe8b87176a1ec45d840a5852a18b4042815502b602946d193092071368e353862d1b4636ec6aa93050a5a5ab447d5309ac7a10b498488cf05f20bec3ad83dc854b0aa415284ab289605842ca80152d96555410e82df2cf64e42844c295007233542d785ab0d4e02ec25582192a7a) (q (ReplayFast.packedGroup 6 0x1d1c1b745698ae215a4247574f89c21394554574d8086075c1ac968d25f25a62b36c4b12cd95d16249908c89a7134c07680c6ae731bf439c573388de5142598d73305b60b34598573396660b2c5a15727831a061c2168144a7af09ac9eb572385fa0bec135824687bb1de41ee571f85f64cbab76c53305f60bfcb76571b850608842e081d4ae33362cb5c8d26ae2f08040fe8cb88523050c14854b185fa0bfc21e94b0ae0b0bec17c842d04fe0f6ab78c2fb05f20a14b785701827a4bbab78c42d07b55bb60ac8122add318f460356e585f60bfc0aa813f02355ae617e82fb27815ac63d087e6ad3f01cc0368028ad2b09eca67c2fd05f6533ab43c66d0b995a16197832d05fa0bec123824d0c860af2b3dc63d05fa0bec13e824caceb11d42a8567185024f5ab29c04126a12b0e17e82fb1585594614193d6ac8b0bf417d8271299d4f5e10f93d69dff0ab425b8efea6a30bf417f843d26a14ac629992b095b72b6c1c98ac8a5b34b6476d56438b4a1792b1ed45f060958c68d08552ac430b9c8d280012d0e23b2734c2210b8239a2b0fd06108894bb6976881094ff09fc53f558586da5612ae8c2a11c65573624d84f52d6e1e14ae5c8a711a6157aa09c4ef2ca923dea0988f6a84f1494a1396b6ab93469c9c2964a900b01341008805260156b61a98206ab5704dc3b48552ab3712ac8b546098ff61822ac7c13526624684a66558584e2594246bc0372b0920fe41f88d6958b2c0c54d81a7158926ae4d581a7136103a60748502984730a44888c229a8f04cc18195cb011d14f629e844291fb23ec47e8897114a111c00093009a8b351c6a2833e82d712d40b5557f89c21494a5e557799d633a419f53b785424eda63ac78518e9555e220847d091619dcb188674a7af010c80b53cf8b665742976c89908954b663c28ee2a54f149426c812f2979488e07b851c9bb737646ed833ea3e71b249114fe79fce023a7d6c1391f594286ae4812720693fb68f783dc9fcf5bb44084e458ade13fa719c26d04911b3636691f29a63164ca0a4b4b86ca49040c24b49969230ec61a85f91695334638384e30db6172a65ac12f1ea1038e65a80e3014a00e471984d9088a227c40b808f2c4655fa65accd10eaa17b48508cb499a31d542f685c901c602946688d311c67588c7fc4d318b66139426c8e4499a3588c7e34cb5814a038cb118d3081c71d5404680e3196a3344719825124a138ce01c80a50bda17247f684e1088a225445092ed09ca38cc2d9825f183211a47f390dd09524912719c039088a226c8cf8895114202949a99097094e16542628469210e38cc922d71f29693fb67f1825f1fd93f9e12f90dd25a643ea719d0872b1a428a668ccb501c609443aa80a500723dfc12f8f61032a522c7198043043e3e942d581d3088e1c2444a924511424b64024805b26023e2265ac0e3011a09440528d311fce02c465a93a309c2226c8cf8ccd19a239dc27293531cfe165495393c38872233ca8482ef053e0842953ce631d1a43b63be8765254d3f9e0528d3101c6023401c8e0d1efe4e8c270889b113e1e048cf880b1f22094407d80db01a60ea4005855300d6163c0fc94431f4d35be2c796449a63388c0588f3a81c702341288755085a3f9c69892df01c610b405284e121da00e46b7909d027e413a876c039014a1384222889b233e225445085ed0b9210b42728d6f027e43b480f93530b66415c60c84a708d24114a5a85d12c225ba2876c039213935be2f685c9007243b42d98d6f213a3ffc80f40e384a217b407182510bda02942e48fc7270616cc44d919f276243b409f8fb50a5615347fc8d451a8e10b49a9858f2002403c46795af2a12555a9d8c4d91ff14b4e02793be9a633f9c058842d011a094405280391c464e8c270909d113638d43c0919f027e3ffc73f85250a9a15442c3875b031e34c4b384fff82b216540c54fe7885a023412880a500723cec7ff92d30086087c9d184e1213a226c7a78781233e3f9c7cc961d1f213f9e09f8fe702b255dc9e74d31860234c2969c0a51e7610b404687550bda00e42e48b7b09c242747a7813f21db13945754fff814a3cec216808d007238349d184e1213a226c7a78781233e3e4407d935301a63e6405f8fe69fdb38cc7e34211843a084419f4dbba70a352265accb51c8d35be84790971ab75b946a44cb58162097c731475587061d5465a8d6f2c4602c46ad803925a64fc44348fff09ca3fdc14384d9088a2e3444a8469114253647f64d6f87061d5465a8251011a00e496993b12746138444d919f09224fc49e1958f011a094431e86770eb61c042a9855127aa4f5c2c3852505f61d3c9cb90ed1b761dec6b784392e65563e33993930eb6464c2c38552a7870e0c3aa8251011a00e496993f109224e8c44d919f085a42749e1936d209a587482a5579a9ca4db433a53b18162021424893a309c24fc444a889b1cfa467c250852528c94b4e9f88fff1fee4a7626c912ba5a6587265ac7550706021479c8cb5274613841288135112a226c8cf849127e23e5c29294650a9a125c8ca509da746226c8cf878109c2598406096cd028e55e40694f9fa70a4ea26e5c05b08d2587a6b7c25104be3f1410f804325391d561c180a51f3e401c0588e852c4604d41288755085a401c9d1889b233e37246e5911f09ca587489585951ade) (ReplayFast.packedGroup 6 0xa54a59931f02b62fa45f684631b66447c827968d007204bc7f3908e88c72fa40fc803905ba36bc826968d025e5cc216ec0390d6616bc223889d113e118c40b82dd011e1044a1f4bed9e023c447879621056e3c4a5f4cbe919fe3c44b4682571db12fa612e82551b665a348474bdd9d763ac475b96211d712f6601e80d317af1e0444d93a29797434480382552c452ed627284d917692f2664781f30dba0cfa5dac5c91dba30625cbcc17182a143460e4b898e0248142e64017802e007403f4b87a9fe53f25bfd0012cc2415a5a5c25d24f92a9e7fa8fe91f823fe45538ffa964302cc79a4add9e1a3c547598f111db214942c5876109c247a2553c49b0a4a50ca534c5b7126529966b38d7f1b6e36cc67f8db90b6e095466a4a63a18621fe0598f908d7f1b7c28043e5ae965c1a1e9c4e11fed0e961ff840b0319079e23481e709890e2e15e84050499079e0f3975d2afa07cc38d846908f6016c22f8491092611fc2cc8595071601f402183a503020ffc1e943a5aafa11a423d805b08be16642ca8b8908fe124c248871b03e6079c1c5807d00860204bae83a516fe1724ad28a6514c60f9435f84e510fd1afe27285fb18321afc53443e589ca30ec6178c1d0cae0f92532ca65188630ec3da8bee94cb29943d88a6b8f8e30fa532cbf10f5a2fb2531cfc51e46098c89c487f983629ac35fc51714b10f9626c912687bb2a0c34b8c92874b016c234807d0086079c1288335064e102c20283dd03090e2e9128251020a05fc0c181792cbe450408e840d080a1b2436b87390ef20f84189838b1b3e08a41f28697074a2b7234bca8316410f961288b13074b0234baa42298452324c5418c0a84531eb43da87a7181d079eabe871b08d211ec02d845f092211f4114916100864a7c03e807f2496040c0f383ff081a1014262859902fe1654ad29225228206dc01486c90dae06e43bc83e507162e646cf8aa707490dbe36d9140845311a42628229092612442348b9701020b7c149975d2afa07cc23d805b08be11fc2cc859506de10840c083d382f62e1a1b7c37f01020b7c1498385047e016c03e801709ca07cc5a583d9027e0f4c0ba8697064e0f9c20682b5038621fc2f6861514ca298c35f836f19262ed4590c7c119310dbe20c888710e62f742b8836f0e8a326235fca830d7e10644458887123e21cca1087290ae21b9c5e44a838f8e1ec45414a6597de29946058c0d0f72304a532c4e517962c84532920f17d51a5e04081f3057a2dfc33e86972b4a08cc1a08be917ae30246088bd9181e1e9c3514bd797e22f5c605c7ad0f4a302a5ebc6a317ad2fa6272900b17d21afc3e38a838f7a325a35fcbdf07d210644458887123e21cc1b786bf0e8a1cac541851718dd2fa61f787b108322e4c3518887126e521416d8be8a01756946218bb50d462f725dbd00b1e4644bcac79122976b1ed46494b4b830a04845a58bb3881658da5cbc2292afa07cc38d846908f6016c22f8491092604148c084c50b3216540c1965f2282101436486d7062a1de41ef829f05252e4e77990331fb63dd49f690ce94b313847fe430f89c23f42114c46904520c3c19a832707fe102c202918107bb11a423d805b08be1244249847f00fa063400b85990b2a048c27f81450d921b5c18a83dc861f08a4bae84e508d211ec02d845f2afa12441878081098a16640c0859516fe1724ad28a5917322e2634b891096ff07cc11685db057929665ca8b93154e2e3452c8b7f0a2e448a1bfc3310dbe13fa187c469230108a6bae957d03e61c6c234847b00b6117c240822906fe051c1878b8722b20bec17e824c970f016c040818505c60d7c15e913d04652e0e1718b1d86be5afa187c491064e0ffc206840521660c3c0c58185071616642ca91411b3e1df43648739074a2e64553c7ad0f6a2e221d2cb8717661eac5da422988fe08a42058405023d08a623f964f02a65d74272957d03e61c6c2348491067e4564040835f06ce08a40c782bd0b321a5ca72877d171a0e94557854917650e961d28ab10a922eda1d2cb83154e2e5c52c8b9905b60e941f7945886ff5d74abe85d108d211ec02d845f06fe13142ca90b32be62c72859c32708421014859437faeba55f4234847b00b6117c240837f1bae07cc240847b0546560c2f286d526f10dfeabe81f30e3611a402d968506fe0ffc15e9159227a4fa4040437faafa11a4b4281f30e36016cbaf9379049a0dfc15e9159227a02040c2818f04661654920575faafa07cc38d85d108d2408c8ac840b16395d76abe81f30e3611a423d805b08be4f8c98f975102b613fc36d86df22b2020497282b70bc94bb601c92ec979b0e8c1d48bcc9dbb5d7476e52eda5da023abaec5af0b663b7ab0cc5892d9d1a4e34981f32c85407627a85891a92407487c53298a6610f4b0c50858c5a1aa496548b3828642123a1c5972651193e3ba946e8b3b167432787431165169e0f785a70bcd5d6ea538754a6ef128427a93772a4155b6064956ca6131804a104c8386c61bec3f2873898070d1c066830895931b0c984439d8dbe1b2c271438f96262c3c3d78afa87170e741c5838f157e0e24560438f87360e3c5644c0198065d6c60087b519055d6e3d987cb1821300e3e387c50f5a300abacccfd0b12340ababc0b3016e37f2baac38b2ea73abc0958ec2aea302ac20580a88ae3))))) (q (q (q (ReplayFast.packedGroup 6 0x2076081810500de01d4a0481ec8ba7029414a8f6f08c63dcc2e981351e5d174e0528f6f0b5e349c976825104c609947aa85d31ecd158601c8d49112a22ec44d919f0a52227448184d9014a120423e82950ac202cc8648d831b0220742d7846325da4334128826304ca41ac85585d380860654acf85d2903b04d47e945618072352444a88bb1136467c29480a50ac23db2294d61d024a14a22b0cd49113e205c44a88bb00720974b11808f024a3cdc294c4d90b12149424c84f5117e4bfc2b044ed8a021b6c2f342b9ac9a4b22153d58d25c6118a061c0eb098a11b40f384910926120423f847d08f60a5426c82a709da030c2e48edd0886225427282b888e711fc23d94fb29c2548215cc4d918b6314c2c482b927c63bac78c86b31e2d0ae64508819057253eca90814709de15fc2948eeb103a3c6215cce971d421acc75140c388fa1204249849103ce131423680eb054e13b426c847f052a010c061832b06520c9c08282232c9a012402a82bd09ca22d444e88950b0a206445093c5057213bc280952108a21b2436d8e9708e61714b508ea11d461acc9658e98903b16bc346c6b318b50ae653d836306ba06349568147235e53ec9b78e9e81871244262846d0d1a11ec23e84810926079c07582a709da136423f82950186040c03788b5113a225444d8903233e207415c94f31a1234442318d18903b206426c829507fe102c20697510316160c09285032c3a14a478c82b510390ae62498491098a11b407584d908f611f423f848103ce0a9c34680c3116a226c3c084e500f201bc08180f7008613b48ac81ed032602fca04882129660ae406386c90db617140eb81d904a20c045ee803d01ad20860f9829505622082294c8a110323a84a7d94d9028e14a245ad3a3088622dc75c482189b222d4410881b112e4e8c22188b78b5e3ada45aceef1e3e3c9435685d518c5208626c88210b5e2074b00844290433a8475b8f21010e53ec9d4862d028e2254b078528903b16bc23184431d4a225402794fb11424f140a3857f1e35030e41080c28d1b010c92580712d21030e1d2804326964be40f480c32d1913b626c8f051e0e3b9c67d8cf90b5e110c44e88950b0a1fec40c84ed1e120adc15a82b122b21a3423988b5008620742e948b59e0e3c1435985c91dae2a0463b81fd0a32182a40ec32b19f233ec8ac8e9b1e0e3b9c78286b3052a593402484e5014631540a3858f031a493478545d3856a0ac48ac85d28d1b33e47738f05056a33ec15891590d6646acb4b92cb04a23b5c77a8043032a567c2e9d51125f2030c9a544ed9e0a16bc359862d21d6459c69c876f25963b5c1288f0b0eb63bd402181952b3e10c43f895bf0e761bec0ed42a789b20a54a5382a71e0a3c1c74d85af088622742c2890305463c24352862d094634e43b7868d1e161d6c3c184390fd90a9ea5384d9052a0a9c7508ea30b5e110c44e890308c60a8c75244638d4a1754316849b0d150a9e26c847f08f6118c084852b054e2074081810500de01d443f84ed163e11f48aa847f08f6174c2bf858309a610340f645d3852a102c2e9487f8a5616240a49376903b11fc23d8821103a0cc436f83250d960e74280873b14f5208619e86d10e2e2b2458f8aa4903b0e9426c82952e4e051c2e984ed0b124dda2e9c14702ba53ec10b881b112e1114221802b0b564c94ba544ed9e2e58141518f1a854f136414a8d111a1a3c7c27995212b1a13bc79282a70556456427694d91e3113b66868d110afe4dbc0a3815d1e4e53ec19f858f103610cc462968f031d118e2768ecd0a4e3c640ac84631d71149ea6c84f39146225c9d18eb889db127404384d90a4e13b42c494d92d46228a276c4f3093a021c14a84ed0c6222dc456886d103a228c44a94fb2a42110c0a384ef0b5e14a62bf8f1689e713cca9088a3112e132c00284448a4f136429285270a5213b62768f171d96056475b84638afe118c9d444ed857e0a5403385af0886225440c88a129f65634a5a9521028e02f438985d309de20842bf8f1b1a0a340c68082a7055622d48ac84e50dc629ec9a0873481d7131423681e70922124c23f847b01d6529c1dc8f011e223a74787887f0a4a14ac78684ed1d8d21fea538e9d009e1274043944105463c4a276c1591d6615fc9d1846389de225445095208773529c07140eb898a11b40f38491092611fc23d829501d643048618ee9216a00e40429703112a206445083b91ed653eca90814709de15fc85f85250ab20c3c7e8813529790ee69f190bf0a4a5abc15b90c481d7131423681e70922124c07583b929664c7c0a38463007213b47fc8ff71f620974b86970289db588cb30825d209d118e76396611d650ee61dc8cfd19fe3c047888f0f0d66118c081810509ca3acca8884e11e262d5c167962088c7118c0218f111e1e16bc3598cff19fa01ec02c805709ca3acc27093a316ae227416a82cf0b0a2fdc9b1924d1e29118e7888f0f0b5e1acc2e4950f1db10ee643f82dd84ba588c59040eb898a11b40f384910926120423e847b052a01c403b807903d2492c1d28463057a53cc06195112d1a13b40a380eb17d20b72075ced91e023c4474e919b246a53ea061c32b0466065401480eb018606340c38145079a0ee412642dd83f20a5443f82dd01663e3a231c4c500f20e9403b8071249611b40f384910926) (ReplayFast.packedGroup 6 0x60c0bc811d0a52158491e93bd2d811586272881f03e6189c2e494eb1f8a2f2c1318bb705621364aea8560903f1394240847b103e193419b90b304a20ad426c92e10b921584a758bb68ac354cc7e28bcb2e96316c2b08c608c9b1b3415e94f32a220be417d86cb0ef20f7a294c08101d205fc082810322d2010c8ce807f00b214a4326881f881a1b343ce4529807214a42e98251011e2e4c05995d28c9b1364139818302fe19342b08c1a8c9b2e9c0468af28ac31eb43da8bf88a5314a426c808d15bd0e2e272877d071602048b48105030619345318043233a1582326c10502061c64206879f0f3a1b64a88438b83d20e2c38c840d23f21e7436c91592046207c126805728020a4a1c5cb1d0efa22d40819023071615862b0864c916b2c7445a90230efa19342b08b5f044e298e1498b8709b22e32326d7490c9922d658e877d071622d42b09748871707a4ad28615044e1a6c149838a916b1df4071864d0ac2207e38c840d23f21e7412686d92d1a0a4a326c0e30072174c0478d9f0c63099412c90d68ba700e44088899266d0dce0e180c3097616542cc81e70922124c23f83730ba5158611483dd17e10dce27284d91836193416f856106e656945da8c1d038a30642fd8f231dda1ad478f437385be13641288067044e08bc149823f070a2f6c1b98ef31e3a3af416d84f52c322fac60a8ed102f64894091437389b20dcc35a86af05b63c646888d0d1d723c945f596192a2206040a98ecc86e702f47568eef1dd63b4c40f803d2c321d842db88732d7a18c41b9464d80ce02045a28103020a060c0bc80e905b22fac5918c15017a0d2c1f694e9104a47ac4478c210f6a10722e9c1c3018612ec2ca859903ce124424984e50c9a136460d8a03171a0b4c2e9464d9bae2ed410f92df030602022e9cead0ac23bbc77593a90c9a126429295b08ac33b9c78586b51e0d14a65c68b950a122e3a0e1c0c30b2a16642c381e70922124c0e18f011e223c547868761093214942948ee90d6a15842728eb309c2286c5d0854b28aa194446388992659158624980c30b32070c78a84911e2214a477486b50b2a3c4478a876109ca3acc56e84e118ce09cc3be45298926030c2cc81c31e2a12ec0f384910ac214a46eb4561a94e3a747888f0119fe33f414a8f0f054e16bc3588f13185a0aac60285c88a53124c0e180c30b2a12442cc826b15b9070e24883b90ac2030c2ca85870922070c88c8ff90a4a0b76270813529be4cc20e1c2dd14c6158401c80c3097616542cc858703ce1244249847b0a524c7c02a975102b62fa40bc817b0086020414981e9047e0adc2e98a65116a0f7c5c481c3045e0f940428933154d070e0f481c3179245f431048b585f20d6492445298a522c8409a9331116a20542c28a8094c7158401c80c30b2a16642c38491024a05d4047931f102a161453185d3150222d216ec561018616542cc849105ba449c88c94c10a4a439c5648175027e4c7ca764ac9892215845bf8ff885bb158406184bb0b32161c23f82dd0102005c0bf8179023a4c7c56480b31f2a3d243b09676959313941878fd1026a2aa216ec561018616542cc85870926174c16e80b3159252cc0a28bed0d6a2abc8508fac97db367cba0905297d34c7c02a960295933e547c694c11ef10b762e98ac905b92f761ba91f90d360af25bfc1352e9d2b262b08039018612ec2cc8491092611ec98f80552ea2056c15b817502f205ec03e86610086299497285c907ca2e42540c4750a4a4d3c88e48b5811e204c8cf854d0a9e1d8452c45d38ac2030c2ca85990b0e14a686390bf0a4a1d842948fd08ac3030c25d8491090209441dc85d304ba098c1328d7f1afa41a42b090a88ba709446d98db12186096412a90e7211e15860ca824d00864a7c1ba92f900fa01fc0f491588a5304d48d19330857304e446b40eb84da0bba061c0c301d613140f3849105721584071881d0072120414a8d49112a226c44f881922ae228445d919f102e14a42e988b501663d3c097808f04a209547a78f61025e14ac0ca824d06da4c3479d494384b25cda45acf7108e6432a2e9c0391a92225445d889b233e14a444f88171142206414a88b5011e250c23985d304b23dc24a1d0cb01663e622e9c8a1103211fc23e847b052a11cc0ac8f7f027e174a45ac135200211cc79d481da17602cc7c445618572030c01c80eb03ce12449f194b3263e158488490450b124a9a2b0d3e3028e00e46a48895113622ec8cf852916fd0ae606180eb03ce1584a59931f103a056c02a93e3014a00e46a488951136227c45d919f102e14a445a808f04ba098c6c18d81057241aa45ad3e3025e04d47d9481d814a00e426c955d112a227c8ab8817103a208609781351f5d158606180eb03ce1584052803909b2557444a889f22ae205c40e81351f9e02cc799481d8902023c128825d04c60994853906729ca0654813824d0a560db49868fce8ba72c7c2bf8583030e103440e4561818600e407584c508da124c240847f08fa11ec14a84d91a92227444a889f1206206445088170ac22c7c23985d304ba023c0928943025e208466b8cb52c423d32410c49303ce131423680eb0186352444f8817007211f423f848109b22274481856108f62c7c14a88951142206423985d304ba023c09781252c4620840ac8f2a90432c7c3cb857f030e)) (q (ReplayFast.packedGroup 6 0x203440888130b6a16dc2d681471056467c2bf80d301b215442778393068e1d7c45888009b2b435c31882631b3e5cf4839490591d224126b3c3592bc12ece0f48bb29a230be41ac833e9a0310349cc441f87e6478a20dc3d5038256f218cc41f0632106a66bc7650ec22c7266ac6eb244e5082649c7b10f6a2dd2541c22919262a0c6064b87963a53e45c38ee4996b18f433846098c1222a264bcc97193307ec1018fc4992f39840fe8e3c84531e0c1144c6f869a51fa14ec26b0539311e13d8da6885309fc2144c2583e659e2611d66b2cd90e9e1f483a6921324246234931a96224c260ec4a32291303e0a196f09817124c8ae4c038dee300a2b8c3f50ae130160ca92a497fb11b4b7d438b8c860e2a5fdc2832a892fbe1a995e881db03b4a044bed893e4c6247fc49f11fd2f7624d944097b71d442474bcb827a4a3a5e4c4a5172b124c5334b1d963a42bc5e48f7f172a02d47314b9597923dfc58e90af172a124c5ed4b9597ba11a486e8bcb21ea2f247bf8bed112a22845ca958d1b3e248487d4b95a1ce2f247bf8b1d215e163c5ed9701172a3f8a5f6d3a31fc52f768738bcb21ea13142cc8d9f2b4a136439184e518392f2e873846d0a82564c8ae8d9f014243ec3c2858d179612fc25290dd09ea308a5e5cb1d215e2f247bf846d179602040bf953517b702cc77e4bcb88da564c050852521ce136458e90af17923dfc2a08d9f0b1a089c83d803f01663bf4977812529792f266cb8d9517922f2c7319289263e11b40e1815f02b645e4972817901012f2e87384d9163a42bc019962711361e0405b8efd250e3f8c81d80c12dbd2f262558b1d215e439c5e58e6317920284a2585952cfe12fc05b84931df92f265e58e632c4e225445096b721ba44ec0a38155179240ea5e5d4b3263e40ec0a38bc9acc23f8a5c7c49920392c768738bc91cc600cc58e9627113e202c5e58efd2ac641ec7f180fb26363dfc0258b8f00d6080487a4bcba636038a58ecb1d1cc62f26a5380e30ff23bf258ed0dd009a019c58e80e31dfa124cab18b8f20f643d423793bf22ba43ea58ed0e72c4e225445090dd179202845e584931dfa2c7487a964b287a43ea5e5d0dd179202842ca9522979335ac8734bb591462e9e44b9626900b00c44024ba189ea30925cad6cf20752e4e2e884ef0f1e4dbc2599346971f124c6d190dd009a2b248738fe3014213d49e280fb171b229c46085892b152c7658e80b11efd2c7658e846721ce43742558d971b2a4ecc87d9627112a2284b5b9655014213bc5bfc59502c2130c590c47f0afd2c766cb8d95098a161c2ca93b32e76439c05090fb1b3e589c292849f112a573445d959521b92b7623384c495931654ba24a81896e499c15d939088d7089c2354849888e23242a743b98c5a50ac8b340a181423dec255884907722a0472f80b71df24a1c7ef9037154f4a0cb674a8181423dec98f8147296640dcb308fde814321241dc80b3016a3be472f95352e0204947ef9037007a030454088a327465b3cb30889b0b0e027405087812a82436ca2690e2950353747ef4a6788da1302532c69b0fee4b32531c62d29c521261dc84931df202dc72f81c3251221221dcc3b9215514a625484c287730ee477c852921de4fcc09e938e8a530ee477c8fdf09c214a47bd80872ac641dc2499429112a09bc8bf809725d604f48789037094618b49904529877248cc77c43b98772529c72f802d0956438c05284d92c4e43bc44d889f0922464c8cf88170b0e14a42a9808f0eb6094487f45618db61b1c27343b99fbe299401a81351ef6438c26d83b921b615842349163285e5cec83b90ef1b3e098c3b0858f2c62023a1dccf7b21c602c472f804f09b6299409a8a631a920ee4b1190f1113612448c98251233e161c6ef946e94cb3dec25290db009e12a487890e314c74ea491b8754909302cc7bd481d86da4cba326c4ab274e190c15b801f0042123c056811924dd174e23394e68ac302c472f453d830e062c1b081068a53022c72f812f206e02c405b91cb2c2e42aa1c5c26d10910dce2d7862d11de225c456853d0edd079e01e909c838712441b983b909ca0dcc0e180c3097616542cc81e70922124c23d838b29664c7c02a975102b6051c0ba817902f6504404084d917d62b7c60d864d011a0b6c38b95a52dde4b921c5c4e5090211fc23e847b071614a42b085d306560d9c28184d90c99174e81181e909ca174c19a8057057a01f433e80430466299453184d91039298e30a87390d361b143ce481d870a20745338c1d14c6144411f8c152a2e504483f4a6583d20af401c84d91836299c2228895113e228440b8a65049a2e348fc8bdd05a630842e88615296a30743d68f7494cb19f41c28251047e023c0928a63277a45f430a873907be1a6c36291c894c7307453185110f3a305436b84fc94c7307460d8c2117b61eb435145d383d2139428185d307fe0af4a7995110d96596439c864d983a299c2888c148ba707a432690230ba522d645a8a6317fa1f046374a638f4e1ed45fd48b598ce2fdc3d58c688ba7174c0f4824d2d0a0dd48a78bdc8ba7049401c82510ba6023a326c185081619322b0c1e9020604140bf818302f201b4039864d080a047c2b0881f84e64af22b0c405216608f401480c70d921b5c3bc831507bd14a6272847f0102005c081810502fe) (q (ReplayFast.packedGroup 6 0x104407b8301075e2f0c01e84e117ae035a5e1cead1d2202d46f1807f1ece3acc5e18b50875f00e45ec8fcd02720eba7e6c0c301663cc25ecc0bf01ee138409a8bd8814f017c0534bc586b60c4c36182f907fa060c0bb817d154209ac95b823f039a07046b486c7032a041c97c81f70b4624842a085e297870b641648bc11786144c5e24f6788ae1402772c0b51bed39362d78fd495430ff41ad83130d8a1b0ca438709032a0be455080252e9a041a550c17702fa0d6c18983fd0d8635a43629487023a2a840834d778ed204dc2708af0972302d46fa4a7d95562acc2a18aa88ae321cc2b84931ac3a4f249e2483f805e136cb6f450fa93e1192061c0c3215103be329960e818703bc05085250186393401984d90b1252f4092850f20ca20fc7b381a1219d20fe0618e4d01de0284b13889511425adc85384a500c244ec8b68147204a59847e6450f9f9a030c72680ef0142589c44a88a12d6e429c2528525006613642c494bd024a04d4b6780fb1dca409445f928f250e13bc00a8f6708be012c233850f215903be0778fcc8c4b4ee4a6540efa152030c07790a721ae3b947268595094e03ec26e93a91b222254058902511423d9ca65964109de595415b90b08a1f08042d9806b26261122077d53d215213740618e4d01f63d9c025802f088a227c40580b100d63b946cb8467215a080485940c381de530c07784a70b2a11a426180c3214d03be85480ef107e3d9c7e68b911b3e02842878ee51aee35d42c6901d010204149f090b10f0a52cc98f9289204a05c40bc95d50c4920fe8548b911b3e03bc050858d1f9a407404080f72752225445094d9214e016c25294232d2503be0508d771aea24c402182270446084c80e8a7d028e03bc924968d1ece055c812973b0942367c85590a700b612947e6845f0b1613bc41f4a7da03a24c411390ad00864c7c7b38b911b3e42ac853805b094a29f403e8fcd08be42a426d91d32a6542ae6cf90ad21562c743be8761215256943918c4097234074b9d49319aee35d47e68b91045e086c49890e32a3e3d9a871d0a70a1e3b9480e906521562c745c38a68926340742878ee5094a24c48784b91a03a438c0f481eb251255f47b38b91214d438e856901d1f9a41941198327020a408c2d990e31ece52cc98f9025028e4d72871d065215a16cc80e850f1dca026c5c890a712622c74499915f04a20af49b54b91a0ca42b42d9850f21560a4c5c385c91721143e2878f6727c64a1c050902521521624b678fcc8a1f42a40208bcb204a3f34060803d09c254d409293a303ce5b3c44a889b030222843c0954101a6429c2879520a15742ac87150f1a85e2c72877c6ab0e463252875c58f0ec259ca873c7612519438e8af90b0a1bb1384a5e50cf81623b92855d0cf08da42aa867d0cf275a3b92867d0cf215942aea1784c5094e161c05085250a82367c85487852155433e02793011146225c86750dba9ba228a86bd0d71592028286bce4d1f9a4e8c44a88a12d6e42a2863c63d04ee4cbc0ca86750cee170c2de94690e9e4a5c3708535091d24c60508525010a016c2348fcd09c204d441d906522c2010c85689310b5e5c0c7b38933112a12849af886ca03b11a480e50b3a4fe4192061c46d215a42a424984bb1dca352444a88a10902129c9f180c31ece5634a5a93cb2161407685390a9014213d424c90b3092612ec77285890a4a136480e8039117e52f40a380f7024a061a859c0a1214e11b486b88a3218e42ca86bc0a12152231444b90cf1dca54d4092961ca19f352485450c7814242a48678ee51b76431a867c4a9098654d4b8081811f9a401c81250c7a152536493c8f66a16742a485390ad27d642c277fc63724ce0ab477f94ef015a1a843ea8670a15f1cd48d786f90ce142ae25090a189ea572ca6c509d8956464a83dc2a32c2941de0e08d66a0e71b9c2fd8728a08b09d495f8481012929f6ad2805b094a117c2d1807d14fa1b2484f91408ea31d443cc483b8b6e20ea81dc03902724f7281bc4910ced40ce0f482bca01746ec14c48f7807223dc8d250078256079a3c9c7930816160a7f1d13b0152017428141b58dd65084a0d891c835b18f41254007836a001c0d64fdf8eae4de27edd4d9270a466a7d7c43d08dd3e2636d86d50a713dfe7d088f29ef71364a9d85529eeb1264a134f618d8a1b542e64efd8dd201a428b920c9df317dc2f78b409cc752341764e5f8bee2db25b8c43d1cbd2da65b48e6316d617c45b84e638bfe17e46424b698c0217d42fd8b689cbf12942474ddf8c2a48b222dd2250052116c079850292771a0c3c5c78b0d76241c49d4db98b265d122d6c5ad1fb529de350869b03e6179a41fd4d3107e43e252bca7514ae180453b4db7a70a11226d3c0c10252034a6c8c0c1007a049c8ec955c8b5b36442d690ce9b2f124cac94d9581825134b674d8f81825b3c027849d289916b62d68d8f025604dc81981411b3d363e6c793a29b231654ba285ad9de636442d690ce9b234e8c09a8d8f9136467c2709353218d2de624885288b5b3bcc2d6892f8b2a423241dc26325d92006272951c8c634c34a6296cc8b6b008c09145ad892216b48198d952c4516b624890d70b2a04d42408d911b1e14ac2d6863104c6367c839881f06da4c3441d8899274516b6060852b09c204d401a847f08f64cc49768b79125e) (ReplayFast.packedGroup 6 0x2c9c5f083f302160e643a2923b018621dc167891f173a57eca128be6840b151c04cc35b032601b4199843b0f4605f405395fd01320814162875b071e2bbc54986e52bf2248c4838aed05b2030c35e8aa90caa5094575438f86b6064c036833302fa060c162875b040a026421d87a3014e24d42a1875b06b62bf457d8a950b220b6449180c3120e0e5ca128af90caa1af2162c20501320d6c0c9806d066605f40bb81830876029cafe82c516221f5c5768b0f15a22a3457d8b130dd2156c39342c5840a0264036817d0306486c0ef95fd15e22c5454f8aff126a144c16c9591033a16a2102c35b01a31bfc18940998bda56fc616817d030657f490d8c2f040a0b1454f80738a862a4a036c0d10bda56fc068878d02fa17645ec8193013217b41ad8233238e01cc036807903720e3a1d7c97100510e3e4b58028858b17fc583854315d508165778543162902665ec809902fa034410285ed1556064c053835b058a0c4436385e50bce141c8d642c597b205f406882050bda0d6c18986c70bce041c02185a2839f1a0c166878a81a3486cafe80a7039e2a442008bd902fa0d6c1629425030615c40688acf15162c245758b0515f2156c49a872681a315c40c1817d17b22a4420081cf014e57f421380d115ae0e3c54783af15f9109e37386f315dd0e3e58c892d15e103462b8878d013205f4afe8183058a09445ec8a9108022aac0e78193014e0d6c07b830106261b8c21380d1071e236449e8b19125b2b3457f8727162903468298f151ffa030401a80d1266115c61ad8a91066e0be437f924d0e710b1604c817d17b22a442008aab039e064c05382c50ae2060cafe8aa90de60e5c2a18ad516322b343938a8516291c9e28987af0e4d15c65428a8915662ad45518ab10f4a15c449695ff155d2a260d69553170d0b160be8bd91556064c0538a8905892a16aa995bc858b030c1ad8a8515760b145564a8982fa2f6455580a706b62dcc542d5532c7524d637486ef1629164630095f881331644555835b2bc21c14a3e80990efe1d2c949459197b22a442008aab039e064c05395fd126a060c0be8591277a236449e8b150a262bfa49ed3bd0a862c0455c8afd0f4a16b41668afa91b32ba455b8af115e61ea42d682cd15d916460be81832bfa2a245658a8515d22bc457987a90ab6571449e88d90b212a260be818315124ef458b8b1516322af457f8acd0f5e027c88e96411f292c5e9de854316022ae457e809f0f4a49dc7ca4a8f8f761ea458b4a89951e150c5444acd95fe2a3c2ad8b18872f2b341cb8afe926b0be4548833724991e365488401014e30ac246817d023d1c9e39389350f1930be57e8af90bfe2a52615caab014e4964ac84bc391c22f0a5f3cbe70a8a151c62f4be798a6152463c4bd99522100455580a7024a56440d08125178a046c08f8023091a093a5b4c0c3027204c47604b0d96a615245b3447b88f611fc2c14ad3a59e0282548c35b15212aae1ad83ff152335a43618312950f2c3478b45d986b62f621cbc39715550ebe3d28b00871f2b2c569851315990736311846e837b23a42ec419386b6041c1c7835b06261b2406387090dfe1b0c581817d2436564454881cd057e57f417c806700f201d403784230326456417081bd03be47547b38a8700510e3e1c7817d16d10e3e1ad83130e121bfc36286c90d86486cac88a91014e0be40c1842302ee05f421c821125421e745f3914104a20ebc1c78f1d2c4640125f3c11b27765642548c12516d2029c0c1817715222f165e281351f592f16615975295230494548811e96d34dccac84b2983c256b41a986e92a5d2c3673e80b11f2d2c2e7f081351df52aa65548acb072e2bc2581c18309892a6638b87190fcd18a62e08628871f0e3c54c87bf0f4e2c0254ccb150f8a2bfa0e6c5ed2b7e0732283c5e10c6e12bc0e786a0840b08142838a990bea2a6a283c6011615081654e8b0f0bee2c320e7c719080635a20e6c17702fa0d6c189835b020e564436481cd16d22f9c61782e9039e2c0ca758aa1178a077c0ce82bf2bfa019c0c18f67186a0d4c300820518b631cc5948c77109e47842834c3596aa15145b04b039606180454b4bc58e362f12617cb69185d2f9e5b48be7185f30bc6168aa0985f0ffc38d81f31ad130b61ad870906252f9eac880a702fa554c0e69591039e0a0c5828c89039a029c5f3921b191a0e6458e86b10872367a5b4d591014e2da20e6d591014e07345b4c2e305ca06e412348e191c230dc2fd8c3495ef16ac5b48af6985730ac09b81311d5130ae0998fac839b029cac881cd17af1204602419386b60be418981070d8645640c990f2839b05f40bb84230b565644053835b15421c6c6b481f3032607d417481cd17ae120c2428029023e2f6618986c9018d2f5e0c184c2978b108c6b44bc3985e30ac2fa8c2c95af2b3456987af15ad2dce5838acf072e2ab25b4c5ff0bf6268a57bc9a5149617f451e4aa196d22dcc6448e5f190d029e0539590952312146e84a8792de25844b6897712ea1bbc284920c8ab302d477545578162394a1d7c3af0aae2bd42ae8b008aaf156c2ac8af6875f2a245438557152107de02f951a814f05f40bb835b07fa06541b683130d861b146b4948703422a8412881c1039a09ac11f8bc508fe047400e81f7017e05dc053835b06261bfc36481832bfa)))) (q (q (ReplayFast.packedGroup 6 0x1c61bf82310dbe1b2c27188d90dba0cbc234846d0bce299c2e58071159225aa038c6cb064a11b439d86dd065e11a42f394a70db20bf417f80e30eaa12446988aa100ee01c4ac4867523ce19c24b5c4a71a2a341c67e8ced1a1a13642d994150c6e124450b85690d3523661bf8231294e1b74365832f065a0c9436f833109c62b2449796ed014a2a8cb2c8ce5038655dc66f8a670b965d2c5df809f2cc119be6248c4f0caa312a1bfc8d912d608c41bf8dcb294e0cbc19683250662345469b8da91b8219bcb389271114635c4b758dda92d708c41bf8dcb294e25ac2368a6711b234dc6d48dc10cde35c46e788a3112e4e0a4b5c23106fe372ca538aa922ba070c4b54aa99a6e36a46e08db51a96013c09a893094cf08c4b28821f00865a424b5d15d090212a426286dd0db20cb434f86a10f3a1f74176837f045a52ec91648d9958608c2337d4d91b69090e291852b0a4a354c17d82ff048514165618d14848f0a84b9142318462357c1238cb900864d4436c86cb065a0c9436f83311af219bc2cc85950b5a1e7439c8d810a0a35f427184f509b2312c62887ad189919be1238cb90462357c02186cb064a1b7c19884c52e4211b439d8d7d0a02138c53d806f22a9091e1188d5f048e5c7c6c342478cde34ec00a824719e204d41188d5f2c464e8c132935f112a02c40618d272de65c64a258d4f2dc23602337c24719e2192403382311abe1b7c198866f11b2119c6bc8d7d0a02013405896271a4e225425588a1278a2dfc6c048d98c921b6436586df2e7635f427185ad0ef213643b08c1e8cdf0cbc19282392d210f2e30b84c0848f25ac118c231079611a42528247285e361a123c2310796594c678824704a2299a1e5c8d9065e1b742f5819d0d960c941e58d85046619ba1e5c3cb095608c412382512c5e2e546c38cf114cf16dc4998d3a87972364197832d057a091c55688d90462094417e82fb2dd2093c1e5848714cd2a8e23694c291b32364678824704a2588c69d48d98462067436e86cb065e0c94b29967b0b9a12a45ca8d8504662aa2337c5cb15450f7611483dd182508c655588d91b0a0cb43378d79094a08c41bf952726ae1174ad48da3155b0bf417d8481049d19be6be8cb9155a08c62538d7d15560cbc0ce83250462091c36e86cb0dbe0be426c84e3179e2d140d38c190b9a19bc2604aab91b2361465c86cb064a1b7c19884671af235f4280804d1556186439c8599155e4f146c084a7073a136455884c32e8a12446788d87107616dc5f34ab1809a4f146c084a70fa637442be4aaf976a35f2555c3310dbe23646c284670a0235e45558cb9009a35f4b13889511424f142ca8d80955b35ac6c04aab9afa0c94198839d020e29ea46cc19d0dba1b2c2f685cb0b662362554c73b0bce2a8246cd7170bda0cbc0ce832504620cb417d82f916762cd446c8d87092218f4b4a86711aea0e1c5a0843b0fc61f8455085290da52366197819d064a08c4b8b8b6b1552030c3528cb9048e5c6413c88d895530be459a819d2a312a8e39d8aa0953f12a49b24a958b662caa123d4cf048d2a462cc85ac848f361c54882fb05fa093424096850956091c6c5819d0dba1b2c2db85cd175e1a9c94285ac95230bec17e824d09025a14255826304c233c406181410986353c69d85872d9d2a3e0bd80a8951b01148224a8b9516098c1328d60951733b41308cf6951302946834a85aac635b253ec03905cd25ae93f8d5e91b302c4678455b828652da289c6cb064a1ce21e5cd851b16361cb108d7887930f640c7437191120c62123d6b92d0906fe34f879a82ef576c8c9406d80da559a039cde9026a385a036c4e505f20d6c03683b5079205dc210824723de06fc0e8855b030610b421883c72b3a29f41e5807312d623642d685130b1e2a140468ead09b60dc462c87230e4e17047764a8595d22bd42848afc91b316ac07b83011fa23ba409a88d880e701b41e482470306571c1e5807294fb1c74a9292f90052489495084d292d701b41e3818307920f2c1678512824f40ac0938fd2927b11b42e4493588fa19dc2e6492d88061e7246cc03d265a1384830478d8ea6463a3c5cf191cfe02dc86547279de61d8477745d982563b022c8c135107515c61318a68848f060c12384c48ab71bfc036835b08621ce22a3c1a51f891516ba5906e848f05dc03683c707920ed4ab3807900ea494c123811f02361234a56424780da10841e383b506b60be418a86c30d9245640638571033207c4123451394fa15142898bac8a8b15242a38b9c80e715142ad854700e515165ad8b670a8a2a7a2b8c1992b1209322adcb0d1529144e2a28ba48a0f0524b694427894233221cbc33b2cdd0e3e6f48eed04023b4a1b8cc570a8e31aa109c4d909c23ec20c9c12f02563af2068c58f0b123c72053d5b31d65026602f80a880db0d6c03680992b22084c0834099a4360d6c06880a7013215240c9420587e60dc20c9c35b032601b4199843b0f46060c0ef820519022d9c1a9835b2b220c4c0ce870918f217fcafd892310aa082c162c067020d081604c8545014f02641ad819300da0ccc21d87a303be029cafe820518d62f945ad8353058a0e545d2942518be17fcafd892310aa319c16c8207033a5642162c0c305b2319a102c35b032601b419981832bfa026421d87a302ee029c1028b5318ae) (q (ReplayFast.packedGroup 6 0x1aea60fd3ff08c9029e0538b7d826a2df20a7c10b029d304e1a395e68197033c065894892e325844b281a712e1303e1ab83c7087507ce34d81f30d41302e142957497cf169c2f3844100512f961f581e10696500a5f0c6370d352f6604496dc979f013407d806a979b02cc86a4bbf8b16141a5dacbb50b6602cc8684bb5816641ba5d7c25104912eb605990ca974b1214a9f4b9d826a384a542c1e915092e562d78d22970f12142614b8583fa4f3a5c0c27324e52dfe252846728d52df60978fb096e7033c18340e581ca103c8a74b678cce19ac2474b5b8eea09eca374b418692335259dc7a713f52cd644d919f113a161409b87690aa211d432e4b2b8a4a1d849fa4b1983320abc9b543138e0a0c4a58bc0c10a5613849d188951136455c3c0919f29452c5619983270471212633b86750eb616ac42445778aee551a43cc6e72a51053e1f9923b029e21164228878962704fc6234b118a4a127ca2a4b0d8786575a580c637092242ba463c4e10a9a230c463886d113218ac9c5932c955314945544aff80322c047de849315fe38f4b8096cf20292c062c4858f16012bfe7de84932c4e226c3c0883f202a2ace09e92f2907f030441f42898ec25b44873401985123bdc00c8b06851358242498289125e02823bfd62918bd0a260928fdd00322c74ab190750b6e4cb444d919f21ce367c21c813d200e40d200cc49115fe3bdc93882891fba462472e95f1005e006c09293f1003243a425486370a52123c2c38ab280332bfc77b82892be204947ee80a1161a3de4043801909c2503429288c30efd006657f8ef7051257c48c48019092218ac33b813d28d12c3657f8ef72312005414495f1095642740ba80a89557368c5554aff95fe2ad47bc4aff961a00e4248809b0162397423490d915fe43a47ee85290b0e4fc405081352afd2c36586915f21d12c36248918515fe461c86c4aff9ef22bfc83a8b09809e4efc3aa4b019b3e36e40504aff96022bfc72e4b07814a2c72580d56301623bda57fc21f04d6482257ec25701852beea34867695f31d141024837a63a20dc9964af58c8e0dec40f4af1894e14bc2474aad892216fc556867695df1344ab7459d8dda1672576c49123152baeb5b93c926a52b5e03285e108c12b463b4962709b25a9a235c04308d52b3e29293630ec2162ca2988f2959b11b46054acb91f64bd2561c7692e692af639193c711392aee8bf93589573137407d80312752587c44d889f03461e0440580d3156f002c0354ab5a76e0a849634ab38a464372558c4a9092242748c282ad27563bfa557c039025e14aca5e4aad8ee21b82555c2831cd12aa6043907c95170bc41f6916514f11cde1b187369513102c9b44a8588165a2a53cc6f1073e0c1253ac3d7240529ce37f95c086bb1bfc1ae831481e703cca81406d81ce01b2533c8e310c9298628a80dd28ed295e37a81a72a56082a4b5c3c5286923663a8921d0ced1dfe2a8854d0eb6161c0bb46d388ea162426c854a8cdf19f43d186ab0f0a487461f4513894a531a282c50500b2015cb64450580fa01fc10d915889d31634ae6437f88721d0a0f3c07103ce14141bf8ccd2cf6327a1bfc23103ce01c4365832f065a0c9436f833105f2144c607810709d20dfc5428db11a8a2c7426e80fb06062982289c5050462079cb228d0c8a0b08c4b2281e700e208c4197832d064a0cc417d8ccd1b62351407d84dd2752038c6c8889b1aae467c9588135299a36f20f3c23103ce01c42898cad064a0cbc198832d0a0a331cab182372e961b7436586490b9a1b7c39d8107198613a4a758aa109ba3d9c52b8c490a223172289c071065e08c40f39563064a141411b974b0dba1b2c32485cd0dbe0cc408384e90a2635046d684dd01f629ca289c6cb064a1cec5508ac30da5141611881e70926368c19880710dba1b2c32495630b9a0c9436f810709d2124cab18ac9181e0cc436f85010c921b64365832d2cb21dfc282866f0a26166421c89212741144e36583250e7258a462f8c6b0b6e14446b245058c921b6436596590efe29cc53a865514f1079e282864900e208c436e86cb065e0cb41928331014a327c28985c51a0e469c2d7889d0b0a2364672896b085a5c14092813f03ce55da4b5c2f903aa33dc4b58ac32e4634541718bcd0edd25ae17d82f917022ebc5be86b1070e346c21c8b8491b3341c36586490dba17140388c9f04620cbc192823719da56bc1008a8b1655144e11880a50a0a0be446c82fd0a2523660388231014a327c01985050c921b7436585ab0b9a111c1108cb1113a0bbc67b85850872346c561876319a63452282c2310dba1b2c324850504d61732282c25100e208c446c80a5193e341c01982e70a092366118826b04620294289cced0b6e144c233973b11b1144e0388231014a327c0198cfd088e225445086cb065e0cb419286df066233e428096b71a065bb449785952aee138c23f80890a561364b578c530a26163c9b78d1a91b3192436c86cb0ef2346c3b08c308a2708c40528d1485fb08840ea407180e219f411894a70dba1b2c46c85130b961b4cabe96450ff225ac17e974b0d4a32142ea80a519f125ae5448dc88a27236411896450a2523669eb82308a271b2c118846d045a5cb426285990a250dfeb22823080e323641bf8231294e129c038942f0982124c17ec0e31a19) (ReplayFast.packedGroup 6 0x5264291956f0a6a1854053802b0eb619ce26c95508c2b19ac00d8519097219b4333848f0a46161c01588488bb31464021801b002a1704333866b0972123c203846508dd14662628599039614642de85c10cce19ac8af945116e2178c8578b488b8f07cc8fd869a8a3319acac985188ac32bc425394992add14662628587008601142e0866b0cda1d6c2d585191d6e3c5c29284e12a9e4cb228cc4c1092e12ac543841b0a4a021409a88c68a2b386c6fd958d1c491436799964b1e79139e7818f1b2b1a3a7a267d4c9265913363f08736883738840588f3888331d547b743db81664b421e8c0b325b9074635b81d085870ccc2f387f683a31dc4333866d0396080c59681d10b7a17040ce866b0e02533c1ed83d116860b0c20c8b33081a106a1edc385166e006c54d83db16860eec39b8b3d16ea579442f8873099a2ddc201841b883651b2266c7470f5e08145b1817b1635106e00d87190f361e3498343db965a104416183db1666101420c879b0d2a51b429791e488332ddc39a8c92880f1c743a68aee87af172c14185c4877f0ad4321824f04920dd414943a7805e43721d1d669269d0e861b28a84873704d42ec41cf87f2073a1c4c0cd18250dc69158b7286b30654139959e863f1b94a38872b063e48421a8d20b041d015e02b9698869f54e4457431d899e138a18ac35306922ce2189c40107fe02b2188c0dd07da21aa105c3510416517c60141c9868e032437883ab121904561828a67228903fe08a8bf1160603fa08ac6fb18661bfc5e886f9188a10441a181c914f2069c08a41c983922c9437c8c450dfe2f441cf834310c2222461f87c128fd099e3e082d7082d0726a6a80ff8dfe2f4437e8c210df231143648a6d03921e8c13380ff17e1099e0e486fd18421be462287e5062103fe1a380cd073e520c43388610ffe22241838c6f063a309c59280ff04d2145461441c994da07245f886ff17a21bf461086f9188a520c43387ff0d920c1c6138267164a09a4188c54318510c1e28580df28ed09a60788e4484cf1bfc5e886fd18421be4622948310c222241cf8c6f0f8230fa0e4c6ff17a229b437e8c21019a1bec61986f9188a1cf42f681c904ce30bc592426797a2308453680cd1826219c3ff8a61185206042a48ae683930d1c1c283a907262e645ef83fd186208fc5a78bbb03c201a452b41c78d925a7208ac115169d06e6183886106e104566248bf114220c445cc838918860d3c1338c290f9209a45e8811515ce063c0c583a10632222c48f947b184254040e481b9038e30cc373872b0e5214342f8841d184e30e45b28163244909a63e4834f0dd60e6c18c888b10c6247c8a1947b0e5630cc610850d0e0e133208ac38918862fc41338c290f920c445cc811528fa31143f595c7074630cc6cf865b077e0e9c5ef41158712310c5f8826718521f241a7831117323124536818d0a321fbc08a83191b3e222c1eb891f2bea311208ac3a3022a3112133c38918860c445cc8c4917e209a4619826702fe05d45368b25062a0e141cd83a317a231141ac8312862b0fb41a784151116218c8a18bd106b20c54a398c4507ae0c4a18ac51718421c2c2734267862a2fc41c48c4306222e646248ae70742023420c83a1033a223442c8266862b0e246218311173231245f8840717a20c543858705184231143de83a30632222c48f94f714da15246254315880e2f441ac8314880f09a46198bf10712310c1888b9918920e6c8a1886111121062134cbf10712310c1a783111732312420384191116218c48f95c717a21bac134817f14da48bc610870709ce29ac395426997e20e246218c4906222e6420384191116247cae38bd10c2a1bac1a78863060e106c446885915ce02340678c210e0e09a42b085c684d3192413446158bda29aca10441d86ca039cb4f8106883706740e495e517a110665358318880f0e8c20d8c4487130c446248bf1071210645cc8407188a0e8c1b3865b083a3084b9c91cf0f4617b418c8c3f111a179648386bc883b2e642038c450cb616ac1d18c3f0ce61f0458e83191116222443188f90bca57dc5e88bdf0a920efc573440786ce1f7c8be43899ae630a208ac38907422f7c5738115080e25aa20dc38507362f440e48d6688334744619431198922fc461f841d188613141b383110f461f048be8c448623106462283110632222c431841b2b7e2f4461a85e58de20d0ca418c4c86230d9c1c2839f06222f4220dc61b186619543768615187223a44428901228a2eec0ce841b06320e141cf95bd17a1106e44488f9047e2f7c1c695fe8833106c91e87df17a229b42d691f523fe0d1c16f8615186610645dd8c39111623a4480441d987e31245f8834f0f8e131420e8c3708322f4444586eb123e41cc3948c330bda17d40e287010cda4cac61c441d97e230fc3e3834f0e3e31143f486e50b5a0b7c5dd83eb083a30b44458c3310c6247c0e287290bda17d461c85a103d617948fd84af286e171c383870918422f441cf8c4e8833107420c8c2a989f53dc626cb7314da312e0bf8ae698932fc416d8c3e986f0f5483b441987d210641c28387071a2f4483b8c44883b0b2c1f5841c986b473c6104c3186be0b9421d4c2f82f61312273c511099b139c2668c2686231bfc0e08310985b0d3c20e921720e530ae5ef823f177524163408901120a))) (q (ReplayFast.packedGroup 6 0x1f0e59d89fe8ae71f2c3e087c3146504862448025024215cc08e44e38e0610fc2714c2989120094a504c278882344a204c409049d1f2e3e58a36960710fc21e8b0297e311040d181a513ba28fc38485cc97bf239435388f48dfb1bf42714bd188822f423e5c7cb14992f4637d85cc9777292c52787a514992ede2ca91f8973311f4241818109852436013801b0e0224325c3c48b004e0eea43cc0690a2221e25bac48b09062dce1ff911496cb27a43dc89ea936319544d84b6388fa006c04945738ae647e25a7c48b004e0932152c47d0036008421e818300f60a9257bca3b0cb62932446caf711192d0e2208027003617242e2830d03a52a3e0108483151d0f1e2458027078e2cf61da824c96731eb451e431b93b2276c3d689de841f1ef42034209841e0c6c10449ab9356068c0d289d4966f1ef430c8a0a87ab0f541e0824c966726ec16d89c2965b10ec1ddc3bb079e0932592c9a30f5a577c4d24b1b8916009cb5f843b07fa093a58bc32923792c0e2b684fc95df29142fd8a3895cf122c2208483087a0b0a536c1c5046517de2fb8a6d14952b6e2f785f313452b5638c8749252d29e61a18a78950f1bec2e54a85948a1eb45244a6d8bf2268a52cc9c3138a1ee44e34a35891611f433b82e10f7b29645268a4b0f7a27ea3ddc7bb146a28dc3dc8a328f8b25dc4b987b912e91eee3dd8a4d0f8a29423ddc7bf0f76292a535c9b913661eb44da4a6194c21ed43e38a5294cf1eb44e447ab8f561ed43e08a548f57293c3d58a4c94c328043d689fc94b329644ff87b913f929663e387c114a1295e52b87b90f8225d40c089fc94af25dc52881810f8e27fa502d2290ce125ae23e8483098117de2fa85f7134925460f585ea921b1c140ec488d9476267c3008a3c90b311f400d8095079a024a0d5c01103551cae16f869e8a2b0d4c1a84407ae42139428a843f087a165427e84071ce25c5473d96c31d05101e21e859510b210fc27e84e5111a05d40bc872b080e284c502894f00d226748db8a1f0a223c5409a8ffc911b0084241843d0152223478580b11f1522360108483015210fc21e84fd111a46647ca488d89b2284c27a8f1d01623e7242cc4e50a2a006c9478bcb2abe05fc0ba81811b3e10f42038a0510b2253c4c289f108de01a41f68a1d133a0b6c8db861d143e30b450b48858c5a5d2c97848599c4e38e43f5c1290fd5207605b85ac8a2b1454272881c8a2b5c8428a847d00363c540498bcb03023ff4424d00720a5207621f843d2e42165427e8515003620749478f0b1e3a101cb61481d887e10f4b90859509fa006c01084d902fe284c03e807b129e46dc2888a1e8fd700f458b473780360084ad045158e6e11f401084830a2a02a40ba84c28a2b11f424184c30e6e145409f801b0042161c0bf807d00f611b43f585ad01663e547a984d9155d1fae071821f050e555a28ac0390e6e049400d80210906367cb90817f02ea01f403d80a908da14543be87eb043e555c128808f10222264aae973714b11456245847d0fd6038c33886770b56094428a47eb9b3e16b405989431f291cde395808b091211f424180252e4224bc260846d0326139439b8179023a1e3609a8fb88e6f10fc21e84fd0882006c010807b236e48b439b8a590ee228a428589588ee3142428b89508e6f022c50e8a1f143202342fa8bb68e571394203896c8e1702cc2d646eda3c657bc60946e795b60e1c1cf8ad48cd704cc46b45b58c7a0de413d85b5049918561bc827b295d0e062e086151d9655c41c04615a65e0db42e08eb70b5620da2b0c13f0a33056495043818b823adc2d585611d9614641c0932e8bb318dc6ee4561903a20da28cc5c11a12341cab785c3252e16ac75b8efb0b7a543431e85191e2e12445784519826e138429284cf0eb640da17fc491050619da0e8c49103a1031617f80c52add1456976840789b229620e5c5150cda199ca6781cb0eea005433584a516e2101c232871b218d14562e08519008611ba286cdf709cf02d477843d381623cc20e8c5992a45072e022802b0b821d6c0e881cb1a0e342475b8f2309c21a542b08f168397072c0e88043003600ac2e086670cd619b43ad85ab1c423a24223813509c2226c34a919f1cfa129c9ed41cb83a2006c01585c10cce19ac33685ab0396111c44d80b70162467c20c84ab27b613641e941cb8396170409a8869196202dc7ea41d1808600ac335875b0b56176430a81d109ce111c44a889b1142467c26185290956129428a86e7026a02c428646e781624a347c3964b1f35145628a8135251a3824735958d1d01139e335908c83a31764022801b0cce19ac33685ab299e07442538561091e5b2c6738533028e4d7467541d18bb219ac5c38615008a006c01586670cd61d6c2d5848f1baa2dc425581d1088e225444d88a1233e4a3427341d18c2a0114015875b03a23ad4292858b0ce63aca0e8c6150086072c022802b0cda1d6c27081370d2a37c405081d12b5e3baa34ac5250b16554230ac04500561d6c30a8d1b1a3a3af427085611e3a1494aa885891e29158600d86670cd6158230ac5d90cd6423404285d9008600ac335866d0eb616ac2238895113622848cf86151c4e3a0c09a84e10a4a4b5ca3246158162130c29484ab094a3ea4b258f8a8bb319b433586670a32533c2ec871b0b0e011400d84b9091e) (q (ReplayFast.packedGroup 6 0x58fc38481810dc247944bb873f13d60e54102817b131d0a6e24584411ec224d4a4d86e30e0e28ac39685091441075e0ce8bf0829f271c07c8a55029e50744f583f105e6037c4ff84030f361b143cf89a703c2101c0e683530e1e1c7c15f84410f7629341748bc70ada0f5c4c78a2b013e038414d8681148e183c50741cd8916009c0e681d7029e03e452a941d049d075e49f81cd934e28fc2ff871f057e110421e81d70f4657ec4918907039a077c0f18a470bd6452c33e8a4d0fd21ae41708657136d073651f89a70e3e17fc0eb87a32bf6248c42a8353057e110421e95ad041a069403389b7141e0b843f4914b0399075e51f89a70882009c00d843d01be03e44ff8a5505c2452c31189b703ae151a1b1c03b06c5185609b92fc86cb18f430a40e586ca0392320c43f15e116e614395b68aef2fa426245738f6a1a5a16bc03505ad152601c8446899b0da48eb44c9803242a21fec6f909990fde268857687d712bc56b43d38806477a064c75b01910ed613d936c875b12bc90f4399807a587a1b1c25f1a8d0d0601a96fe860f417c97042d784ca3492152c257109906c601f81b0841f094ca85414f8192037c4ff80f914aa0afc241847d09825c845818a2b134e122c4e3869f03c2053c309860f14a228fc43c81c98306256a0a7c0c901be27fc1529720822b110421e8dde81fb069c52040f59356267c4cb81a91325032e52789a9149229044ef8655068a069c08a40c981be101c06580c913ea1efc4fd40c981f2037c0658a0101922c0c4f980f50dfa27c40bf894d0dde101c9de89cd068e0c1c41888610eca48ba07ac0cb01be032437e89f10a9225a2065c0c901f20d8cb9086fd030203f407a9089019503d637e80f9144615244bc40cb88420e140c080250dfa060c0bd83630e2e008458180f5067e077c0e4814f277a032a0a7c6fd277a053a0e4c48b004e0edca68941c829f26044a589cb13c2259c4f180dd0a160722065c0cb12ca15244e840cb85e6083c0658549129e2614509834701ba304c1f9814e841f0bcc4b6895f128a25bc1f9834701ba0e240a7c71522c903f60c080250036060c23e8093091205ec08e8a8f0e2e00845e28a7312f225944b6894508061f6c581914d019a0afc07a896703ce4e941c98e1907a63aba064c40705ae083c06487bb080e1ee40c189568193101c064820f057e079c16b87b901fa1eec1a0814f01ba262a1a0c025004203dc211843303be2eec38c833f160603d20a7c2d706aa0324107842d080e1ee438780fd0f762eec4c58181024245343e289e702160bcc3a2839907e61ff207ec17b0f75032620387bd080e032407e81810f8903f63dd84068193101c16b80f9029e1eec387817b03060c4411f8183024a006c1a0817b151e11f404983ad137225744ef808d01923a4407e8990875b11f449791f881fb26e44ae83ad011a0d5406e80fc86830ff41ab83b5087503f64ae847d0036049404989df0192304c7568867016a1ffc07e4311824a0094244811d0916009c12483fd076e303c21d8c31229a0d044d489df132225744e481e105920bc406e809f07ee402a0a7c40705ae1ee44f384070916009c5a7824f07fe303c3dd840705ae1ee407c817b03060c441f5814f12ad0fae0bd898a829f0e643a2843f01ba053c2aa892d0a921b142758a1c86230e644ef899112ba03241f986ec85af03e406f848b004e27f4529840305ae0d5c1888c0f167a10ea188c0df13fa101c18480df13fa10b407c8a53080e25d45b187bb02f62a3c090898d229a27a408583991e8a3b0c04f8b07146a2962184c1810f750b5e4ed80df13fa03e452984070f7605ec0c08183131a25d44ac83ab068e0324af3885f10e62be45db89e881f3101c3c180f91776082e3d687a714a103e6203802700360b5c18886fd04164ef418489dd0dee1cf464185ed01f2283a184c40706221bf410586ef0f4e0b5c013801b0e7a320c2f68a0b01f346dc30981d901f1082e51087a7143903e63c1848309161a6c20380f9147e29344ee89a7148e0d140d3867f11ea424447384dd10c20c2207cc7830906122c34d87110f4e1d044ec8a3b1346290c1788345034e166c0f180f92a4a289c264880310be237418287630b7103e64ec834505e21c444ab80cd1806082c7e48fc110be1e1c07c886a86230c443d387a914650c4652687b3146d0b5e06f87c3080d037e3e580df05ae283c30c873685af037c2038a3f149a1bf451086f3141e1cdc8db85ed0c26269c9de8a4706960b5c0f189dd0b36069c103945b17be213a06fc4070ae60c443e586fd01be101c3e08441087a1eac50e8a3b1606452c3778a0b144e290c8db871509922b6c2cd89a3277a276417881a714f2217c432880311c61d742dc40df880e1f042088441087e10f48ff86fb0c1a582c3d58a1d1346255c5218b0323ca1bbc1a5871303c6289c4f380df05e60fa41c6886b10be48bc4ec8b3723f90c463e5840706220fac3d584070f822f1c50584830e6e184c32043eb8ae6101a188c4070ae61f2c20387c1088210fc3d589c313162c0c1f58a270e2a03845458a3b23fe1bec4d1960b23ca0d2c0f082c712ae279c179838d062247b2545c4070f82282c8db89a3277a0d2c0f089d9034e2a2a37ec43f0df92cee2458027175d1cde39b8fae8f97101c20887bc8197032c4e880c9129d) (ReplayFast.packedGroup 6 0x291c5268a3f0bde122c23e867103d2053c01084830462363486a90d30c2216dc11f907113d608940e089dd141e187c52881a514aa103481992490151069610583f50e8e5bd4a10410b8916120c08586a10dde03e43d181cf0536186c245847d039e0a6c338848302161a84377814f0aba0b2c0d28a4f1492272427e8a40834b042c241848b0d421bbc0e7829b0aba0b2c23e867101f21e8c0a787410d2e0bcc5218a3b03ca1a1c0d2859b21aa24e42d781bc85e7053c241848b02161a8437781cf053611f4338855d05961a5c3a080f90f461a0c86a865505e617b41ae84c1239e56fc03c834c8d2f270c4e089bf0cfe1bfa2aec69701f1073e08580f90906122c35086ef029e11f43f487e70aba19c437b81cf149e29244e48a41059a13f634086fe839f1e8c27e8741039e290c51c82cd0d061bfe32a90d4839f079434381a5127223a40e78a4b292a28ea0e7c1a5127223a44808a3d0bea073a37bc0f90f46186e52689c7148e28fc16685ef12091576241848b02161a84377814f0aba29344e38a470c3629422aec10b0fce053c2ae46f3813e3dca2aec7a30de6272427ec48908fa006c21f8025087a10c42cb818102f613f40498963023a25f44de855d15a51bce241848b0d421bbc01080ab0de6290c5258a4f03ca1d0434383f9034a34d449c818302f6255c5a6898a8de71bbc16686f30d02186c7b9809f02f62632379c2cd14921a0c7b9809f02f6262230dc2cd08fa120c34085f508131bb4869429b8c360a6a085c10b004e122c20446ef888210f44a841eb83d60c7e30b85e685972ccc16582cd13f5042e1ca810a86235aa4127410b8216045617080de8217075c24180210156053c245847d0216294408a869f125e1e7a085c407138e293416687830e3e1c3c3dd8181030605ec52b8121131e0c4404f89eb02163d0a172c6f10dca276a11bc06708dd06fe202932e837311f400d817d01250696343949681bf037c06489fe81f3032407c8a54829f053c245847d088210f40d285ed245a0c7c0df823700ce087c37980790372291c5778a4512aa1ee437b41b98bda0afc245847d088217d42f78a5112b228f406485c90b961e8c33b86e30e0e1c241728a1f13b606e44fe42378bda08dc2fa8faf141906fe18f843d0882053c0d285ed245a0a6c0df821f06bb17b411b85ef1f5e281a11bcfaf141106fe245847d029e06942f6829b0ce20c7c01386ef037e053c0d285ed05360c7c245847d0ce21bbc00d8095087a110491686f30dfe57ac1b382bf05d607a411b94a701c63b7451f835d06991bbe2f6843d088248b437986ff2bd60afc17286ee8dff01e47d746ef86ba1bbc1a68a3e8ddf17bc2d785b312aa28644eb80cd1f8d0d3606487a312a6285c4fb89d50dde06e61a681b8863f10f4220814f034a17b4916848b08fa006c2418a43063e292c14d8671147616bc2d98a0b1f5e087ca53908701c6175476f92690e56025214dc48b08fa110410286fb038a0a6a18fca4d01921e8c21e8441029e06942f6922d1486122c23e85f1141628ec7d78067043e01e42e485cb12ae19dc383870906aa0b9450e89d9063e27ea0dcc39f019a06e237bc5c90b960d5433b87070e120b9450c89d713f20c7e28b839f063d1bce2f68a090bea17bc5068205140d06960a7848b004e069432cc2e5037f0b8c12441a588fa120c260814f034a187c3de9243080d06960a781a505c206fa308c611136e26c44d9461195ee196432b8a3e837f10f4220922d091611f4338848301be032452689ff147e291c17282e3136e271c34f86570d0244da0d2c14f091611f42208483087a06943d180df019203e44ff8a5505ca0b8c2018677037e48b42e2869f0d8a1e6a0dfc48b090608843088f61037d06960a786f30dee07140d246f7a3a2122c23e86770b92309c0ce821f1f5e283c50689af139e0ea490346f3829e11f424186ed8c3a130235dc67d0d711a5e3f297208a8f01a44a943e986960fa221ac91f10a62fbc10681e314890fa61f4838d04cd0fc64cb839f13350ef623e8483087a374a0a7c14f072b0324170c5992e4108162208a86834b09c42e4414f934e081451f8395034a053c7e285fd1499053e0d28205147e053c52889a7034e56fc4ee41a5872a081451f89a7091611f400d802109060b844db80950cf2069452686571dbe45d407142e1872a081451f814f14a21c5c4d3848b0912110421f82e1034e277417c86ff2b7a4ef437083bd0eb21f64b9042e18bda0e541028a3f029e29444d382bf12d6184c52381e305c22774ade93bd085e0ef43d189ff13d60fa48fb42e1857e0d141eb884f10a2214c47288df11161bd415f8441087e184c5268a471202451447a89c70d4e19fc170840714aa27fc39791e511b627aa1ebc5ed040e078c5238613141d0e56102801b26490bce1fc893a840b053c528848b08fa110437d820507ae0a6e33b85c4840b11f40a78a51039b120c30c84c0829f269c15f8353039a053c3d18205138e078452682ed05d218042178435284a2774984892310aa241c1068067141e3ebc3078a470d021aea102c14f0e3e081417087f10b32053a102d443029d075e3ee9720829f07344d383530e3e0afc220843f087a101c06f80f903ce27fc52a8719029e0b848a587bb149a28d44db8a470c02078c0eb95ad109e215c43989270536)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70606785ab029e03d4085801b0042070406181cd08da01fa0e6c10b029e11f4013801b1c76074cacb82510409048609081cd05ca0eac4cb851513b507364d389dd14a21bac28a4121824a0e143d187630f7603e40908a4d072227720e0c0cb0382101c0e687c48383192407a85ed0196042c00d80210f460704105807b0466082442b892704ce2774a108a5084cf0b9428a89db12ea0e7c0be89fc84670d740be89608417042c013801b03a6094406785ab029e09d4102cde903b300e49ee41c1819e042c0a7801b004238ec49e807e819f053c0858027003607640e080cb01ea17b431185d1019e049410580c3091611f433881cd0f4641bc0a7843d20ce042c7dd87692746269c4ee8a51062a4b5c44a86eb06a22284aac41c1891611f4338814f0216070400d820b2a5a033c09e810b004e006c245847d0ce2053c0e0820b2a5a032c06781cd01ea188c220843d040a1fa48a58310840b053c10580c3091611f4338810b0382006ca96834b04ce395c0dc8233040a265c1818fd684cf053c10580c302160a6c133420b819e053c08581c1019603d431180270916110421e83cd0786037c10587e8819f053c08581c1019603d4311848b08fa19c42f6801b0126033ca9641c1804e006c0ec848b08fa19c41a640cf870a009c2458441087a033c61481c1134e277452881a7240e1e8c3de80f9076e082e8a5824e83830e14245847d0ce203243d1820b053619540e0420b804e006c0ec8eef20de40bc0978970819f0e14013801b0042009451d8a3f147a27541d787b91682033c2728a1681eb032c085814f091611f4013801b041619c444681d91f8a0f5c86885b7147628fc51e89d50f7203d4049897108120eac09a8b4081eb082c085814f019622341eb8027003607647e2848b08fa19c486885b7133e28f451f8a3b17de249c90080f507de0c7c4fb80c307d20f0c4f243ef87ae053c065810b04162234013801b03b23f14245847d0ce243442db80f5079a099c061420b84160f5e1ca83bd8216269c16c8a4c841b0b6416689948417032c0a7847d00360f5c049840904160fbc01c820d01ee0ef2105c3f10416032c1fa4409829e3bb41f8820b07eb0e5452843f1872a2932105c10b0c02082a1ebc0cb07ae042c1f883cd01be1fc40bf820c87e3122c23e867716850fbe20387c5026a3f521ebc0cb029e030c1708407019203e40e687bb149a27744bb812107230e448a68b64877b10f485c97210b26161c860969b21910d761f889a6861317dc4d08a430c022912106c10b0036008403d83bc839b101c18480de8197042c06581cd0df6006c010807f00f618645ae41cd88fa032c24184c10c323eba065c0cb070a042c0a7848b08fa009c00d867103b207341068293069b184407a906e841b053c0e6810b004e006c0ec848b08fa19c40658021041a01fc03d81b9063e0d2c837846d2e950d2e0a7810b0036122c23e8671004201ec0dc831f00fe0a6c2d9846d21a1083610681b902290a6e14d81a713b219544ee431f947e27541cf89f6841b0734085802700360764245847d0ce2053c106906f1c7608cc14d806912b619544ab420d819608342db82668537269c32a89a284cf1da451f420d82160734245847d0ce2053c72b820d0467151c4cf420d829e122c23e8671039a395c085820504170e544d3420580d2069c4a441cd8216032c1c2814f044a1f6c2ae40cb8216053c245847d0906073426082050ce2032c4d38a4d13ba28fc10582d9034e1512065c48b08fa073424184c1040a19c4b9085870e2e042c0a78441087e10f406487d90fca089411880c304660a6c37086e30e5e3ebc03382f30bc6032c106899f13422b6c32a90d0841b099c4fc89cd1df20832133c74101921e8c1a583ef04ce221c444893711f252143b5867f0caa28e2179c48b003600842418025087a07cc5f3869a8537122c244837b0eb1081630c8204846703243d189a313b2293c4fd83450de21d041f784171116222443188f9060a1dac0d3864917a228ea112c22513460b544fd422585b20b6c4cd420d844a1bc41a280c9147228bc0f187d90fca083406589f710a60fbc4458266844b069c32a906e8417042c4d38a4d13ba28fc16c83450dea069cb1e83d6839b042c013801b03b21bec23e8021090607342608faf16ba01ea0e6c10b004e006c0ec847d039906f691681bc839f26cc1d489d8838327649038a4a82170e5408541a5834a292c0dec1a5148617c451d41a595de17bc2fa8a3c8217042c245847d090629340d294f3039e0b6c4ff83ff03825c8458187dd037a1b6449791c88383042c241848b034a07a423e869b038213020e7c14f0462120c24581a529e6042c0f4847d2e4213040e087f70d362c0c17081bc8383110421e831e837b07a4010802501be0d7c0c1817b106906962418021029e042c220843d191e291c52681a50cfe2954206903301525c842cc8bc6834b042c220843d191e291c526814f08fa120c0d2829b14a217d420481a5149a042c0f4814f08fa120c16982db136e27fc0e2835f0dda08ca0d2ca4d021607a40a7848b08fa006c01084830ce2069416982db136e27fc11f835f244227ac054817312ee024c0de80f914aa1e8c351838507220a4c0e089dc837b120c01080a90e3206f435a81d7080d06f66ec9248834b042c220843d191e) (ReplayFast.packedGroup 6 0x1a6c03d874f038a1ed44ef8a2312ba26a44f680cd02fa01a41c3819d0346385c70c8f61050e26e20e2ca01139a27c44a689f91336033433f80691c4903f606487010126110411282db05a626b40e296868197024c4fd80c92e420b8420380fd14961ec452787d513160fb43a4810b13b20d0c0dc8a1d1606289c06580e1117a52242aa892723f21e7490089e7081a0e1c165841481fb042c4ec82e12e42024c06486fd247a28744ab80fd1476282c8db8225134607060d3817c81fb0324b90923d12ae0b8437e8a1d0df21c5c08589d90126110421f91ff044a268c0f3817d0dc2067407e866d1ec1042e17084072e42024c06482f90e0a2b5408589fb149e1ec405d8a4a8217032438282f915aa0b842039721012602ec53040f585a20b6c4d94093821611f400d8b99012603d40648489004a5c840bd811d09c62f144b641b989c603220dac0b31ca1060605b80b11ed5053e05a8ee8824302d47564115816e02c479740f5ae42060423e801b012603d40858025091205ec08e8bc512e503f64ec81a3136503d606495df024217b407a82d901925c840f380fd022a053c4ed81c902fb01a4601945f0411053e90d80c8822b032407a97210fc604842f6840706a61eb408a921b0fc6277c201946d0faa52742aa817c822b0324b9087e3080e1eb407a82d903ce04842f680fd029e1c042f687e303f2045420183d328da5274b6a8555036a060c3b841b58dd2522459485a9123626f419091e109ed053e3f184070f5a079c07e8ad5022b0454a44891d10c2300c0c1895c822b145c08a40fd8fc6101c220819d2bc6053c07e87010b9a2b54336831b034629aa0a7c19d0882276c0d381a3147a26d43809686824303d416c80c92e421f8c0f3840703f20ff407c8121033a578c0a7870101fa276c0d38a3c81fb0674af187e3080e0d4c3d680fd080651b43ea949d0aaa05f40d389872a2628920bec97f2a26274a07ec0fd0635053e0ce844115aa172c18d81a716722902090c0c901ea07e416c97210fc6079c1fe80f9080e04840a740f9888210fc184888d0e3603e438091f0829f03243f183fd03ce101c23e8fc5121a2b5452982f301f22a1433f90d323663c84547875482430b640fc86010dd21eb47e2890d15aa03e454281e31dfa16a408ac95d0a12549451640f9888210f417985e281eb122c23e8441090610f407a87a301f2045409082e30d3e0f2c916412196ea0d7c064848b004e2cb208ac7a301920f4c08a817d029e04820bec48b004e0eec5c1414f8f4604540a7871f01920f4c1af87a302fa29ac1e78b1a82fb0a5459d414f8916009c32c412194ce270a08ac48b004e1964064848b004e0eec37780c907a60d7c01084832d7e10ec05584012bbe292c5228a53138a263433f82cd0de5042e5c380c881f3032407c89a9080603d43d1946d08fa24ba07cc0f5164a032207ac0c9080e1f8cb9040dfa18616dc83440cf8b6616dc86840c981920452065ca4b0a12289a064c0c9078e03241ab814f05c248fc07c40c98216033c1de817d01920e4c06582d90592073c4f3823f1385032e08580cf077a05f406483930752268c4c98999047e0832064c10b019e05f41de80c90f4603d42f680cb01be508448e8861044a053c2209207033a048442c81b505b206e44a38389133a070458e829b26c2267a0e0c48b08fa10fc33885bf09d506d608580cf044a053c07a85ed077a032c06f812110b203243d1817d240e0674a10891d10c2110400d843f0042268c0fd81a7147606e403d8957197a32fc1c48a1d0e0e173437086490e7e06d2090c0c90f4605f4903819d024207044d182cf059226cc4e182930c9208fc0da874513cd070606487a3240e067416982d9041a264c1498649047e06d43a2899882fb265c16c89d8824310c406440df934a0b6452540cf81be067406780f50bda032c0858121134e268c4cb89a505ca1ee41a487291246249448387ff038207341c283ab072625844cc817d128e110435e86490b9a3d843839475133a51e44bd41cd8216269c064814f0862030a0e0c0f50bda042c0658121134a268c4d387b9132e0d241728729124e48041ae831913350486065812114a2032492180cb024203d40678a0d0c1e291452880c90f46276c1a28a4b0bda042c0a7848b00360084241843d03821f9c529869b0e8219fc85e81cd086a396449c807b0f12549486284f51451073603481c9830625620e0c0cb024229440eb80c88243032c07a80cf02425c842cc8406824317b43d187bd0f76032407c89dd141e2c0c375860f1456291c0f1818312b601a4288920c81bf033c07a85ed0196042c06f89a7149a27745288a0f0c1e291c0f195ad10a2215c430892728421ef43dd818314ae55b44ad40df819e03d4065810b038203243d180df01ea17b4065810b0242268c4d294210bca248a090c0c90f46032c17280df019e03d42f6810b087a0484a10892310aa241cad681df03c6072450586bb060d07262f6860f0d7a290a090c34501921e8c2f68a4b141a183c52281e3040e214442b886112160c1435c83a907261a044da89e9047e271206fc12105c2037a0e0c5ed132e27644ee89db17de273c491860f10aa275c0f195ac81bf032c08584070192037c3dd89a700d20722090c10b019603d42f681c102420e544d389dd14a20c5410486eb2c79)) (q (ReplayFast.packedGroup 6 0x65e2de81968abb16ec556454d95324aaa2a3c5550cdd151601f9506858f0b1c5f2430f861e4b0a1cbc02f179d0ce619c839682ff05fc040416f84ce05ba28ac8210a2914c636386d50ef51456758812b1d8910fe21f8eb089ab1d5c26a86e08a071d5478241d5a3fa46e40ea430b84460c2c215810506d513e6019803d0072378a0c9c19309f113f60aa811c89f31e34768447d88fa367a1a8cb0b06a204dc75b44f789a600a2275d0530fd63ff21c6c6e7157e2b1c1c68ac089c7103c0be44cf8072599224ac71d2cad076e0ca827703b5123e207840b0d41122e27c956e89131e3c2cb87ee8907300463f8c7b0f622ffa1cfc39f09061804b7c4483961e17f4582447d827204dc75e43dd84520f7454185730f72304222dc36d106d0f162d983c4888316cc0eb443f826e075a21ec13707cd10d6207946c8227044c00580a2884b051c957441d826e524a1e2c3c52659075e99688c903ad105e12c94c0882b1384267440983fa4c52203c13507d10fd61fa8f5704b23d52200c1372c390ff60ae847a83570c0c09981aa87eb097c12a80c287e3097c1e943ef85561e442128e6287db0aac21182ea87d3162c29283e789c200f4a5e4387870e37ca1ebc13911ae46849a94363ac720dec3ce85c6834b0c0c3358363034a20421e9c5b303b10f3e2708303035706ac06c43cd8fd6030a179c29105e50f2e29b933c85e7125413e82f3027a025a179c49505e50796116917301064bec82f8103020a456474781e4878f04dc2098765251a220c16442cb8c6e4e9c13d801f05950f168c8820e878703cc28143bd82c61e5a1ddc13f06c90ede0a383b3893213d42c490f8875f58e41d741ed86720ca402c80c703d90ebe7c485390d92172a1c3c38703fa379a1d5c20120dd0ea69f794d28743325c061439f95362a5c2fd8a9c872b1354063439189c253249d1438989b21384759438799320e3a11cc325065e08e480b437b866647ec3fb4371827238621afc26504ba030a1aec12f17390a762168195054240fc9c6829d1c660874243939086a7062c0c783a105d5068e0d185ea86a304d4434434d89b216bc221434b89de532a1a4c52b2d8d0b8e31d82e2832f18e40cb43458e4a1c8448743438c7a09ecab2432384f60282190d48d28850ab614394a4838b0ab40e293b2821b04340a38580863f573c061431b82aa2c4a18ac8ef118a1da496581372ce90c4609c949284130504104430f878a2c32184c6430546245a182c7eb200e10e42168d9e85ef10c42d642f58fd64082179c27d0c7a45ec57d42f1827a4aa2172d48b1c1d0b8e29881f485c3190caad40d5900e20a406a412381da048a16fcaff0185082610480a085a705047ab42d1896653d458f42cd8b0658dc2be42cb856e0922164c25306061d941d9424b86f6092a02bc2050a71006e00d80568537006c5b3427580361072133c01b26cd093e00d8a888467006c572406d803601b2079c01b01e5039e00d80e6844b006c22d4215803615a2106c01b2d01082e00d92948413006c8c1420780364552102c01b293107b600d81ec83ff006c9ed41f58036123a0dbc01b036d00a600d802883df0dd4159824a83d715e40be41e5a5f217720f1c8a3112e15220efcc592c2632020ebc4e10a99073e7ef824c839b00fc5c241c984f219320e2c71b0d39070620187d728d906f609c92e88373138456f41a98c7a093a0d3c2f505ee1fca0d2c82b0429036e26c830e81ab036c00280d48347006c0f781f50051067e5a491b129d505f600d92cd17b61e72085c525261503f60cf87f281f307fc19140f586f204fc066d649049d032e64c90c90406080483540c984c22bf204ac4e12761024e01c803d1d55009e7da8131163900968648f9701663c5a010d429237e197a00dc093019627ec0648027012a032c52580cd0bda0b84203809300360084012843d0f62293c56a8325065e079c5f382bf044a03d453681a4819b17b4220843d0d961c040de80f88197025401385ed05c2101c04980c9088210f435b8a6103ce2b5407c8701245a069204ac0270bda0b8423e84830e6e1302013c10b05c25c8404980c9019a009c4e689f7012a1bf491e89f1129a27bc8db82250382266a04ac0930216009c4e682f101960b8420397210192122c2418a6113fa1d243ea870f069206e44c189f113de2c0c4f980e1117a14242aa9489243a1e7448d83e7081a2b9c3fb886b1376185c0f0899a804f0334065810b05c2101cb9080c90f8e0b6c0f380fd0faa2b540dc86e30df2287c4ed8a3d131a0bc41a183ed141a2c0c514871501c205f40d18a45034e27140138095035226d411f82df13d20e1c1b880c307b225d2013c9db004e006c0ed823f13d20e1c16f848b103e030a04ac0c903ce2b5437c848300425c843ea80a92d561d5404a41a783ca1a049094095947a03243a482e108fa006c20682df0f3602544da918b0cae3b7a0d1c441087a07aa0bec0cb05c2101c3e380c92e42042c06680fd0faa0b6c0f38ad50df2263451e89db090600840548093088210f448689a5034e3f14311914b138a0bb404f8f5481fb0b6c17084070f6a5c8404980c914c229044ef86fd247a288c508895d236e07044d440cd8196042c17084072e42024c064848b0882006c21f8021090610f438080fd03ce2b5453087170dfa48f430691ff0dc2) (q (ReplayFast.packedGroup 6 0x379c01784db0c5a128c0438ed71eea3b6c2ca84a7088a135444a8ebf1142504ca6547bb9d56136c76f85ed0d4a13942e487ba8fd33b7c75584db0fd23f146eb8541154609447718edb20f2493c59547e98bda1ecc3c443bb84f60eea2a7c551282e153a04ed5b12851004e04380c129a6027400946038d561c8c30147e78166393a3f2c0b31cad1f4635587232b1a42dc3c2858d0fa11f6e34490c921a23f6c85c46898d121f6a3f1c0b31c2d1f760598e3a8d13098c34447dba5a642ea3e1c265011d1cc605a8fd08e1341a405a8e408d131a9401f888488c7088402191632a6e11b48b890fd098a01642c98307233a1cc4b0543f99be237cc33e88d903aa1f0c6fc4357a752378a036c2bf00e2087c021826b032a1c2494882ef05d21b3c1ab806d07fe4d2a14ccdf51bda3f6c6f841e1a33637d2091d41d024503e62d9803f0baa126c31686a50f1a0a6423193bf24c21a2442d83f903c2014407c436f86de451a3eccf051dae3c1c77a803f04c20b9a3c8cedd1e3e3ae43c88ede8fab1e247e241ab83f206aa3e5d53508da08b40bf84c48f930b545f540218d5200823e2c4a508ce45aa0d9c03d09ba03048ec8448802309841818011036504a607d84dd018204a43e28da68f8f37bc6f18ded1be21374a6c84f9270d1f169f789128f133b5c3c48eaa8f871aac98747bf97223bba3d4c7a91da51ef60fe85b30c16497c22444f789261294020805b08d25c0427b47bb8b5e316a3dbc49327011ece252846922c650bc1bf47b1a62601aa3d7c5b303fa23ac22444f3a4fe3f12153c2972b1a0a9c27947ab816a0a5c1538df48f5302d46f347a58f0a16b23cbd58d27d63a7a3c8d58d007e13746db42998f1a118c24d86a50baa18b434483f9277e013c02982988f1b16bc47e47898cde4ea23c3d66b19f50d4e21c94432e860d4a3b9c03f2706111426c8f0e8ee33c44b0e8f188ed75c3c8334763850a40e23aec26109c204dc19d47599e2e0d3478643c9a3360f242214217842e0bb237bc043032a0abc1ac824e8be7138426c8fc08a3b136428e44539e0a0d3478043c989b23b621bfcedd0b920dd61c4870e86431bdc77341ab84de510a06cc4db01b104ce216837f091204cc3b98b5c826704cc216837f0b2e0f220d2c26d06ea41ea099c4390f1e165c19040d98cd62044415880d1142205442581330606097c01b81a5035603642f984528ea33b14ae78f028e8f2cac86645cf8b9e4f949ca457d8a6607d222bc4570af91d1622b936e8c1b18349e9471b89661c6a39fc0fb1b211cf60598e088e6f174447f40658c7a007c032824d27ee4daa0edc277265e4774a0581db16321014688472fa27e510a396c6551d011cae6f290071bc51ca69db801f22e91c966f880a51cfd04b60968b9c8e432c1c6f5471d8eaa37ca38dc78f0d35133626687f085530aa4a484719a0ba16cc80f439989ba03ec1cc47119f86135480d470f89ca306214ec29d12511c269928d1325211c1678b8eb51db61c147864707a2ae34ca382c0fb100911e60a080c287370e6caf641898b2e0622086c52b010a18b423c883d2d5a23ec45185d517ba4f7c344800b09de1e0c0864679885a1a8a2dac78511fd121614383bb86f218f41dd8b13049a12141fb801f280d102e3ad83438c7a54c219bc63d265106b613881ac83335a5413d863d06860de412680230332066c15e9221066e0c9c20585b52e7e11fc3bb8fed0cf10cee3b485b728520cec44e847510e90ceea64942883db0cec0f644d3a2b206321beca6f06fa134a37fc7f52851044e296814902251bf612c825d16391bee2958ec88def49ec58e825d1de915162db85448deb577478846f38e463f52378cb5f277a46e48d794048ddf1c8c2d88c888ddb16c49b146ebaa222e02374c27317551b9eaa5932c8dc704d43b093310682204c23a8fa0882b16bc20a46c7a96a2e4ca904347a3ba06fcad441018a560304a69931d0aa2034c06c841f068e21dc4198100831305640c444f788be560c27b46bba5c61a3a35cc4d920111a8e0ac869d827e062a34bc5af03b11a1e01c8b9489e3190ca8a91ac868b14ac2929040829b00dc12a808e8297157c0a6814b09e20d12341c251118d1a06292843c8807100cb58467fa74619be9c2958c8cbf000449840118022035a32cc6a52ad118463218610804318b40104657a7f64ea232ac4d9270e536231dc7330c4d18e630a88c92745186e26c9429119217ea201c7f108061f9a30cc04f010e1264a6c810b27921b4a2fec6b30bf918462b4820a8c1b0ca415e43a9a8223f8a1c3cc99070d0dde1d4883e82af055c1bb811e8bfb16c4a8745fb8a4a16243b4854a8bef12dc10541a5826606922fac4e1166a4e8a064c0c9158517c641785508bdf0cbc9c8459b8bde166c75d45ef826a04ac76745eb8ea21e643a981f48bcb4c6c6f645e3918a25022eec74f24290d9613d863d06ca55e2003c3030cd6211c00345bda72e57540d643cb8946052484a95a301450d9609f83cb06c916a612f94c08907300424185a90f921edc64a45a98906300460687af1811047e09f811e8b3704bc7db45818c7a09dc33b4579987630fc3d28c3c8ae706fc81941eb890a07aa2b4c48514c90dc609a8370833f17b40cf44d581123d7a19cc2fb09a907568d781d4839f12340e7432f865e0ce2106c20d2e11) (ReplayFast.packedGroup 6 0x16cc01f84470caa225477388bb1b9611a4277973b0f4a157a1bac595094e0dd43b98aa30166136405a8de70042464c6fa477386ea00ec55181210f6213642538595232602c40b1c0731076395a090cde90242589c44d8781112a22842538595107e3b04a6584ef2a422b74773415d89ca2ef404f8b2702ba058c0ac92e5073602040b8c17115d11a2676987271dde136431694290b6e552a1bac03b0d120dd41bfc0b3046a1ea405a84d91be607f435685b316ae33445b5437581664fc426c837f0b92008476e87911e0e11a41ba437f9f8a0dfc3c4468980761a243b987b127e21f023f3d5cf1c551f060588e551cae098c53e4773871e3b4c6f4803f0ee6012c44f880b00d603ec09046898f824fc43f386890fd311a4a614689806e128c34490d11a92033c31682630fe91f9e25385950cfa3f1401c84d9088a225444f88a1102e563483384692b06564c2638fbb03862ebc99847c19dda3b4c3b9889511425634773837f88d2564c248837e8ea31d442ab87b10f821f660588e4e8f83162425184f50f825634b5b8e548f83149445188a7101e234c15c855f01861e0c3c285ad0b321dd4b8547b1816238ea3a8d4f10aae1d4405887e68ea3128c043810b0c5a486239bc4f50d5e31d2397c257159d1cae7758eef0e4e18b4588470589de1cda377d5cf205910962c785ac807700ec1c184248d7b5874a0f90948d471664b9d8699aad6464a2d8c251119d109601c848701c6109458485b10ea916e629286832b1d16c626c84910b6602c42a488951136227c8ab8781233e16c42dc85250b121a622dccfeb2702387a2d8c8170572136424881352c46533400980a10b724e042d88e308b73124482085b1876a503a281c135299910962488fc509b2557444a889b113e22848cf88172b1a140c7e18fbf2c3a4e0404684248a071364aae889b233e04d4058961d1c864e0484144b98ec21bbc2d895d91915121e9f880e2842f070c10b44858fde34043f8442581624cc470a43a7897237b218cc5890b3231da0abc6551e31035640d88a308e502f623794c280770e9c33e803b27e2055c26c84e501aa02f4252932723263adc78b858709f2141c2928ecb297a12141a840bd8922109405e843f063200c4205c40b0d290c666f186571bd902f62c484910c920afc3d185990872464c5f98c55090e1af42dc890b2402209c18c80bd0062140c32a8eb08a0703ec1818a712b222f4a212d50527e237c475a80312c4e03ec44d889f233e202c03581f904e256bca2180a11e3a1d9409b858f0aa5035627284d909224fc41d380d5094a464c2cc818d084a012c01882010a0603ec75e85b32c4a1aac55e450380d62e9c40344258cfa37e435587850bd631a20c6cdf10f623ad206ad3f10bda140c292858901aa063426d8eb11d7a13a46f1418daa0a06346f68eb11e1600c410080fb0e4601ac29088c110110636ac684f5114e22ac460880b0a361c8c6fc8ebd04020e5a06ac5890a4a12442cc84392326121c2dc80d509b63ac46f19377084a201206ac5890a4a54140c68ded1d623bd4018820101f604dc18180d500d50636ac684f526ee229c0a388c124460632281cdf10e0a3c0a0abc03b09224fc41d3938109b213940ab8ae10a063c5c25cc03f0ca9055e9c0867d024616240ab843f0d561e1462a8c1b18d212e42f5443f9e16195c75e41578b12149403382bf0f46166421c8bf3017a20944478319007e16cc32a843e82474b4c781403b874e0afc0f387510076136427287e902ae119c56e973b2986048c6fa8eb91e4e3c6401893550d2a060c60d87c117d5048e2c384d90946021c31686a32c4e2254091940d1e391a8e6f88df90a4a1d84a2a415782ae37d475c8f072c4e35ac44a889b1e3222843c08595094e595441f84ef29963b320abc4e509b20e9c25180870c5a055c39786a30fb21a9c3b08c67171216dc62d46a38c5a16543958ebd09aa1d747688d9f2cba1a8a397c2991bf21654395c6a70b1e31520abc62d09b2128c043867d0b3210e4395872f02ae3c0c2db8525069d055e7ba8eb50b6e0d3c26a875d0a463b240508157027e4e6c0c797290e66041a397c4390b325d0c253892f2a1211fcad3913f0e5e0bb43fe87ff1d8a401c75847ff8ffe2f6475447ff8c5a128c26a875d04da3b0a3fec159299603b4945472b9bc60a64395875d0d461c823f4c4a3010e3c7c75b8edd0c5a1d741a78efb09aa14942168ecb1e2e04fc7ff47d99e163dd478e41238d4e1d8460d91b51879020ea6581230b0500ee1d3806709b2139401d846d0a8208b455184c528a2020c00b817f030605e40818105267604748f58c1b15be2fac61087b5032500ee15f8f1f1d6e172476e803b0eba112c77d889d017a10b42c2882517ea34e444783188ea30e9c3a884d909ca1f646fa8eb90f63012c018820101f61ec4b1247d98bda17242d886a518b51d462f683a709b24b4c3a887bb88d20dfa3a8c5ed0946021c7838eb10fb218b42d884d5069e14943a84699881655421d3c7bb27e23b6c75583a71f8a4c9c32b8ed6874f3aac26d87bb27e23b6c2c48525092219f43f48de701f61ff476b84a5232613942cc83a7087a3b8c96c81251daa1aac63482870d311ff6ac687f389ea2e323f4d3810cfe3b5a3ddc7e91dbe3aac26d87bb1f8a1fcc233973b09ca3b8c3538c1a8fe7)))) (q (q (ReplayFast.packedGroup 6 0x942434453a9b2195c45184531fa90096059809b004a1e944518453912e5c0a02cc62d013600ec00d84a3010e19f48b180a500b2121c292940d115e225445294d908a5121e7818f170cde1d62242c14306df0a14af8430784fe10b42cc88cf19620a7c5d8407d88d2016c6e5957d0b460dbc03e406d813600ec33e806d00b3087c8b180430a8211b48b89537253e01648ce830687fb128c043862d0ed21ae21e7c5b728520984b5d43838efa0f3a0a9d0850ed23dfa041c59502b214cc09e81530a79006e564809b003602cc9f8809b00360ff41c184d90106557444a80b10946021c72b862d10da14ac70b96230fce0d7a1fec09b0036020c24384d92aba225405884a3010e395c72a862d14fa21b41af852b0fcd020e04d8ac901050f3eba5877e820304ac080415d826e0572094c03302510666ab8819886cb5a541b2402f805e511219dc26106750d3e02186f0822712840894337893213ea14ec52b0c6103b620980ec848f091c14e432f891a15a2194c4910c9d0c562488b5a859312a45f0429786520cba10ec49128dd07b6248915a839b1244988415d807a0f3a085c499021504362ae94da81db04dc16440bd8d5a0732041c01b016600ec33e81e7010613642ca84a708c611b42a084bf0b5a49ac0ae408380361fa4243859527e202f40768fd502421bbc04140ed817a00e4251808706e6043404188a30242573cac69026817b42ec868867f1fad020e061803906be0b9cb338fd4803700ec05e801b010603b42ca8b7f016a37d425386a9016a136414b84a31bc604846f281590a66573c2c18deb0f060c5456541218c5a128c26a40ed816a37b41ab8595052e225c06a892e8107006c04184d9016a03b46f295cf1bc637acb6b8df509220cda076c52b09f2378c0908445025637d444a8707265d020e2378595094e02d46f98ded28d61eaa00dc2970b2a129c00d846d097e070c26c84e51771006e3f4801b2dda07b200dc4a70b2a010c33e819503da056429994cb0106006cb6580ed2b4e00a402c924d09a507b626c8043057e19f410e84910c7a477432081bf03da0af210ec21d02420a9e78f82a71e0d048625180870c5a048210ececb054e3b12090c52b09aa22dc1a740bd8076079c10e80bd2e5e02f425181211bd2012c6f49627113e202c44d88c10f02227448180330b2a136477684ad07fa056429995cf29963ab42c180c309de03ec3c1806b0a3e17fc2fc86010bea1a3c9bd8eee87fb37a41ddcec1107e3ab2090c595095a19f409081590a665b2c2c183bb125e50745eb43e189b20d3c43685af112a589c38e43bb84d64f0a090d3f10b2a136427284f9088a048444d8df51d723b3418fc781107d048631684a3010e111444e88950b0a21b42958ecb0b5e1a943b7853b18a902f605e81210cfa1654497926b090208841358195262e0a7c9f28c052886596ca0e83fd067d08763f481e7007619f410e859508c611b42a08cf52b2616b426c815d8386163c0ae421d843a3bb4773958d1146225c9d48eac843b4fc403641bb816642e2086cfd71faa3f3c352810d0cb20c7c7d540e7843a06ec07343a7843a4a42073c0e7020d0dfe2cc8439090a233a1a9c59906a5020e0ac853301050dd60a48376813b128c043862d013906c631e940f04e2173a091c5d50c1100ee01d8375036202cc091837f0776136405a80211be237d499383a687770a5c2a080d109b200fc01083bb0a4a19541f08dcb2afa4c9c27785d11e4e1abc2da43e18a4a150467c8cfb1e0e3c2c357878507c23b141b28ef50eca1f3c2f1854a87c3141c75843bb8a8211b478e86af09ca306a1bfc29709463b6c2928589016a379c2a08ee325b21abc1bf8dcb0e0a55f21bfd0a11dad06c601d83750246079c0d8837f0f620eec2528467285e128c26c9219006e18b413185b70dfd0eee01b85570caa1f621bfc1230362128c2a085ad0b1e0dfc26c83e11b964c9c27784110a4a1e141dd855f1fae234409a88c52c3910467e9859121950f8601b83e10b5219540618d7b077642ec2088365204d10462c7812f0d790f8626c858f1b063524557889f2056205c15c80c307760d9486543bb806e098c92b437f8a8216b4236867d20d600e426c87850caa419c6e5891109ca30820d8c0871dd63b4c67a85250b1200fc26c86551dce12940d88de92c4e2254a5e9551281a1d6c315862d1dde12440fa86770ce209ec2dd85bf276a2da20d8c541264e16b477786a70d11048e1dd837f077602cc26c83e1007e008409185250b1219540a58f1f1b9a3c120a5c03f0946021c0fe86ad0b6606c4225834f0f5e1ef444a86330c6a1c4c2eb86851176052c2b14123807e136478b81230d5a55f42e887ae87c30a5c76d8fc50a4a162435687d51b9655f423484ef0ba25cec96c88fe87770f8420887510f621f042ab85250b12136401c867d01622abca5e8e2b02720eec0614411846a3bac1c78eed1da637a426c85890b66589c44e87fb082216649e885ac88232d846688b5287c31dcc3c4879109224e0426c80391a92227444a889b113e2354450919f102e1e9415c85250b121954b0e80c30a9642e4092812f0eb609ec813837907c2104421887d10b591e96864958d216d1e463c484d90b921f6c06784690e1d1e2626c803920d614942c494bd026a3eea3b9c4a31dd63bb476985250b12) (q (ReplayFast.packedGroup 6 0x536475b88a3112e0d322b9ceb10b1218e4b678ef505c23b1227bcead1dce195c77543bd8952016c234849509720fac9a884f7077a4562239c54107c10fe678393a30cae225478c881911421654239892e877b16545d283bc875b119c1fc8da32e7612041d6456d895237cc2d7834d113a22542c28aa90aae1c946fc8595298624bc3c7846f08fe120422b41e588da079222ec4a90bb6119c22e869b18e215d22b4c4d906750d661ac86ea8ac70d7c81d80c28abb124c54f455980e60a6a2abc7610d62197229ec4810959075e292858909b204d40eb82dd0ca2512229dc58716f1149e25284c288af115c34d43d9892218dc57683d90ce113ee254863706f60d8c146821c871b1c042d085ca85df183c8af42eb84f614c2155c38d1b3d015e02b81f484230bac17782ab042113de6e582252af90dee2e3837b28d90bfe25484910c6e0bfc1b1867089db12441a144d3803642f486686571fb112f600d8ebb1e36195c78444b988d24dc2078c47f0f1e164c9b7847b253603c499f44ad8b26121c26243f989520fe2243c4a90f1e164c48c869b08fe1d1222ac01b1fe2400c7ed8fc8887f0a8c3218e330b4e5842217c42f2d650ff67818b2b1e150fe623385db22ba4d5c240869b0ada2b721f0c4a90f1e164c48c847b098a11fc24081f326de11a434d80f109d90f5635884b886eb050471542a7892218f45b8424b894e15f205dc22105061704b8d8bfb092218a49c980bb097906ee136824a81cf4ed45b8409d8922503c14d834280e714d429b956f28b900ee2db8d38804b5d2c3b48f7a803706ec05881bb00361624292809b0116039c01d80250cfa026c04580b300b2385c03983e68037026c0dd808b01ce00ec012801b0cfa0a9c03e960701390166248805886a702cc06d40e7803600940dd809b011600ec04d863d09220484073960d0d4506ee0dd8589004a0d4c8e083d506ea4cbc1f08379016a3ab4b678ec087c30d4c01281bb0b1214948e083d506ea02d4756843d018506ee012835323820f540338375003606ea1eac02506a647041a98375004a006c04d867d07c214942c483d51bc6141c6f28de3033210f46f543d58136009424883750cfa0166021863d04ee47740ca80590ae6074c1ea867687c319f46f88eb500fa581c7818f1727524e143cb43839c2a141c7144375804a006c04d837500ce0d4c0a586a300ce039a14fc0fb1add039e248932f23ba0654a07829f0b020a140e58379196205bc073907e86eb009400d849106a6558c141814b02421a8c1fc4353804a026c179803a854f1cf4729428589224cbca0785dd0b01052e2488aaa82430a0c10f95af24a102760598fd31f3e1e9202cc63d04ee4cbc8ee819527f210143064025804a49fc04e8059004a136409085250b120a140a58033016a52f47eb813706ea2c740a0902e82970a9c2c4852509b2124c7238e570296368c74242a7854e02d46b590ba850b009409085890a4a027402c84e509b2124c00d867d050a12943e2962b0bd60d4c01994bd024a4bca1a9c5c91c8e3a1474685b30f0a3182142c5890a4a136415380331ad652f47f78125026e025c1428b1c854f388c32b8e6c8243027402c80250926006c73f9001016a589c865889b0f0220fc5599056813b016401284d90926128c043862d02421494a24940d013a22b40928895114606841a6962729b23f146d18e3e8243009493f805909b2006c09080b50042390a090c02509ca136400d82a702420d1625284930f8a58ac45983078b920e0a153c02500360a9c090cfd320d604843ae902b02820282153c01b00b200942498ab30c5a136425187110b6e50a404e889d113e14acb3183450b0a202c7d983971a721d740fc905b0ec6028202cc0250926006c33e80412a6a5c04aaf812500b22c740368113179213da089d61d11862284a6c85890a4a0f9c7f7406da0021fac82b4059aa6a049426c84a3010e18b4a2480a106760ff4295901b1f66558cb6b902a804b01b4059802500b201b490c806d0147026c071406d89b20164012809b0076006c25180871a1a37d478c804b006602d4b1385250b1252f477788952aa2049440c9157281a18ac1358195049209341a9829506da3c9c05181130eca051c76696db16390166012809b0076006c33e806d00b200e403e80d1975a195405990ba80fb010c235807c80b3009404d803b00363c6402c846b0a4e3c1a02cc06d004a3bbc00d809b0076010c33e807d054d009600d84a3010e18b4012805909b20c1c0689449281a2254059962700e50c1e012805909b218b400d84a3010e06ec2928589281a21bca2a889512061d6c3b087692c4e37e46f58de90b3210c422a8c1c837715646f840d18166155a02cc0250c5a026c01d808709b201641108cb101a21624a068b11112a1da4b13872081a3026c01d8059014a1364012801b0e4a589c44d919f1d6a088465880a12b565c74068405981360294012862d0076006c25180870cfa0f842928f170eb216bc352889d0b0a34e432e8f1d0ed20c1c05040258c5a026c01d801b010e010c02c84d9004a1504236846b044e43f494f916901d246742728b970b0e05fc0c181bb16221d84385843e8377139426c8087037602cc9f38fd283771cac3e48b44804b18b425180870cfa01f40128525281a22bc44a88a5069a53640dd8f04804b) (ReplayFast.packedGroup 6 0x634791858f0ec2314c9188c78831b06342c786b118ed06360198447113e202c771820100d603ec75e40d1875a01a4037803300ce3b742e484471136467c26c80d1046a0e3c775858916562a445b040d189b200cc223889b233e019c254818d1e2e03442cc81de831b136401984471136467c03384a9031a077c76d83d51e39077e2fd8b2b2c220a8c6cf85e104da58ca0c6c03300ce1664068818d1db5034626c844701a22252034c06f00d20eb403387bf1e3e343426c81e10b2a055c4978b1d090212b4793877d0dea163c3b281de83c3589c44d919f1182225445d84d91e321dc425085890a4a2aa436981250eb6049c7938d6f03af03ec75c41278b3210e43f695bb031501a61d6806f016a01bc093948b1dda469c2d784d9113a226c3fd87811182075c2d686b10e4635bc034860a83af24541dd41578b2a0b44216827f2a120842093c033010e522c7768eeb234e13642c485250942225443695510ed21c9c329864b0186166437440d18b12149455495510c9631da037c12700de034404d815703ad069e364935a82c7119c1f585db051e45bc310415780de049c05280d1016638ec26c8162824f01bc06884a91bea379c0938ded2a0a0a6424e81e10b2a225444d88a1233e52d422885d109de532c6f2864309b214ac38d83bd1bf1049e1d6806f01a237d46f38df30b92049c0728de8824f01bc0688df51bce1364a14889b233e15b423a83bd1bf210e418496b31be2186c39040e5846a17f2068c0d101ca049c04d80e3016600e425482c70b2a11cc1a7412781ca0344a47846909ca13642e4809b01c62ed460c40e5895203440728157214a12040e1869f0ba22a8c05980a50072006c09385b720d619543b54127814a152444a88a1296a049a0abd74b014a12a42a48895113622848cf80b302ae165423985ad06321274027845109de532c1ab81a721d640b20d3c263016602940d385ac86af43ac80943198166029483390b904c6069e3b081a682af5d2c2a480b3112a2284052815729b241ac26c841082af02cc052812681cb034405fd48f08d21724ba584e5017e3062068c0e51dbe00fc0688f0706322a8c0ab431981ca03447838edf06323bbc01f8f1f1dba07f499b8655113a3c643fd84731e4e1bd435b860a863334340f28f1f2706225445087b31e0e5364a5a8f190ba224bc24083a281cb03441ab80e508e62a8c76e83c9112a22843218319296a17441d143bd8ec24a8a1d1c4a907c224ba18ccf050d660e8a072c4a90632150423690a50902070c34f86a123f2301c93791692046039427284d91646027c5dc431981a20d5c76e85c90c860f0c1e48895114212a43598319077a52d449085d107c3070c34f43198d663c0c18c83a287873f147828fdb1e2d0ef644e88950ff62284a6c8edb08123c721d1ced71e16466c0fe8abc86af0344254835715463b742e483c9113a225444d85851142467c1d18f05248a3bb21d1c4d908e60e8c2d687270b1e59a42ab43a389525d1cb08877d2c52174464594b50d623c2a1abc0d103ce12a407081e51dba58441e4843f0ba2225445094b51dae3c0c30d8ef481c33b4c7738fdb1dd50346a4787ba80df01bc06880e10136075e07187e481c3034403781d7016603821a9c7610b1e0e8a070c5950c86029401c83531c9e4cdc070889b112e09441af919f24e61f9c14a90eb01aa24842d6435389b20294070955d06be226c3f3919f21d612b42d641d78166029472984a1010e075c70b40e1ac46385a068c06f01c212a4a458043032a0ef4068859508e602cc1a7c039217616b424e804f09b24cdc2c78895155e2284312902e81a3010c0ca83bd291600e406842c7a176195486540e181c201ba0d3c6b10d0d049e0438fcf01d242da070c4e5291602cc06d80e11546557444d919f0b2a522c1f0834f0b5a1d842c7855318ae04d437940e1808606541de83c309ca522c32180390952021c0f380db2aba225409385ed08da089c852905f22c214145b9848f182a2d140e1804917d62c8c38a80e11772069c1634127808606541de948b0c8612a41a985af0ac60b845c081270386148c10541278072049c9d48e4d088d049e44a889f22ae205c1ab84531fa6049c8159331261a09449a64357a04e3f3c9ec90b686a702940438fd5219203a625081d6817f02941a9406f832a02fc6fa8043077a3c1c26c806f08da43f455180e910023c62037c19500860ef426c8f07009e127432184a91d7213941fc8657052a3c6448b8595069e01ba09dc4d9010e149432a86191262042c43f94d909ea00143b487670ebe04ec31788a30996210445c40bf817e190c2548de306ae137444a88971142139422d8df309ee37b43e394b50b2a1744261869f052a035227bd48b1bd2328c64f86430952119cae185db24ca306c03187f70d6a0774a88863b1bf1116ea458de90c8616bc3598b351bd60b8440f845b1bc902fe0ca8043077a522c05f846d044e429487e8aa3098a070c27284d909ee060c59882d9183502fe0ca8043077a12a427284d90ae615d42ca83e1069e15f424e804f00de3adc9bf8ebc80df010c0ca803d2752225444d88a10f02114427794cb14f624245cb807900de00a405f971101a609cc5e2457d9e0a4dfc7854575a916190c27b8eb51e2e1d642d786b3166a0284170881f08b63b222b9c5730cae))) (q (ReplayFast.packedGroup 6 0xac00d80b3038302c472c40e98056006c03e81170056006c5e680b30056006c04390cd01d23f62078c01b0056026c2ca859901e205be8b180e3022f3c9478d8f291d7613647708da111922caa078c0e3008f37dc7928f1b1e5213640198298805700ac179804680d31c0c18e404780561244497802b22be00ac5bc802b00d2011c0788117024a12448528637095205ba08bc6370952124408b8491214a12a431b81c10ce2183c30841c1a8da10d418440f180561244254820b0a4603c457682770c6e19c43ad8b790b0e024a078c04700560bbc16440478056124431b8069008e033433880f128da0ccc57684a90fee179c298828d0eb62de42c381c10a46024a0e0c02b020f12a4248863703e903c60158069008e124431b80cd0ce22bb425482eb14ed024e26c9551007e024a066c4a9092218dc1b1837b0b01011e01580691602139425484910c6e4e0402380cd0ce251b419a8327020e03c409283d923e62a940b7c58703ea148c1a740f1805618dc023806909220334338946d066a4e041938107038210d40c240cd808e00ac248938101e201a458084e50c6e12a4a7985ab019a08743ad874928da10d40e08701066a0cb419387f7162a041c2ef838d0dc2072c0c2812514ea074c8cb84d114f6161c7bd40cd808e00ac248938100d22c0427284a90c6e0334092816f028a07d40be85230a6a0cd419384ff020e29ec2c3834e82df00ac0348047019a0a3409f83af0399045e5b9817c819b47e425484910c6e09dcb1c879d0416103c20680cd075d011e01584a90c6e176434d816f15da07cc102822509224e04023823d022d0896015816f04ee2bb2102c069055607cc8f9802b02de2bb42ec8491270203c458084e5095208141ff843b06560d8413b820b154a148c2c3834f06a211f439182c309ca13643d485b318b9081603482ab03e600ac0b78aed04a21d6c31b84a90d361764248938101e22c042728277008e08d411e8205044a480c11c823509062d442d6847d19320e7c74442398b0e09fa0f9c02b060e05be155802b0c6e12a434d8491270203c4a79866d071a072c11c90c7055600ac078809b0c6e12a4a79869b071a19b42489381039608e42ac81f30bb24cbc0ca82b502de52040e991c720fd0c2619a8327020e0612155c02b0c6e12a434d85d909224e0407880691602139410e867102520c2496d8047062e082c15a823f047a08942918117055610ec1b08a7b0b0e0d3c1a8847d0e4613645ac8bd517c631ac1c983a0869f136427c94bc85570f7423e82aa822f12a42488637022e11648af4309805609ec10e40f1805601a46e684ed06121d243ce83ed050603c2184c4a911e109fe272809b04fe0d4423e872309b22fe463687b518c909fe1cf8fc5158a0c2413f841a8613139426c8f2315b21ed4579430784f62bb2163c5b303fa2d5208bc14503ea045c01442c381620dc2036c4a90c6e0bfc1b18aed050e01b2034c069005504a6248858082270f74155406d8a6229dc161946c80d31244490402b80d22b24184806909262484183834f058e00ac58e806d022602d4094402b858e0d3c183809500d2050ca9a955f09262484183802b1d1a38d47118e7f02560fa2163c34f00d20c1c04a830909262f2cb808319163a01a42498921060e00ac089ce571d1a388c73f83c71c8d00ae05a802b088a226c460801500d2124c49083070b5a3f5c16380fb2b8635bc868406daa6a049424997010f6e044c036434f957601a2094ce5721963f5c094902e860f0c240348493124213941a7877d07060c1c5668ac909b258a463380b50d6a367c725861b1d050e0e034849312420d3c3be830909520c1c5668ac90986161c26c9629070600fc1ab955104c214940504383ac52136427282df0746049409e8ad10706390a1d1d28f1aee00ac7e586951f850c1e034849312420d3c272830909b20c1a1abc5b72d7a11d4aa8434f80d20c66249855a861349fc03442e989b617c441f41318a5604c4b7342d189b21494aa842998ec21a5209dc65702750a3e23a83bc84ff04d426d96312661084636486648267095c37640f1a39a4bea037c92f090216542628439042204cc03780f0842f1ac463e41d7843e0ba20dec2bf03ce1664490973b08720fbc0e19743042e24fc0818077057e079c2548599124210e49a083ef0902070c10b869f0b4e099a070c7f70a9903468d081bc80df14f4294406980de02c403780b500d212a4068859503ae09fc7698eef1dce466c44a889b09b2038213fc1d701a21654034806f00ce12a4262892f08de1204b1388951136225c450919f0422077c13f8f0683bf120424e81de84ff13647858ed70b1e1d841de855308ea14ac09283cf1d8a14641bc8ef4842310e40f0c71b0c2612220efc0d5279a55620ebc1d729163bba0ebc0d10b2a01a403784a929163b9c26c9627112a226c070c8a1233e548427794cb1d8214ac1de86c70b590346034806f0952063406880e109b2589c44a889b1142467c0eb81df07f9075eb138895114212a421c81d71e06077e24e972483af589c44d919f09b235ac2fd96b31de906367838d6b1e310346a458ee71ad63baa034c06901a23b7c037803300960eb478f96270402227c40581d700d5034603780b500d201bc02580d1075a172476e859509521314497847f0902115c256879509b2) (q (ReplayFast.packedGroup 6 0x6f47878f150b5e1ac43b085f50dce316c60d8c671dee18ac49e815706f502fe0088ee8802702fc009801b802239da009c01b017e004c07e87e3020603c43ee41038b56058cba540fd814a006a06cce1d0ae2390205fc0130036036405f8011005502fe00980bf003503ce0598fd081e3098c49940d9a91e11a405284c50b0e0044847911f1ff204d422085252986446200dc0130036004473b80130036004470e80d90026006c0088e410eba0c6472e40d98026006c049c0111bdd006e3db80111e221edc0088eb3291e1724008801b2e963ba4787838909ca1a3200dd48f00221394ba585c91e1e3b641c4875d18b63bdc358842f1e29004ea45801b0026011a041c6b50dc5016e29285af082a24cc996865315522252023c0110369004e00d948b002500ae05990c28027010c2d184b90206016cb26957d1b9602cc1188013229d006ea45801b002249fc6f7401b8022006c2ae8f1080370044257805b092a372ca47855d00863ba467e8f0f1d660e242d786b3007a112c59a8ef7032a03cc1ac40138c860ad41be92588023004c0588013016a036402380132c4e227c405889b233e1e0444a84d90066012c03380110056006c0438ef101263f64148808301e2100486640d9808e004c008802b00364704273404780224fc4009962711361e0444a88a109b200cc015801b022e011c06c93f3107e049409e80fc822f589c44d88c109b2019c2488da30d460bcc7908f29053e3aea06bc75b07b9004e015801b0276004c7128e4901ae37dc09a8011092200ac00d808727e23a0425085890b71035e01e8011092200ac00d82911cca035c72c83c51d0e4c9c497872d1cdd035e9f9813d0fd638da009c4d9022e00e4009802b0036111444d919f01ae0044248802b003604d409394cd08d202ccac990cc822f00446e693ad022d004e008802b27e2373493884bd0072004c06cc02b00363fc432a9002802704d400d802b09b600449f8809b2752588c3aa88951136227c8ab8781233e58746e1910b2132127406c801301420d9482c413b802200ac00d91c102763894b898df7007a04d49f8912b1d0104ee00891c10056048403e8117024f004401580b327e2134a08bc02b003612f409d8f0880fb1fa403e40fda0b22bac82340d781663f62023c02b00363c24a6c8f1a8023011c015801b0022035c86a80fd016a3a2a07ed00d09260104b80955f20c603a63f58b1c81af004402380d70056006c0748e25016a3f62074c0d724fe00ac00d831901d203c43ae80b520e103c6015801b018602d473240d780824a3c09287b71796557c015801b24fe035c7e485691fc9035e015801b2752225444d88a10f02035c3ae82f481af00f4015801b21be363c81e4011808e00ac00d80112ac6121480690a3163a04dc18183990ff23a2a008c4e501ae011c015801b2ac61214074804b006603c4a5480fb0022227c3be880b035601aa078d563005613641a28ac908a9004601984852ac6124c15f808b0056006c26e94a901f6227444d884b0f0203f42db80111b3a0d1486f892f01e2028207ec2df0fd635dc09e902081d33894724875d1cc9035e3fc804681273f64838903101f6030406b80fd00d5011e0238205008e00ac00d809b01c62f340498217008d024e00d802b008e026c04980e31799024e02380a5005603a43ad81c10b0e165403e81170a4a024a08bc02b00360732023c02b00363c9468b80471de2045c78480f11e3616540938ee4822f006c01580471de23b9423494c32e7601f408b40478056006c7928d17008e3c240788f1b0277129c2ca813a808f006c01584d9013605bc6fb804b0066589c44d889f1182202c0238add1e4207e407d8eba83f301ac6b781f904023ca4a21826b1dc1011e2ca8599008d05be23494c32e7605ba10bc0b3014a00ac00d90bd09a63f6424e81352c460d7c9af84d52b9e40c20e0c0a50056006c058821703823894112c25d2c45085e25280a50056006c23484bf098e070c0598fd901b604d4b11883b04a2476c83841cd816643320e0c02b0036070209dc02b0036013c24e8ebb007a4ea444a889b11421e04a9084ef29963b3c2cd8d9481e3013c00d802b076204ea074c0e901e2085c015801b0136038c5e6809b01c6073401c802b0036131423684d92aba225444d88a1233e02cc85e90d3093a013c32a8451219a13bc25394cb206204bc29586971122194c2a7421781e203a4015801b1e4a3c2424e84d9024e37dc6b596271e36225444d8897094e22848cf94ab09de532c767852b077a3ca4262802b003637dc784846f09ce10e449787f101aa187cadc4127809e1274015801b098a11b4790834d0b5e225444b88a129b2114478d84ef094e24bca6580d51d9e027c9ae8eba81e303a40788127040b026c07181cc81e303a4093802b003603c4286412788d21312078c02b00363c9425280e915ba13147908469069a37dc44a889b1176467c07881271e521d842c78216824f3c841a6889b11821e8c21c87f10e3e049c75d41f38ed204c2093c4d901f60c1428f834b1d9d03c6015801b1e36011c25085890a4a5874092812681d303a42ca859901e2028c01c802b003607cc8988655222507ce26c8d490056006c44d919f01661d1c2d640f18056006c7928f1b1e523c243b0861881d303c400d802b0b2a16640748047039b) (ReplayFast.packedGroup 6 0x166400b801119fe124404d85410a263c3c78080bd00da3b6205fc04b002e00443c2858b017e1abc77b87cf1282231420e8eb2817f008c00b80be818b124404fc63d04f656da036c63d0922477499782770b0206fca6d87750eda4b0c0e580c50205012e00b80111e25008e01180170022004c789402389220d0ca07870104e218f4b22867d002e00449f881bb1e1a012c0118295035a0ab42ee40238a4a004400b8f150b1633fc25181bd049a008c0cd83cb1d8e039cb9f8f01028e027ca7d404b802e0044025804f00da37ba0dec011002e3c541b6874f0ef60de47638149212a0f2c41c88d083774fc413884910686503c380973b06fe19eca2140c98c5a03220cfc5250c5a067a0dac769079e14fc0bfd42b02fd06962d7876e833f506430a417f84c25caa0bbc373114502c609e906d05e1005e00b80b0813f568c07a40178022027c00980171ff5027e0bb809f002e00447fb805b1b9a04847f492d31f8105de04f801700222b8402d409f802e027a08ec01100263fea081d1dd032a06fc01481f1057903d62928d888163004405880171c3903263539304802f02c400b40b383ba189a051c3792db203d2023c63d04ee4df200bc011002e011c0528e77002e004402393f11ce6026c3aa85ed0d460322023c017008d01e686d9300802f05dc03c80b3020611b42a080a30022079c6bf90c30b5a18b435382d70992047402182270a0a005c8709029084e42fc2ca9593098e070cab9411da186047406f93488207028c0098011020602cc86185af02fe42d403e811d126505fe33797028147004424880b3014643040bf973b2b2616b420390be82ff004423493a30cde42d2051c011016604d424884a3010e1504b03918d0b5a2a8c8348587217e16a429284c904f6231a03cc17702fe08b4051846900f25d6c04d80e327e212440099623033e09442cc8439119e0e945d8419f80260044b1193a304a2225446c88a12b1a067a051c17f043e08b425180130022021cb9d95a5014612449f88dcd098a08ec2c381a5222e149409a81ab8d060b720d2c01300222f0c47096390f32067c0f1958c833f139488391010d56138487b417f82fe028c040973b0026026c2628ae103062d7c176819f0ea905fe04d846d01c604842488271281e0d0ca2195af2c7248520bbc013002202cc0bb90c4800f16cc12f800682ef004400980a5224a05dc9f885992236101c8944177ac460944009801127e205dc09a911b0eb614941c8416f905a20fa0b1c0852b62589a0abc0fb0fe65ada068c0d10f8504ee55c9622826712c4030953d275644ec7c483f70a1d049e26c83d6823b09741319068822f41a472882012181040e00880b3218103f612e82631c7503ce05a8dee819b326473a81fd1c81024e1c3838e803723c415181a503761e72009c01327e2006c0588093003602c400d8033002600441798f0d0712149405a8b791dd2161c21e955100321d6c038c2870439006e0098491125e01c400984910022024c70e9381214a248400d80f28127004c00882f31d6501c60098491125e004c248801100e2024c73989210193101c73d4093802612449c090a51242033457682512c4501c601e801300220bcc24886371bde3c341c49381214a248478a8695019a4e7a036cdcd24e23c0200dc4a90c6e01b417f837b03d9004e00d8013002201c40588f1080e32b2400d80111ff2006c0098093016201c2049c4a900660044b1591272232138434a8cd7090a020e05a90c280e3006c0088f108037004c00d807100222b240588eb280e3004c05880710036004c00884e109ca020c05a85af03ce2b24774806f1e2a1d843588c6718b61df40ab85c881072b247874071802602c400d84b3002600444978ac90b2a0eb478093a3112a225c45081de8037004c058801b002601c4008873080e3004455d8eb28037004c058801a80570974041401b8036004c008802b016a42fa015c0111e1a558c242908b0eba028200dc013016212a4009803309c2149400d84932c56130c2c39551063258a200dc013003600440a7401b80220afc00d84850c72132200dc0110c72006c00c838b1d8d006e0a496608027004c00d802b016600ac0098011014a3942015c071159200aa038c0130022387401584930026004401e8e7309c2248414c8e7a8057024c009c013005601c404fc01101e501c6008805b814a3fe2015c0130146004401580a30022016c0598135154611cc86085ad0b5e1a5c3b086b126be1b9a02dc0a309520044059823101b635fc85f81351076016c83490c10086089c23690a50a0a005c26294510902123c2c3817f023a141c814401380260044038809f01fa3fe456680111fa23fdc359927f2ac23f040648fdc81fb004c04f84930082004407e97012abe03a482740fd8026027c566849300e212a400880fd124255d41289535024a124c008803d0986161c9d183e7113a11d42c29439269e448a07ec49300825c04aaf83cd2051027e0088eb300e2004401e84e51e023ba47888389013e3c3c22285af0d66227444a8b350b0a228477b8643296a17440788f150266155c9b18ed926be556c05340f189520f84490409f893a12a4008846d2e762a8c85284c51e2a3c3424081c30b0e1ad42928b2b0d422f044618783013e3662038c0110ff20afc03884a91d661394788838903ca))))) (q (q (q (ReplayFast.packedGroup 6 0x14c1998205066a1294178864301ca0a8cb0885d10bc2498cb1986b104da0c9c1c5973b090e0bbc30d831681cb17241788053040a0cd4072831c80a7081402983350b66106c2348dcd0b920c5c26d870e80a7106c23484a52af6176c18b80532c5a463411682f101021d740c180eb0715014e20d84db068a0c74010942f05e101460cd841d086a002627a849909b2162429288951136228445d88c1233e4f1422783370abe146c28e854b0012002c028805307f61d0437283552c1e22c4438859f0d8110d69d1841a885f149432f94bc87eb14940a9401180220fd2172c01105c90b4e00882d28833004420c442780222dea20ec01119c1106e0088e90881f0044696440980223d22200c0111ea50ffe0088e0c87f300447074151802205421f7c0111ee10fb60088e0087cb00447b543e1802234a21ecc0111e7d0f5e0088f3a87ab004479b43cf80223caa1e6c0111e5d0f2e0088f308793004468f43c3802234821ddc0111f010ec60088f44874b004474943a380223d421d0c0111e850e7e0088dfc873300447a3439380223d021c8c0111e990e3e0088f4a871b00447b7438b80223a621c3c0111d350e0e0088f3286ff0044702437d80223e121bdc0111ea90dce0088e0286d700446544365802232aa1b0c0111ead0d660088dfe86a300447ad434f80223cb205cc01101710d160088ea4866b0044750433380223782193c0111d4d0c760088e96862f004474e43098022338a183c0111e9d0c0e0088f3885ff004479e42f580223cd2178c0111d450bbe0088e9e85d700447cd42e780223dca16fc0111f510b5e0088f92859300447bc42c380223dda15ac0111ef90ab60088f8c855700447c3429f80223db2148c0111f2d09fe0088e0884d700447cc426180223e72126c0111ed108ee0088fa4847300446fd423180223e3a10fc0111c15085e0088fa2840b004474a41f980223d8a0f8c0111ec907b60088f5883cb00447c841e380223e9a0efc0111c2107360088e06838700447ae41c180223e520dfc011194d06f60088d2e835b0044695419b802233720bbc01119bd053e0088ca48293052452e8ba90a2e2e6a0a4c14914b614445d141498a16142452f411d84aa0762079c4d709be200a074c43706d5039e316886c81ab13d4ae593c4816b52e409982a6810f12ac962408389564c7c248811903e9013eb5291bf0889005e01e82c080271abc9814011802e004c249801101ce013c8279701027a39dc04b826f0105013e00880170026039c025cff9063203a201dc2f3223d004e0278011002600ec8908017023a004c008804b218a558c242909100f31d74874404b8026004402580b51cf1012e00b811d0026124c00897010a8211b482891291b2e2efc88d403b802e0c64025803b00f202d4251804f002e00440438e5d21ca55d42a082512c52518a03cc04b002e013c008852b0a4a02d424980d48077012c00b804f0926004484288ed016a00ec03c80f30a56149406ac0d52e0202c473940f38946021ca1940d5a09a38bc825846d2b2501e600b84930022021c0798e412d5e5c0429590188097128c00b8011010e012c03c84c901aa558c7e08ac9033e422a06ad27f20d101e6242809120d1012e31684a3002e124c0088087009613243b4875d02fe0f3c292852b042602c47fa404f80f2035400b804f093a113400984930022021c081811d029254d4b80814320a21fac87441498c92005c08e84e109ca16bc00985ed002211bc73c8c19029e558c2e4410382ee4c0206ac0790026005c249801101aa44147f4862d0d4a16bc37393490ed209440a490d881ab005c3db80d50206053e00b8013092600442d78033016a43147e886a505ce17d412884c90293050c04b41038026005c0088e791ca2387431686a50b5e13849a4802104a2471438440d5802e1edc25286490022558c24280192c561df406a80f30eba387206ac4e50c9217b400b95630b925d2c3b48c5f0046138408e4079802e0bcc03c80110026449203cc01101aa013c07380791ff1035607380d481e739043db908081cf0bcc00b40d58bda005c0089103094a1edc73b84e5012a02d48619563090a58ac2e483e50efa449c66b8c5e80970c6400b403ba4fe005a011c1a5237e469a00bc0170022008c0098f1309463c44316808701e6165401d8f0f0d4a16bc06a804b10da14ac7598ec709c24cb459a86791ded012e008801700463c4401d804b1e1d035600880171d66005c0088ee900463c4401d8f0f00263c4c270802102063b6201dc011002e05246f7814f0022005c01d8ed901e6165456e892f1e02120499a80d5112e039a01dc011002e05246f7803301e6165401180131e26128c78880b50b6e3ba456e892f1e02111c44e8895112e161445080d50076556414a93fd0b623c520a4caa301e7005c0088f0d0046004c7898f110c5a2aa404dc89501cd012e44a85af265a3aca011c0130022005c011804b1e1e3ba407980170022026c5718f0c81e711b407940e7a7463aca025c011002e008c77480f30022005c02580e70022005c04d8f0d094e124431e856703e9026e008801719fe026c31e827b06ca536c76385ab02924d747594103802e004477480b51bde01f4073cf010cfe3aca04dc023002e004404d8ee8817f379c6f680bd1be5026e0088017017e3c54025802301e6) (q (ReplayFast.packedGroup 6 0x84169406389c204dc3ae837b07ea070a00cc05100c6019400c876900fa0fb409883e480fb018c028806500321da4ab1807d06b204c41a8407d80c6014403280190ed201f411c813105e901f603180650eba0066028807d01860dcc1e58053003101f624283ed079a014c1f2406587420f3cab1848507261d741d84063a4fe014403182f5069e1364010406389c200841ac839306a2014e0b794a880a355d4128862d00a25584029932d2692227435486a50b0a198c3b480c30f960ad2029c3cb05ea1da426c96bb0885014624995750c92014423684270502565c2d78303071a5b5c15a40519b2e13940289535024a1edc020862d09b22f2c02982ab0732127c044944880a7126c501944907aa13541c7405189261edc020837d05ea0ab4b80955f093610241648089033d013eab080a08047008c18e831700c60e1c032834500a60bc40278335069a0b04b448894809f013c199831700c60a8c1c3404f862e018c1c3805105de01941a2805305e201340198bd9074a165403e4023862e01941a28063070e126c02982f10046013c05984a70b26136405d833508c60ccc026803317b2060c9c440bb80ca0d1403183870936014c178862d00461a942ea95c92c421e34345833304a20a540eb40b380c603c41c3404f80c60e1c078805305e20c9c3b08065068a1a9c18b8063070e18b401180b3066602ec11080332c4e1364027889d112a09442c288a10cba56042d585d129ae0bf2059c0650046118c05d407d894e01941a28063070e126ca65841b09de13849c4406380a60bc4031833500ca0c5c1a6889b0f02008c20d80b3074a20fc03e83328167014c1788063066a01941a28317069a22742c280b305de06943b495cf071502ce02982f1066a01941a28317069a22742c281a50ed20e2c8d282510eb6226c8cf889509b216bc31680232dc25ad49a983a5024a0de4aad83e30c8a139418685c51429018e03184ef08ce0c5c072833301c202cc17740e588d6008a059c0e5006613642c780eb117d018e23384a500ca0d1402982f1004605dc1848dcb08be0ccc00e8063006602cc19386a70ec20384177831709b2589c2c7804f113a226caa882510b0a467c2958cd30aa60e942d5812524da4acc0b481dc8167372c199846701660bbc070c05305e201941a2831709b2589c44a96b509ca280a059c467213d019602982f100ca02cc193876101c20e1c233948f0666131401985870b2a0bbc168831681c303842ca80f081c3014c17880b3064e1d8403284a9098a11b418b833309b2589c028858f006622541779551114211c42958183295502ce032805305e205dc2a08333016603841c3831700a20bbc48a8743074a10c40f9838a81c3166425484670ba6176c1f58c7109020382059c59900ca02cc3eb80e9070e49542e940e9816610c41c5875b00ca1504199831700a204c41778915074902ce2cc80650952008c0bb83090c8603a41c384670ba6176c92a8c710fee1f4c05940e980ca1664262831700a207841774065866a03a418e805305e21acc18b80230b5e0d3444e858504b60e2c32182e1103e0e941b6806481770c5c19a805305e20c9c2d7834d09b2227444d8585233e0a3c2ab407391920d32029c053068a12a4248802302ee0c2413b932f04162bb4039836d0b560e94032c8370835014e029867d00460c24032806d064d019618b80650666589c44d88c101760cd426c80eb1add019618b84d901760cd4029831d0d5a19f40118065070e17541a384e518c50196029867d00461294234806481771244023802280a7008c0a580bb0046048434c802302420ccc18b84d9006616542cc82ef00a60c9a05dc02302420ccc18b849101760cd4b1388951142592c8c3838680cb0d1c13b806508c103a6a45802280df1754301402380460e1c037822d05e101be037834501d20afc102803f00460e1c0cd841d062e014499b80f905de225419a84a70b2a22848c6833317b259540c1c34b074901be1028023070e03a411682f10b6e00fc18b805109b24cdc177889b00de24bc8cf83270ec20ef42c78f7b08e211d423b852b06ae06d41d2825129ca0e2a078c2ef00a20c5a074c317040a0c74078833303f6008c1c3804d04da12a401f817703060bc42db8257233650c42a2889d112a227c0c883010b0a228440583bf0c865adc03582ef01ee1654b6282b126c60c9c26285290f1e11bc23f869b059a184c30b80e88307008c1c38491030503c613684a9063a008c1c38205062e0a8c19a80f10b66124431b8921125e0c9c58083630e461adc64440f1863a0814011838704da0c5c151833503fa00fc17885b704ae190c3598b9524c21d842e880f1064d0a8e551805105dd09b618e8205068a09b499182f084db008c1c3822d89220c5c0c1c051125e0bba072d09f064d014e248840a804712940118467285e008c233820500a60ccc01882f101ca0c9c3b084c5062e165426c869505dd039601184672e75008e0298333040a0cd410085b32c4a22742c287fb01ca0d140c182f126461a9469c8023063a182c193875b08721c7c921418381ca0d140298333040a0cd4b12889d0ff616cc1008183064e1aac3058723062d060e24884a5250903960298333040a0cd4b12889b118212940728491066a464c4908587064e0c5c39184d90a4203ae07d841a81cb) (ReplayFast.packedGroup 6 0x25426795cf0df9037603180b90162008c2ca80dd02ee04442a0814a8223078c1eb84e103ca13942c78ae9027e43b458e40b1892602c206ec0b900c6037408f8aa30222018c270802b07b5047e03189150a8202dc1fc40dd80720974031867d0c5a1aa4ab480dd0a82047c09a885d0eb60f4425385952996062421884cc823f018c088c0b7047103762ca8533094e05642c18063283a047c2b08341079502e603180b9060e03741cf811115460e42088c06301ba0e7c20486b30b5e0d3444e858504b60ec418c802304ba29f49b183a308e6100206ec06300ce2b24bab802281a704bc060c4d9099d02e62ca806301720f5c270803d0256030406e802327461facb30889b163a051c3c0814325ee034a06ec06301720f5c27081e5200e2abcb11858f0dfa10c40f140b98172018c05b81448173018c05c823905ea0374551830281bb1acc2d7834d113a161412d83cb0632008c097825d0d2d02e60c5819109b60304095852b0aaa00f40cd93a92cc2225444d91570f02044406983f301ba210c41180b88337136c095825d099d064603181cd046213842a0846d0382365c01580228317062c0c884e1007a16bc22588951136455c3c0919f020106462aa80630316066c095852b09b606442a888cd102e0c64011825d266106462aa818b025606420cdc12b0a560b2420a81918b5e20dc9ae81b307e6107c42280dc831704ac2958769082905de031813507ad047e6cf941d023d05ae05283fe81cf4fc403180e7125d058601992d482a314ac17440dd81ba05420a2cac90045018e0b585952a7a05141458161096a24bc23f847b0afe4cfc031414582c212d42cb8145066254f4a9186bf164105160b08597096a54f40b59641028a1e4c20692ba828b165c0b0816b2d9612d4aa696412896005400e823306d205140bb418399320eaa0a2d44b003e007400a827502d654f40a2828b27c6140436d81a303a25cec23781a70c4505160b085972d9612d40c1953d03ee05ac35f954d249a062c95c95a72896007c00a801d2c8205ac119827524fe0d6c0e9823f04e64ac40a241838b2e058425a81778afe11fca91410985aa0b645fb408d8df21de2018c1df04fe1e141fc400b85e62c7409b83d6800f17b400b800b03823ff4003803120a614b40468f15012f49dc0a39660811b414c06085b30382152409a889507a6455c05b8263022216b4ac2912680633ff40e092872972139478a967f026a06e2003cffd038208040189053250e04fc78a80071b3d00c67fe810900623c540a184eb1b3d00c605b83050b59002e00b803100160f6404b8ebd250e02347dc81250a5a04ee2c494be812f0f642d98549112a2284b5b8ff326362072046c3d909564a3c2498015012e02ac91982b704fa16b48089323201d002e2d98201006203ec26e8449113a226c44f884b0f02202c035800d0092002c0d780d304a2049404695f1004652e40c940178106426c00b8e83200a098488e81770b5a0c1482d92871e3a04d409d4177a23a05dc88680832136005c741900503f60e5c4038897223a401400b94a91d0505de00b81768107020c93f8f1c8107005c741881d04c2371c123401784c2371c0c8909b002e083489a401784c2371c802911d09ba005c899962f225e060c88681912136470478e955d113a240c9448295294e16b498f8dc509361754356868b0c561bdc041932e83230984802911d09ba005c899962f225e060c886803d294e16b42d98449113a212c1078d9f059602f489a418384c2005c899962f09224a2498f84691b9655f4289915f293e1b6c134401784c2529c2d69005002e443423487b70aee3c74021825d14d2426a00bc261294e16b48028017225e11b45fe8577213601042db825712663c7200bc261294e16b402a9005002e4e9c89a41779d0605be1308061223a52e489d905b028e0ddc802416d82da00641fc416d85e60ffa0b3c78502cd05a6179833282cf127c27a85d527d622a4453890311a6157c2b28475028e511c348415d892612ac0b392b104960914056413180123522031c79b02da018a078c32909f62bb2075c0e10b0e464c26180e7892603e2070c0e1095612a4075858901ce03c40dd81c081e312ac1798023094a12a40e0837d07ca03c411885412b6903c60d683e505ae02f4036835081cf03ac2c484ab01c2070425584a901d6162407881310046079404280eb0b1212a4255803902ba05a416b85af01d6149424b80e711da22540d28543089505a60758589095608c20aec0eb0b1212ac2a081810399052e05b83fe826312a425581e500320b5a078c2d701e203e6071802281e300640f240eb895212ac25382eb01ca008c07580e30956129c070826101d612a40dd40eb8956129c25482eb01ca008c0708261053e03ac13580f104a20964aed8775014103c607280232c460f52075c4ab094e12a417580e500460384130825d016e09fc2a08a7d052103a69d1889d1136212c3c0815c81cb0bcc00c826a81c3129c2c584ab0b1e0ab206ac0b7053d02ee24c80d4816710340be407d896a0b8a032d4670f42018e20680ac80a302841d89619099101163e2838280330064249813d012e09bc2498019027a025c1288bcb008a02c40288063079a08e41a783d503f60a942db849f0a4a003c1dc40639796011424980b100c611e42708bcb008a))) (q (ReplayFast.packedGroup 6 0x20e04b8df91be237ac6f1858b0d01018e2c78aae806f00e409d80b8806300ac0188e1f006200ac73980310056006c721827f006e020c2c796cf023d00c601b801b0062392c2c58e410a4a32cc65780971bce0d64098811b2a8638fa018c28d025200c431b84a9017e53cc576919302d206fc0e685590b0e039a018c03702521ddc015921d012600c403182bf000a12440a580b5230900c601b8491005604640f38cb1085a10a4a279239013e00c410f83f921de073204fd185184611ba049c28d006e077c66c8cdb0956024c08c84292cfa17ba049c03703be12ac66d8cd902520a3415f800501260a6c2ac81332e65024e14693ae80c705a40ef858b2ae24cbc1cf835d06da0a7411c40378922006c3ba81d10b320d6414695db0985006e00d85ed000a00dc3aa8168806f006c55a80048037006c0e8801b0922018c04f8372803700ac04b801b004612ac3948097003637e46f88023017e37dc3c284ab092217ac6f986ab033a08d40498b768037018c0ce801b0cfa00dc10f8373005600c40938119046a09540fe827b0b7a2cba093c03703be006c015827f0cfa087c03183730922067414388d9281e06c4648837f054e0ed41d7403780562ad408c819d046a00dc24884ab0c7a07d412a8063033a028473e827b03fa0c6c1d78a94806f2ad408c813f029a204c8cf961d0171006e01b81190922018c093837307f218dc2548b7911e2085400d4127806e2ad408c4037806e0afc12a806907f23a1c09f8fe680c70514698806304fe018c09681270399051603181df00c604b401585a904fd04b604b8063004502fe558806880c712ac0ce8491012e018c6f9802b017e04640348235012637dc35681d1012e37dc6f88df90bd64c0a05fc4ab285e12acb3f917480c7097c0a7802b1cfa018c08c80691d0202fc03094b9025a0f4a031c14f04be04e42558491213a2ac414b918507a639f4031846e817f067404b80bf005605140a7c14f113e205c15c414f83a24e0c2d48e88829759fc8c241459cfa02f4735413f80d2001408c812506ba04e40aa913b188e399473080bd1cb503d624f80f481cf149408d40b5816a11ba034c02b095218dc00284910232025c07380231bde37cc0fa918503a2548c15d967f160237e40be80a90d6e1c8c26c8c9502f63194034822881cf124449080e704fe077c203823881cf039c8af411b80720d74a5f4005a64e0012085c4ab03e9001608c802b000a05a40a7836b06fe0734098827e800b00ac2f68097023637bc6f68ca1193a37c427a800909b2149499b84430002000c002803f278a042c45188c509961674369411b81721244a9185870056046c26c8943155e028408fc31b1c61046e01c84912a46161c26c85252aa25574a5e875b112a04941ae88a102aa52e400e804909fa046c9e2848d0a6e14d417d8cc11409046604b8de9197632dc0158e53023e4c9c08c411f87da1244255863d03ea047c0309683297204ca08fc02b1ca632dc65d80971bd2046672781311ca1025e04b8119027e0bcc72b4119812e04fc70b8097027e04649d1889b233e051408f86150fd6394c0ae8e2a828b046404b813f0956124cacb8e3b0b6e557c00a80a9028e4d741ba413fa466046208fd2330185046604b83ed157605b204bd27f0056025c1ac8e411c2a390c94396191c51030673b80c11cb9044615b93a70c860724a1640e7ad0611ba04bc49301ce025c2ad8372812f0bcc94381111c4638d458e8143012d044601592870956095c18c8e191c5a0284095962b1b3e1ad42db828881cf0e14015849305e6039c0888e7f1c46193474581191d1a03b42c587850d5e21f44a087ce823312acb1541118056039c9439663070a124c3b4875d1c3e384c32680891c4a18b424f817e81cf00ac249816d04fe08e449083c703bd03060738e51018202946f740e7818237bc09c82650ed20e1432481cd09560afc01c808f102a16145318e79056e03769ce84f081830e140e684930182232c2c280dd1ca242143268e7881bb48cc0e640c1839a124c2559283039a0d249438e2e8173073431e80b904f60374a1d40b98c7a0734255849103ea02e406080e71bde09f48bd81ce81cf073405c82a11ca2397412c80e71cf600aca608e7281cf07440e640dd84f618f40e684ab092207d46628cc301ba1b5c36287570e9a04349ea964681bb0bcc6f780c51cf6030471781cd0542394431e84ab092207d429180dd0a5e39cc2c5835d01ce0954720932f06da0a7470e40e785ba387206ec1cd018218f4255849103ea00ac29c40c185e6124431e81cd049639cc1508e511bde074418d8e7b082e397205cc63d039a12ac24881f50172046496381a8817321ec0e640af91260adc18a827b1f0607ac960801f015d018e25a8061227615bc2b584652c865552015d3f101ce018c01583ef01720e841f280c10046124c00c83cd05ce5b3c490842481830f3480396232d9e0d7c2c782f68173018c073802b0162008c1e683ef2c46018c058802301ce573c1af402b80c602e4058802301ba0444060825d00c6047c2708933005616bc10b411f84ba018c18183d90d661d8434340c18172245406e80630162008c088825d01820bd416b8231026a23da060c0630162008c12e8915018204d41818a7d05fd030603180b100460974060411180c602e4058802302ee) (q (ReplayFast.packedGroup 6 0x38cb11806f0242070a037c29101c6373415593a9113e205c44e87fb0cd6028404980c505d601bc130409788da17b409a8039253a588c3aa829f059e09545a282270385024e0718dcd050e03c2036c4a901c60a0c10e855915d901a66b785ac80af049409a95350045000e02b800305ea0ab41be806900460bcc0f2863906320b22034c525093201a41f2806d044a0792036c4910a7601b2034c4a900d207941798491004646540364069812e138409a883b29160d4202bc003055a01a40498057012f2aec01140938a4a0bd41798023026a03ac1f34069855a000c1f2806903ca0bcc248802327020072034c2f509c200f4034801b016e008c249892105320702034c2f5291e1edc11880230b5e09744994003855a0bd429280690046000c24882d7093e01b42c380e1098501b609a8085035501a6179800385ae07942708019004604d40014057814a0792024c17d07b900de09a8139079500c61ec84d92a6500460248037002200c401180a500560a7a018c0370046006c05b8031002200dc011801b093e149431680a500d9004600d8037004600b403480930022015c05b83e5253a04bc0cc83a080db058c1f2405780d2024c04b80110922155403681b1281e0d0c38093452d2a18f4143956b08de0ed4aaa93d500ae0ebc26883c10da2072c1d38c1e80db01a4008801b006200dc0118093012e01b424880c506861d6c2a38525005a07042c4867280db02dc20c4011812e024c00d80370046004401682b502724a74118401180d2006c01b8023013a00440dd80b88023006c0188037004601a404e806d092200b409c859903760044047880d1142592c29383f103d901b604e8069003600dc01180b703760f84036409d80d200dc011801b013a367c04f81f1050a207204fc2b910222264b12409d812600dc011803100361e14355809d013e0d8410096250b6622743fd9315059102e605b80c2813f162c2d483110eca232c46a87cd0e460d4204ec09300d200dc011801b050a02dc20383cc812f006c01b802300d2024c04b85ed0eaa02dc993824c812f17b46b587550301024e03480370046006c04985ed00561d5406a4093806e008c018801b0126025c0158291055a36ecb25409780560aaa049c0370046006c049802b01a9024e01b80230036025c04982bf094a124420c802b2c4a227c40b940f04e20d0c04e82b90e020ebc050837927a9025e15f8037004600c400d8283083200ac15684d90d4605bc0ea86ab0e46139463240938056070a034c04907de00dc07c4049806e0074011403780620bcc00c801b0066079400c802b01ca4a7418c800a8063006c018802305ae0bfc01b804902860eea024c12505e608ec3b48151027a0e8a01bc031004600dc0188319004500de1dd82f30476124c94c81f90eba0bfa018c01d05ce038c16b801b00620eec09c802d253a00ac1754031803a0b9c24882d7003600b4143875509b217b401586a3085a56bc17588d905be46e406b8694803b02dc00dc01d0472007404b802300360ffc015827f00620fb412e8036806b055434e401d812e00d46f18049024a025c01a8093025600746f24049812e006c01a8df5006237a40158df1009237dc31686a9093e01a2039c0732c3901a601580971be237bc27284d914365122024c2b7012e00d40158df10a4a12acb4193a7015a37b400f8def028e05549e08589066e37941b6810f11a100d603480350092027c01c802b011e204c8cf80b91c86587472040b9806a012441d84d901b1027e01880fc8093024c93a8069006a027cb798048813f00ac7398e791c3a138400140498062012472c8e3703363892024c4d90056000c0248e1f033638c201ac01b00d2388c73b80350056006c94e8e7e8127027c01580310036025c0498df51be237a46f5908511e6467c30a8de28127027c0428093007202e405d8069011d02ee0158031102a20342c296b51ca6421405040b98072024c015801b1cfe2c7409c808f1026467cb0e80c0813f00c400d8097013e02d4745409f813e025c00d8031016b0adc25580dc813f00ac00d80971d0239946fb8525027200e406885890181024e018801b0dfa0d7c72b40838bd25bdc02f915080d30d74092806906e20076a5c8155003a5662034c097004604d411c4049805600c4729801b1cae025c6f4835d0007149424f862d010a00e499c96b52012205c44a808f0cb6112a000c49b0582000400181028063006c0188069003600c40244069805639fa024cccf1996025c6fa80491cda04c473b4049803600c498d83fe806300c498d80490056025c03440498092025c0528ca1193a37cc6f78ded00120d32024c0a500620afc0f38097009207146fb40498062025c0248def09b200ac6f88c9d1942020c3b48deb14fe379ca1480090bc9020e316809709b200ac6f885890a4a2c440018672809300c4255802b012e02946f88df90a4a162c0418df70c5a1e143538bed009201846f680bb1bdd020e10c803080d302946f84037ab1e0732018c097004605ac00dc01b006e0d64018867d05ca01a2018c03700360d641b2803103be06ec0364031806e0fe40188373005609fc00d835902d21e8c3c2827723ba4cbc2de8405050a046415e825908262c5c5c5403783a200c4015808306e200dc0508e831ce61d9426c858f2d4e352201bc525006d) (ReplayFast.packedGroup 6 0x2d6acd80028033000c00c80b4815f02bc00141178032045a002c019000901f603e8002836342740014087810e000a0d7c3a9000504ce0998002835b006420841abad06000a0d4c0190641069e3c38002834b076c00141a38636000a0d0c0190735067e00c93e883374f04001419980320d7a0c8d2750005044608880028197006406540df8032037a067c019019d062e0e8800283132c6400141838626000a04cc0990005060600c878a82ff090c001417da972000a061c019018505de00c85ac82df2a0400140db8032036a0b6d6e5000505aeba8800282d35ae40014165ade6000a0b1d5270005057eb35800282bb4e9c001415ba722000a0acd62f0005055e93b800282ab565400141518576000a0a7d2c9000505369338002829724ac0014145a492000a055c0ab0005050600c8cf2827f0064677413d803240aa02fc05f000504ee25b800282730064777412d80324342094c0192185049e00c90ca8247006486441218032434a08fc0192059046e00c8cf4823300646c14115803235fa087c0191fa1040e00c8fd281ff006481740fd8032404a07cc019205103c6157800281d7006421d40e780320a4a072c2b30005038e00c90b481c300647e740dd803235ea02ac0550005036600c823481af006483740d5803241aa068c01920e102b60568002815302a400140cda2a2000a060c15b000502fe0af80028177006477540b980323b9a059c0191dd1029600c8eec813f12c400140938956000a030c0610005024600c92811dcd022e302964a810717dc001406d8106000a034c1232c95016e00c8c990306434202cc00300be07a48a8404f8006138c05980ac8077000c31f8092803b000c00e8f0f250e4134027803a803b0064001805921ca12ac6d78dad2182016c0e8806904a209547e2863d163207bc0ea939106160072034c0030056445c0e891230b16149416e8ff680b70064860911f04ba588c7fb40598032000c045802b222e43041c28259027200e4a60808f224620540e880b50b0a447c8429120809f3fdc095804f21ca1d74279404f80323fdc8608091028654d42728235019a1384549401980062ad400c40318f0a1c8c02c402fa30a000a00cc019014a00c2016d5230005006600182bf03ce00c4a53801b005a016c2198423095600bc14b80191b664e42017c003005a016c2118433006204bc01582bf03ce12ac02782971b7e4e42016c0030056529c00d8031005a00bc8279057253a04d47da405b806204bc803802b2002013e00194a7003600c4016929d00b500de2ea86ba8063000c9198030804f2c7409b8026806300c40278003006e529c00d802f1d9a589c44d8781107e3ae202ec0030f0e35ac682404f800648cc001803709561ca47884037806e000c25582a8806f000c25580370982013c2198003294e0a8498d82ed045611ba027c00300ba0afc0f384ab052e4e4419e9233009d00de001805d057e079c2558297092600dc9c8833d009f027c67f403780ba00ac219803700d216649cd8733009d01a6001802b092602e401b84330c9201743be879f24b6000c03094a700ba006c11583672cfe01b403440b9800612ac8ba8481003e5744001406980d23c8a02ec00324ba0afc0f382bb038a561c01584ab052e052c24091a92686179c36a805d0f39027e00182bf03ce12ac14b802f294e006c19f95770f0e2f6468c409dadfa5b847844097800630942d280939f12042a038d13b000501be9d5800280db15e40368c450f5a3102036c7a70f72310a034cf0b2b923ca202ec599009d016662180ff0e69015e943800280a3000c02e81650151013e001967f098901160aa8002806f45dc0014031956a000a017d6170005008e15b80028033137439f4011a702006a005c4690035000e01580030062008c179800b00220f541eb801905fe2b3400d8d6b0089004600580310046000c01e802f253a04dc0958057003600440ab84a90926082c321845d07320504161402f892603941758acd0036014c1c7802f026e0822017c2f304d6014c1c780e505d612a424984c30b0e2b44104400b8062008c00184e509b200dc01e800b00a2013c00d962701f6226c44f929d0f02202c148802f04062ada027c0310046000c1798037007a1364272800b00b2014494e82910b5e1acc2fa804e80b34a741354051800613642728031004600dc005849305e6016400d80692ac6302c2139701265a014444d919f2c3a09ac19d81c280d30e3414f807307dd016601e806700224a7455d829e8017049409b805700360044b1380fb0952226c460919f00b258ac092806906de002c0508b2b1b3d01a6034838c80b3006c17982bf03421724213823519322d5201bc03100460bcc00184d907aa0c0c1eb834d0032226c17f919f09522cacb1583d88063000c26c80390062006c008805907aa14942c4929d0ce600dc3ad811500e2038a02cd6271136467c09a873f2c4653341c780b71572103c0de829f00da070a018c05900060f541e183c902620e0c018948f05fe021426c955d112a5ad499383d68063016400183d507860f24098838308d2162427284d90606305c2cc95a50061016600184e509b204d404b806f057e024c9d496231136094412e8255233e09ac0e1849100b218f425481fe812704d46ad406f826a00e4037929d053d01be09a8039253a)))) (q (q (ReplayFast.packedGroup 6 0x19cc3ad8765064619da012d659012601d4092802500fe01540548207073a079c0ba8173098a042403b8b5705b62cfa03fc09f001e023404c807e804b0bec04d8a8d05e602d4043858700ea04940b4809701462b440708024814705a404b80870b0e01d40928d6d007e52fc94e852b1b7a02c46ab409b85e605a493f809700ea049404d8d6d007e00ac94e8dbc81371b7417986cb24fe17340b4839d03ce026c6cd8d7104f216dc12b8b9e813749fc03a81e72646050c6b0409783ce36c46da93231ac90236015975880eb0c941988093011a0b1402a8207015201d4a6a408d873a1b2c192808d0e761ce4b9d8599031602ec070818f013e10c43f08cf719ca35dc686408d80560e740f386df066202340b68097028e026c043802d154a12440078db11a7a36ac5a58d50813700ac36c86df02da14e436582fb05f216640bd866107be1de424886690215025e04981570152061c02a8587013e3394b678ce8811b00ac1968325012e166404680eb0309023636c86cb065a01142cc817b011a1e743bd8bc507ba124c6ae80dd1a99025e1ce86df066200b455284911b62364c69e86391b55023636c86cb065a0bec17c859902f61e743bd811280bf017c07880cc8117060c21b815a81133c6c6b58f08810b027c00f407b8086041403d407f806652fa03dc0ff00f500be3868c9b02620232007c07f1e26003c76c802f1e2202cc04280891d8e059477b96d71d65021603f8f1300563c340178f112d6a026a03fc00f1db200bc0c88018803f010c07180e10035003e0178f110166003c03e8389004206ca007c00f003e3c4a007c0b303f600bc78882570b6e459c15288ed001e5ad40158f0c803f00bc78885b7007e0674049864300460574056801f028e111c0cd8249112a0db407380a322ae3b1c053933280fb024c02a80aa805f00bc03f8491010900be03e8ed90166022c0fd80af1e2601fc2488cfd19fe031431e809704f63c5408586af017a043433b852f2c6a3c343c28b770c3a00ba05ec49100fa3b640578f13016618f4085807f04f6062400e9395017a3c0403883f700a1022e03e8ed9015e3c4c24880b3000a004400e80bd1e0101f60578491012633fc03e8055000a010c00880a900da065c04585c3019712440ca932f0c7a00a419c810a8117065413381a480fb062c78a807d00563c540578f1300fe12440498f0d0bd61e1457a932f012e55c418784e50712029c579407d816602bc78986af0066124467e8cff0b56032c223808b00b6225478092611176174402884ef00fa3c3429280d880fb01f424540d9893e162c95a40af892202bc03fcef7016601fc76c82531d660f1400e800503f603a203fc491012633f467f90c680cf019c06c401b80fe006a03dc07b00350206040801a820b041400d40ff8446006a07ec22f003503be10d801a81c7089c00d407780ee006a03ac07500350386236801a8083010400d40438086006a02ac055003500de24d803681bb024c55340db8b1a059a034c05b00d1022e02d808a81af04ec53b40d1ae961c62067c05b2385028e02280a2819747041c040bb812658aa05cc093285d027e05b800880ff015403f407b80aa01ea002c15900090266015817e812f03947c1408d82be3692037c15f1ac5016e101800880a3018404f84648093057c06e4009817602640048061012605ac03780710066019c015817d00a21244993818b005e130c04b80d9026603842c3804916e21d6c3338aa1003a0b440914051801201840be802b0176026402d808d0242014409681230172047a046c071018200ac233973b02c613140bb857b09fe55240bd821101b622d202dc0990bda016c067808c80b717b4004806102fa00ac05d809900ce045c02d820101960d3406880fd01735b8c44a408d813217b42e4806701b2002403880c100c205f401580bb00de00cc0498b47088e22743fd808d01721c7c30385d108ca13fc36486d70e6a1ceca338599086e1fb205ccb6f16d617b45508b6d012e527c3dc84bb0daa100c0bb408d8bda02ec033809901b21724004806102fa04cc038802b028e01bc0468b71092602e2046c5ed01261204349874b09862a843ef808c80931244049818b02f60122067d74b019e035a070d1af2bb232d205dc1ab001102660158098809301240bb4099801249fc0388147013202e60d080b9021e598407c40b980664a74081837702790266004806102f9019604980650c8e1d4c08540098012038401581031ad6043a042c63d04f619d201bc037260101467e2919b025900269d1889522ae00ac04981e70012014409e811929a61fac803814701861084215809902b501469d1800900a2226c8cf83e9299a05dc0c58085018610c480380f8810b4e8c44d919f0c2a1fac07f4051834204dc18c80c280134e8c015805700a204d40a0813f017202ec00480b280a3015c01584e100a202ecb1180850922062c0bb81a301861d940b085230369021602b802b0176019c0d6818101aa05940cc405182fa017c049805100ae079c29283e907ce05dc2c3818b010a046c09c924d0c72000c061408587d205dc0c584e12746226c8cf85250aa2533444a80852c4604a407780e2837704cc15341b9892206d631e810a8367008c78940af815e041a01ac02b1fe9000e01a800282cf059c001406580ca000a085c10b0005) (q (ReplayFast.packedGroup 6 0x3688c8ff9209e162cb6940098006001c0008009001a3fe2004c02b0012161c2c581b1223100260048093002a02a40be81472da6413c05b802185e6003a00ac01500124e8c05b96cf113a003c44080572abe03b481a4007800200ac847908b1f82162c0038055001b0bcc00c4007812602a40be81472da64062001c0010006423c0c5909280071394000803f001a17b42d9800702523fe404a9127078a4cb41638599163a225444d806700b2067c8ab8781233e000c080904e800f00342f684e50056062c7fe8177000e138402a82c702fa01640cf8848801b000400e800d0922062c0028ffd0032037402b9052801b04a489385992e760384043802c8017006402a40018002002c93f800f001a021400e400d8002002c93f800f004a024c2d7805f00ba0654006825d0012045400fc07b02b500360128093013e24cc02a807d00f6010c69f824f0151002e000800b001a008c007801f0926015c08882570ab600c431686a90042459c9a4821311da5b8401a403180f23fea011c5b7003f002c015908b1db214942498057022217cc7e090190ab64244095815320e90036000800b001a00dc0be400d8002002c049800d028e00dc054400d8002002c12e8039001a023c4069157003e16dc80c94d31f81007e000800b04ba0764006c00116f9002e324809300120154054817d01f2037c0a3935d021d0006012809309b20004004805500fa02a40a380c100160034011861b2852030c44a889b1176467c1d98b2b2c3a01240bb81250b3210c40c7801b820a053a006c09300120154054814702fa00ac09e80d50b6e4d74081400b812600040048055015203040a3807d0056009403d800b029e01245c7811880170004004807b24fe024c02a80a9018201f4012811b029d00060128093001a49fc016805500fa01ec00f80a90182002c0ae814f1a32342400081a68017024c26c800d24fe00b402a80a9028e05f400f804300f601f4015803904ba1394018801b00161114b1184cf112a04bc28a88bb07663eca018c093015203040be816b0c92009402c8bb302b61b0c36786d10e2e171406381b7173e05242d780f71a8636446aa400d801a00c4022802d0047011426c809300aa02a40be8147009a01447e2834d112a226c45d919f07662cac011405181260154054814700fa0a540be852501c25cec0c983bd1196230c48188bb01920ecc2cd83ad0a29013604980550152162426c802500e610bc7e2806f01c21394023808102f205c2023c0fd01de0512022c093008a015402080a9251e05d404340458926156c02f80570a4a16240128093006635ac339806f0ed258a40459015200e3ef2018c00d09b2186ca148021008a226c8cf961d024a00c4249811102ae4a3c2ad8147008240f41bb8fe48063003426c94291136467cb0e8895117601142db872f012600b402a80a9076e008e28a819300165cea006c4d90056024c01885b704ae50a4010889522ae0114006805500fa02a40a38047009a008c801404da9a624cc76440478056124c088900329a64162006d429113e202c0108257007e00ac0fd80b72862004c0068493022201ac07d9002808b015c0be802d00a900c601580312036015c0be8edb006f02dc02a40318056024c01880550152051cb308fc2806300ac0298fc2805b02dc0094019813e004e004802b003219f4009802d00da024c01b84910316019402286ad001e08dc0d780471e0600c4785404780d22e843918016808b00dc0dc85230056002400c818b005a004c78b8f051e4613a40074037801200ac0168013006e3c5c03a8f04806f00240158045052a00cc0098019005a016c35680471e0e3c646878d0b00a2013403480372c9618cc31a8785114622ac44b880b088a01aca7b80f31235011e01993230582491c0308ed702ca06a2022c013003200b404980ad008a003c0c6804700c319f4019862d0582469c7818ec5013a225202ec0e5017e02b2028cf0725ce3c7a016c02d00c205f400780511e323b342c496cf1d710146007802d00e20304030817d0032004c3548047019e16bc2e8805109fe55240e384d918b5011e3168f171d96586cb13402d802601840be80190cfa06ea00cc019035601c40a3806102fa3b3cb308eba8033004c00c800f1ad6589c26c8089046e227444d915f0b0a467c03f973b002d0066784800f2c4e136411b889b22be467c783973b07f9004e01980250032069c016800f0a4a1624b1384d90ce6226c3ad919f0026011c7848151029a05bc03b832b1e0e0ff42cc854c808f4c9c1d684671e4a5cec3b08f288027003c00c802d2c4e226c8cf8895117600cc2c485250ce61d6c26c849f0026119c0aa4013812601747838491031602e4023804f196a3c2c048861d002501761fe86a92d6a1664518402d80323c0c030932708ce05f478c973b1d92005c2958761001e00cc2c78672803300cc0128093005a0534007805d00ea589c26c889d113616148cf807700fe005c04580191d92014c75a40198b32000c00c407f9e32003c1de83530a4614ac128814b0106539476440778922062c08380b916f2148c19785870ce6183c3ad9460805b11340168089001d00b601680759ad6003a016c02d1e32003c9918edb2c4e2f6444e8ec90b0a42140b280a0805b12440c5800f005a161c24880330c7a06e42918d6b002e) (ReplayFast.packedGroup 4 0x51c76696d31d71001e0018001005600940498007013e015403e80a90182002c00480e1008e006c040400980aa05f4000802b0012034c82b958f1f69002601580010016024c02a816b0072009402f8009025e056c03d929d024e095484b400b805e36fa004c05502fa002406840078006136401c80010896226c8cf8007013e0004015805502fa415c2818fb48013024c02e805f004a015403d817d1ab2056a003c03909b2112c44d919f00560094049812f26a64bb404f81271b7e095484b805f00ba007a001c0010126000c2d580070012413c006800f00160154054814726ba3fe2006c001000e0024025904e8017000400380b70251002602b817d0012003a003c021013e024c015800300aa00140b580a902fa030402f81b9075e3e242e1807b0086032c36686d10a71000e00180010126001c7fc927f001e0024054817d028e59848274009806e04a2003c0032382001c005817c800f000c8e080190316024c02a80a9028e001c7fe966120a5001e0498055015203040a380432382003c0038d3f0349001e0159661080e412a001c0010056024c001800700120154054817d028e0034002801d0b660054087935d01f1008e24886370076035a00ac003001200ac000805502fa024c0548147001a001400e80070b660bcc00780a70239))) (q (ReplayFast.packedGroup 3 0x443c5c78f208013000c0008007005601540be8005012612440c5804f0022008c17980a9028e01f414a80090b1e002c006859b0a2a036c75a96611d91003626c800d007a3ad42178eb0801b4a7437d94be8017163c26c80392aba2abc44e890300164a74a5f813d2082416423884750d6e399a005c1350b36145406d8fb28013005c0048f291e160ecc9ba93ea8013162426c8b8f155e4122003c01905e6000600180010056001c24980570ab6009c00480332c4e4a7444d9057063e4002004c0570926024c02a807d008202a48a980c1047a090401483950215001e00180010056024c00380131e3201542c480a902fa) (q (ReplayFast.packedGroup 1 0x2a40be8011028e06bc01182f30012002c00680a51e0a3c5c39b8f22801b1364006801700c64152006c4d90b122e3c821911128ae507c07a400ba25a) (ReplayFast.packedGroup 0 0x2b0126000c00084910316013c0038055000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38647 : (runProg 6 (evenMask 217) (s38647,get4 s38647 0) p38647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h46 h74 h80 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u46 (R u37 (R u34 Z1910 34) 37) 46)
  have u40 := (R u104 Z2011 104)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s38647 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,(R Z7284 u74 74),(R u1 Z3 1)⟩,⟨Z1005,Z4552,Z1005,Z1005⟩,⟨(R u91 Z1585 91),Z5735,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2665,Z6736,Z2665,Z2665⟩⟩,⟨⟨(R Z192 u72 72),Z3603,(R Z7532 u108 108),(R Z192 u72 72)⟩,⟨Z1133,(R Z5043 u120 120),Z1133,Z1133⟩,⟨(R u101 Z1892 101),Z5850,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2813,Z6876,Z2813,Z2813⟩⟩,⟨⟨(R Z590 u16 16),Z3823,(R Z7777 u108 108),(R Z590 u16 16)⟩,⟨Z1307,Z5177,Z1307,Z1307⟩,⟨(R Z2220 u108 108),Z6081,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2977 121),(R Z7002 u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z819 80),Z4208,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u85 Z1493 85),Z5448,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2431,Z6474,Z2431,Z2431⟩,⟨(R Z3210 u110 110),Z7126,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3394,Z7318,(R u65 Z27 65)⟩,⟨Z1028,Z4616,Z1028,Z1028⟩,⟨(R u80 Z1635 80),(R Z5760 u36 36),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2694 u120 120),(R Z6760 u74 74),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u8 Z309 8),Z3642,Z7563,(R u8 Z309 8)⟩,⟨(R u85 Z1177 85),Z5089,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1973 37),Z5955,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2856 u120 120),Z6897,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z669 u69 69),Z3861,(R Z7828 u108 108),(R Z669 u69 69)⟩,⟨(R u27 Z1374 27),(R Z5258 u36 36),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2249 u36 36),(R Z6103 u74 74),(R Z2249 u36 36),(R Z2249 u36 36)⟩,⟨Z3066,Z7032,Z3066,Z3066⟩⟩,⟨⟨Z888,Z4296,Z888,Z888⟩,⟨Z1514,(R Z5477 u120 120),Z1514,Z1514⟩,⟨(R u121 Z2516 121),Z6532,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3263,Z7168,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,Z7365,(R u65 Z62 65)⟩,⟨(R u85 Z1072 85),Z4692,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5786 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2740 101),(R Z6799 u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3729,(R Z7669 u108 108),(R u1 Z411 1)⟩,⟨Z1202,Z5116,Z1202,Z1202⟩,⟨(R (R u104 (R Z2060 u72 72) 104) u120 120),Z5996,(R (R u104 (R Z2060 u72 72) 104) u120 120),(R (R u104 (R Z2060 u72 72) 104) u120 120)⟩,⟨(R u57 Z2929 57),Z6920,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z705,Z3888,Z705,Z705⟩,⟨Z1394,Z5367,Z1394,Z1394⟩,⟨(R u46 Z2339 46),(R Z6218 u74 74),(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R u57 Z3106 57),Z7054,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z920,Z4404,Z920,Z920⟩,⟨Z1533,(R Z5555 u120 120),Z1533,Z1533⟩,⟨Z2580,Z6682,Z2580,Z2580⟩,⟨Z3279,(R (R Z7208 u74 74) u108 108),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,Z7394,(R u65 Z127 65)⟩,⟨Z1113,Z4982,Z1113,Z1113⟩,⟨Z1814,Z5806,Z1814,Z1814⟩,⟨(R Z2777 u38 38),Z6835,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u27 Z531 27),Z3778,Z7704,(R u27 Z531 27)⟩,⟨Z1229,(R Z5152 u36 36),Z1229,Z1229⟩,⟨(R u46 (R u34 Z2135 34) 46),Z6031,(R u46 (R u34 Z2135 34) 46),(R u46 (R u34 Z2135 34) 46)⟩,⟨(R u121 Z2945 121),Z6957,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z759 80),Z4128,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1426 91),Z5397,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,Z6358,Z2404,Z2404⟩,⟨(R u46 Z3172 46),Z7092,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R u27 Z941 27),Z4480,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1550,Z5673,Z1550,Z1550⟩,⟨Z2639,Z6713,Z2639,Z2639⟩,⟨Z3303,(R Z7244 u74 74),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3355,(R Z7288 u74 74),(R u1 Z8 1)⟩,⟨Z1012,(R Z4572 u36 36),Z1012,Z1012⟩,⟨(R u91 Z1592 91),(R Z5747 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2672 u36 36),Z6743,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3615,Z7537,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1137,Z5066,Z1137,Z1137⟩,⟨(R u101 Z1898 101),(R Z5857 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2827,Z6880,Z2827,Z2827⟩⟩,⟨⟨Z618,Z3830,Z7788,Z618⟩,⟨Z1331,Z5182,Z1331,Z1331⟩,⟨Z2226,Z6088,Z2226,Z2226⟩,⟨(R u121 Z2981 121),Z7007,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z826 80),Z4236,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1502,Z5461,Z1502,Z1502⟩,⟨(R u46 Z2436 46),Z6485,(R u46 Z2436 46),(R u46 Z2436 46)⟩,⟨Z3232,Z7142,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3413,(R Z7336 u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨Z1032,Z4640,Z1032,Z1032⟩,⟨Z1643,(R Z5773 u36 36),Z1643,Z1643⟩,⟨(R Z2699 u120 120),Z6765,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3649,(R Z7636 u108 108),(R (R Z348 u69 69) u72 72)⟩,⟨Z1182,Z5093,Z1182,Z1182⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5959,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2863,(R Z6901 u74 74),Z2863,Z2863⟩⟩,⟨⟨Z677,Z3866,(R Z7832 u108 108),Z677⟩,⟨(R u91 Z1380 91),(R Z5299 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6124,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨Z3074,Z7036,Z3074,Z3074⟩⟩,⟨⟨Z901,Z4312,Z901,Z901⟩,⟨Z1518,Z5485,Z1518,Z1518⟩,⟨Z2537,Z6594,Z2537,Z2537⟩,⟨Z3267,Z7172,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z7369,Z88⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4708,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),Z5790,(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨Z2753,Z6804,Z2753,Z2753⟩⟩,⟨⟨Z471,Z3746,Z7678,Z471⟩,⟨(R u8 Z1207 8),Z5127,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u57 Z2067 57),Z6016,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2933 121),Z6927,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z739,Z4072,Z739,Z739⟩,⟨(R u27 Z1398 27),(R Z5377 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 Z2348 46),(R Z6225 u74 74),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R u121 Z3132 121),(R Z7061 u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z924,Z4420,Z924,Z924⟩,⟨Z1538,Z5592,Z1538,Z1538⟩,⟨(R Z2590 u98 98),Z6690,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3283,(R Z7213 u74 74),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3570,(R Z7505 u108 108),(R u8 Z158 8)⟩,⟨(R Z1119 u21 21),(R Z5015 u36 36),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u104 Z1851 104),(R Z5813 u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2788,(R Z6849 u108 108),Z2788,Z2788⟩⟩,⟨⟨(R u91 Z548 91),Z3787,(R Z7716 u108 108),(R u91 Z548 91)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5158,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6038,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2949 57),(R Z6975 u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z766,Z4148,Z766,Z766⟩,⟨(R u91 Z1430 91),Z5403,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2411,Z6382,Z2411,Z2411⟩,⟨(R u46 Z3178 46),Z7109,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u91 Z967 91),Z4504,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1554 27),(R Z5703 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2645,Z6719,Z2645,Z2645⟩,⟨(R Z3312 u120 120),(R (R Z7258 u74 74) u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R Z7292 u74 74),(R u1 Z15 1)⟩,⟨Z1016,(R Z4588 u36 36),Z1016,Z1016⟩,⟨Z1606,Z5751,Z1606,Z1606⟩,⟨Z2677,Z6747,Z2677,Z2677⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3619,(R Z7550 u108 108),(R (R Z294 u69 69) u72 72)⟩,⟨Z1141,Z5072,Z1141,Z1141⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z5865 u120 120),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2832,(R Z6884 u74 74),Z2832,Z2832⟩⟩,⟨⟨Z643,Z3837,Z7793,Z643⟩,⟨Z1355,(R Z5188 u120 120),Z1355,Z1355⟩,⟨Z2233,Z6092,Z2233,Z2233⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7019 u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z830,Z4252,Z830,Z830⟩,⟨Z1506,(R Z5467 u36 36),Z1506,Z1506⟩,⟨(R (R Z2460 u16 16) u40 40),Z6491,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,⟨Z3246,(R Z7155 u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,Z7341,(R u1 Z38 1)⟩,⟨Z1036,(R Z4657 u120 120),Z1036,Z1036⟩,⟨(R u80 Z1648 80),(R Z5777 u36 36),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u37 Z2708 37),Z6774,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u8 Z354 8),Z3665,Z7641,(R u8 Z354 8)⟩,⟨(R u85 Z1187 85),Z5099,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1997 101),Z5974,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2870,(R Z6908 u74 74),Z2870,Z2870⟩⟩,⟨⟨(R u46 Z681 46),Z3875,Z7846,(R u46 Z681 46)⟩,⟨(R u91 Z1385 91),Z5329,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2316 101),Z6154,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3093,(R Z7042 u74 74),Z3093,Z3093⟩⟩,⟨⟨Z907,Z4348,Z907,Z907⟩,⟨Z1525,(R Z5503 u120 120),Z1525,Z1525⟩,⟨Z2554,(R Z6642 u108 108),Z2554,Z2554⟩,⟨Z3271,(R (R Z7181 u74 74) u108 108),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3509,(R Z7381 u108 108),(R u1 Z103 1)⟩,⟨Z1095,Z4724,Z1095,Z1095⟩,⟨(R (R Z1787 u33 33) u36 36),Z5795,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2760,(R Z6822 u108 108),Z2760,Z2760⟩⟩,⟨⟨Z480,Z3752,Z7682,Z480⟩,⟨(R u8 Z1215 8),(R Z5134 u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u121 Z2102 121),Z6020,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2937 121),Z6931,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4092,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1402 27),Z5382,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z6266 u108 108),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R u121 Z3142 121),Z7066,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z929,Z4436,Z929,Z929⟩,⟨Z1542,(R Z5616 u36 36),Z1542,Z1542⟩,⟨Z2594,Z6696,Z2594,Z2594⟩,⟨Z3289,(R (R Z7231 u74 74) u108 108),Z3289,Z3289⟩⟩⟩,⟨⟨⟨Z177,Z3579,Z7510,Z177⟩,⟨(R u85 Z1125 85),Z5022,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1879 37),Z5820,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2800 u120 120),Z6855,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3813,Z7725,(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5163,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2171,Z6054,Z2171,Z2171⟩,⟨(R u57 Z2953 57),Z6980,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z804 80),Z4168,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1470,(R Z5408 u120 120),Z1470,Z1470⟩,⟨Z2416,Z6394,Z2416,Z2416⟩,⟨Z3193,Z7115,Z3193,Z3193⟩⟩,⟨⟨(R u91 Z979 91),Z4520,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1564 27),(R Z5716 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2649,Z6726,Z2649,Z2649⟩,⟨(R Z3316 u120 120),(R Z7263 u74 74),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R Z7313 u108 108),(R u65 Z22 65)⟩,⟨Z1022,Z4604,Z1022,Z1022⟩,⟨(R Z1629 u16 16),(R Z5755 u36 36),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2687,(R Z6753 u74 74),Z2687,Z2687⟩⟩,⟨⟨(R Z298 u69 69),Z3635,Z7559,(R Z298 u69 69)⟩,⟨(R Z1169 u21 21),Z5083,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1969 37),Z5872,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2852,Z6890,Z2852,Z2852⟩⟩,⟨⟨Z660,Z3854,(R Z7824 u108 108),Z660⟩,⟨(R u27 Z1363 27),Z5192,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2242,Z6096,Z2242,Z2242⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7028,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4268,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1510,(R Z5472 u36 36),Z1510,Z1510⟩,⟨(R u104 (R u80 Z2481 80) 104),Z6525,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3258,Z7164,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3443,Z7349,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1040,Z4676,Z1040,Z1040⟩,⟨(R u80 Z1652 80),(R Z5782 u36 36),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u101 Z2732 101),Z6778,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3697,Z7656,(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1193,Z5108,Z1193,Z1193⟩,⟨(R u104 Z2042 104),Z5982,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2881,(R Z6914 u74 74),Z2881,Z2881⟩⟩,⟨⟨(R u46 Z691 46),Z3883,Z7850,(R u46 Z691 46)⟩,⟨(R u91 Z1390 91),Z5350,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2325 u110 110),Z6164,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R Z3101 u108 108),(R Z7049 u74 74),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z911,Z4368,Z911,Z911⟩,⟨Z1529,(R Z5542 u36 36),Z1529,Z1529⟩,⟨Z2563,(R Z6652 u108 108),Z2563,Z2563⟩,⟨Z3275,(R Z7187 u74 74),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3531,Z7390,(R u65 Z117 65)⟩,⟨Z1109,(R Z4956 u36 36),Z1109,Z1109⟩,⟨Z1801,Z5800,Z1801,Z1801⟩,⟨Z2768,Z6827,Z2768,Z2768⟩⟩,⟨⟨Z484,Z3762,(R Z7698 u108 108),Z484⟩,⟨(R u8 Z1220 8),Z5139,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u46 (R u34 Z2128 34) 46),Z6026,(R u46 (R u34 Z2128 34) 46),(R u46 (R u34 Z2128 34) 46)⟩,⟨(R u121 Z2941 121),(R Z6952 u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4112,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1422 91),Z5387,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2389,Z6284,Z2389,Z2389⟩,⟨Z3155,Z7086,Z3155,Z3155⟩⟩,⟨⟨Z933,(R Z4456 u120 120),Z933,Z933⟩,⟨Z1546,Z5660,Z1546,Z1546⟩,⟨Z2616,Z6702,Z2616,Z2616⟩,⟨Z3296,(R Z7236 u74 74),Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z187,Z3595,Z7518,Z187⟩,⟨(R u85 Z1129 85),Z5027,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5841,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2804,(R Z6867 u108 108),Z2804,Z2804⟩⟩,⟨⟨Z574,Z3818,Z7729,Z574⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5172,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2207,Z6066,Z2207,Z2207⟩,⟨(R u121 Z2973 121),Z6987,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4188,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u85 Z1481 85),Z5431,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2424,Z6458,Z2424,Z2424⟩,⟨(R Z3205 u110 110),(R Z7121 u108 108),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z989,Z4536,Z989,Z989⟩,⟨(R u27 Z1571 27),Z5722,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2656,Z6730,Z2656,Z2656⟩,⟨Z3322,(R (R Z7275 u74 74) u108 108),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3341,(R Z7285 u74 74),(R u1 Z4 1)⟩,⟨Z1008,(R Z4553 u36 36),Z1008,Z1008⟩,⟨(R u91 Z1586 91),Z5737,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2668 u36 36),Z6737,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z193 u72 72),Z3604,Z7534,(R Z193 u72 72)⟩,⟨Z1134,Z5056,Z1134,Z1134⟩,⟨(R u101 Z1894 101),Z5851,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2815,Z6877,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z596 80),Z3824,(R Z7779 u108 108),(R u80 Z596 80)⟩,⟨Z1324,(R Z5179 u120 120),Z1324,Z1324⟩,⟨(R Z2221 u108 108),Z6082,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2978 121),Z7004,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z822 80),Z4212,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1496,(R Z5454 u36 36),Z1496,Z1496⟩,⟨Z2432,Z6476,Z2432,Z2432⟩,⟨Z3211,Z7127,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3395,Z7319,(R u65 Z31 65)⟩,⟨Z1029,Z4620,Z1029,Z1029⟩,⟨(R u80 Z1640 80),(R Z5761 u36 36),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2695 u120 120),(R Z6761 u74 74),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z326,Z3644,Z7564,Z326⟩,⟨(R u85 Z1178 85),Z5090,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1974 37),Z5956,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2857 u120 120),Z6898,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z670 u69 69),Z3862,(R Z7829 u108 108),(R Z670 u69 69)⟩,⟨(R u27 Z1377 27),(R Z5268 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,Z6114,Z2276,Z2276⟩,⟨Z3069,Z7033,Z3069,Z3069⟩⟩,⟨⟨Z894,(R Z4300 u120 120),Z894,Z894⟩,⟨Z1515,Z5478,Z1515,Z1515⟩,⟨(R u121 Z2519 121),Z6588,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3264,Z7169,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,Z7366,(R u65 Z64 65)⟩,⟨(R u85 Z1077 85),(R Z4696 u120 120),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z5787 u36 36),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6801,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3742,(R Z7670 u108 108),(R u65 Z443 65)⟩,⟨Z1203,Z5121,Z1203,Z1203⟩,⟨(R (R u104 (R Z2061 u72 72) 104) u120 120),(R Z6002 u108 108),(R (R u104 (R Z2061 u72 72) 104) u120 120),(R (R u104 (R Z2061 u72 72) 104) u120 120)⟩,⟨(R u121 Z2930 121),Z6921,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 Z711 80),Z3891,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u27 Z1395 27),(R Z5369 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 Z2341 46),(R Z6220 u74 74),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u57 Z3110 57),Z7056,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z921,(R Z4408 u120 120),Z921,Z921⟩,⟨Z1534,(R Z5568 u120 120),Z1534,Z1534⟩,⟨Z2585,Z6684,Z2585,Z2585⟩,⟨Z3280,(R Z7210 u74 74),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,Z7395,(R u65 Z129 65)⟩,⟨Z1114,Z4988,Z1114,Z1114⟩,⟨Z1815,(R Z5807 u120 120),Z1815,Z1815⟩,⟨(R Z2778 u38 38),Z6836,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z541 91),Z3780,(R Z7713 u108 108),(R u91 Z541 91)⟩,⟨Z1232,(R (R Z5153 u36 36) u120 120),Z1232,Z1232⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z6032,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨Z2946,Z6958,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z760 80),Z4136,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1427 91),(R Z5399 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2406,Z6368,Z2406,Z2406⟩,⟨Z3173,Z7093,Z3173,Z3173⟩⟩,⟨⟨(R u27 Z945 27),Z4484,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1551,Z5677,Z1551,Z1551⟩,⟨Z2641,(R Z6714 u74 74),Z2641,Z2641⟩,⟨Z3306,(R Z7245 u74 74),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3359,(R Z7289 u74 74),(R u1 Z9 1)⟩,⟨Z1013,(R (R Z4576 u36 36) u120 120),Z1013,Z1013⟩,⟨(R u91 Z1596 91),(R Z5748 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2673 u36 36),Z6744,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z247,Z3616,(R Z7547 u108 108),Z247⟩,⟨Z1138,Z5067,Z1138,Z1138⟩,⟨(R u101 Z1899 101),(R Z5858 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2829,Z6881,Z2829,Z2829⟩⟩,⟨⟨Z621,Z3832,Z7789,Z621⟩,⟨Z1344,(R Z5183 u120 120),Z1344,Z1344⟩,⟨Z2227,Z6089,Z2227,Z2227⟩,⟨(R u121 Z2982 121),Z7008,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4240 u120 120),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1503,Z5463,Z1503,Z1503⟩,⟨(R u46 Z2438 46),Z6486,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3233,Z7144,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z35,Z3415,Z7338,Z35⟩,⟨Z1033,Z4644,Z1033,Z1033⟩,⟨(R u80 Z1644 80),(R Z5774 u36 36),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2700,Z6767,Z2700,Z2700⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3651,Z7638,(R (R Z349 u69 69) u72 72)⟩,⟨Z1183,Z5095,Z1183,Z1183⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5960,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2864,(R Z6903 u74 74),Z2864,Z2864⟩⟩,⟨⟨(R u46 Z678 46),Z3868,Z7843,(R u46 Z678 46)⟩,⟨(R u91 Z1381 91),Z5321,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z6144 u108 108),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3075,(R Z7037 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z904,Z4320,Z904,Z904⟩,⟨Z1519,(R Z5490 u120 120),Z1519,Z1519⟩,⟨Z2541,(R Z6634 u108 108),Z2541,Z2541⟩,⟨Z3268,(R Z7176 u74 74),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,(R Z7378 u108 108),(R u1 Z89 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4712 u120 120),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z5792 u120 120),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2755,Z6805,Z2755,Z2755⟩⟩,⟨⟨Z472,Z3747,Z7679,Z472⟩,⟨(R u8 Z1209 8),Z5129,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2086 u33 33),Z6017,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u121 Z2934 121),Z6928,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z742,Z4076,Z742,Z742⟩,⟨(R u27 Z1399 27),(R (R Z5378 u36 36) u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z6226 u74 74),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R u121 Z3136 121),Z7063,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z925,Z4424,Z925,Z925⟩,⟨Z1539,(R Z5598 u36 36),Z1539,Z1539⟩,⟨(R Z2591 u98 98),Z6692,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3284,(R Z7214 u74 74),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3572,Z7507,(R Z165 u36 36)⟩,⟨(R u85 Z1122 85),(R (R Z5017 u36 36) u120 120),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1854,Z5814,Z1854,Z1854⟩,⟨Z2796,Z6851,Z2796,Z2796⟩⟩,⟨⟨(R u91 Z550 91),Z3799,(R Z7717 u108 108),(R u91 Z550 91)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5159,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R (R Z2168 u74 74) u98 98) u110 110),Z6040,(R (R (R Z2168 u74 74) u98 98) u110 110),(R (R (R Z2168 u74 74) u98 98) u110 110)⟩,⟨(R u57 Z2950 57),Z6977,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z768,(R Z4152 u36 36),Z768,Z768⟩,⟨Z1446,(R Z5404 u120 120),Z1446,Z1446⟩,⟨Z2412,Z6384,Z2412,Z2412⟩,⟨Z3180,(R Z7111 u108 108),Z3180,Z3180⟩⟩,⟨⟨(R u91 Z971 91),Z4508,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1558 27),(R Z5708 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2646,Z6720,Z2646,Z2646⟩,⟨Z3313,(R Z7260 u74 74),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3376,Z7308,(R (R u1 Z18 1) u33 33)⟩,⟨Z1018,Z4592,Z1018,Z1018⟩,⟨Z1621,Z5752,Z1621,Z1621⟩,⟨Z2681,(R Z6748 u74 74),Z2681,Z2681⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3620,(R Z7551 u108 108),(R (R Z295 u69 69) u72 72)⟩,⟨Z1147,Z5079,Z1147,Z1147⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z5869 u120 120),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2845,Z6885,Z2845,Z2845⟩⟩,⟨⟨Z644,Z3839,Z7794,Z644⟩,⟨(R Z1356 u74 74),(R Z5189 u120 120),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2235,Z6093,Z2235,Z2235⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7020 u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4256,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1507,(R (R Z5469 u36 36) u120 120),Z1507,Z1507⟩,⟨(R u104 Z2469 104),(R Z6506 u108 108),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3247,(R Z7156 u108 108),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3434,Z7342,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1037,(R Z4660 u120 120),Z1037,Z1037⟩,⟨(R u80 Z1649 80),(R Z5778 u36 36),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u37 Z2712 37),Z6775,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u8 Z356 8),Z3666,Z7642,(R u8 Z356 8)⟩,⟨(R u85 Z1188 85),Z5100,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1998 101),Z5975,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2872,(R (R Z6910 u74 74) u108 108),Z2872,Z2872⟩⟩,⟨⟨Z688,Z3879,Z7847,Z688⟩,⟨(R u91 Z1387 91),(R Z5336 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2317 101),Z6156,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3096,(R Z7044 u74 74),Z3096,Z3096⟩⟩,⟨⟨Z908,(R Z4356 u120 120),Z908,Z908⟩,⟨Z1526,(R Z5504 u120 120),Z1526,Z1526⟩,⟨(R u34 Z2557 34),(R Z6644 u108 108),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3272,(R Z7183 u74 74),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3510,(R Z7382 u108 108),(R u1 Z104 1)⟩,⟨Z1106,Z4728,Z1106,Z1106⟩,⟨(R (R Z1788 u33 33) u36 36),Z5796,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2762,Z6824,Z2762,Z2762⟩⟩,⟨⟨Z481,Z3754,Z7683,Z481⟩,⟨(R u8 Z1217 8),Z5135,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u121 Z2106 121),Z6021,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2938 121),Z6947,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4100,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1403 27),Z5383,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6274,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R u121 Z3143 121),Z7067,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z930,Z4440,Z930,Z930⟩,⟨Z1543,Z5618,Z1543,Z1543⟩,⟨Z2597,Z6698,Z2597,Z2597⟩,⟨Z3291,(R Z7233 u74 74),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z181,Z3589,Z7511,Z181⟩,⟨(R u85 Z1126 85),Z5023,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1880 37),(R Z5824 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2801 u120 120),(R Z6864 u108 108),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3814,Z7726,(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5164,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2172,Z6055,Z2172,Z2172⟩,⟨(R u57 Z2954 57),Z6981,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4176 u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1472 u21 21),Z5409,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2418,Z6396,Z2418,Z2418⟩,⟨Z3197,Z7116,Z3197,Z3197⟩⟩,⟨⟨(R u91 Z980 91),Z4524,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1565 27),Z5718,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2651,Z6727,Z2651,Z2651⟩,⟨Z3317,(R Z7264 u74 74),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,Z7315,(R u65 Z23 65)⟩,⟨Z1025,(R Z4605 u120 120),Z1025,Z1025⟩,⟨(R Z1630 u16 16),(R (R Z5757 u36 36) u120 120),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2688,(R Z6755 u74 74),Z2688,Z2688⟩⟩,⟨⟨Z300,Z3637,Z7560,Z300⟩,⟨Z1173,(R Z5084 u120 120),Z1173,Z1173⟩,⟨(R u37 Z1970 37),Z5942,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2853 u120 120),Z6892,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z665 u69 69),Z3858,(R Z7825 u108 108),(R Z665 u69 69)⟩,⟨(R u27 Z1364 27),(R Z5204 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2244 u36 36),Z6098,(R Z2244 u36 36),(R Z2244 u36 36)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7029,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4272,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1511,Z5473,Z1511,Z1511⟩,⟨(R u57 Z2490 57),Z6526,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3259,Z7165,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3445,Z7350,(R u1 Z43 1)⟩,⟨Z1041,(R Z4680 u120 120),Z1041,Z1041⟩,⟨Z1654,(R (R Z5783 u36 36) u120 120),Z1654,Z1654⟩,⟨(R u101 Z2734 101),Z6794,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3699,Z7657,(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1194,Z5109,Z1194,Z1194⟩,⟨(R u104 Z2048 104),Z5983,(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R Z2884 u40 40),(R Z6915 u74 74),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R Z692 u16 16),Z3884,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u91 Z1391 91),Z5357,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 Z2332 46),(R Z6186 u74 74),(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R Z3102 u108 108),(R Z7050 u74 74),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z913,Z4380,Z913,Z913⟩,⟨Z1530,(R Z5550 u36 36),Z1530,Z1530⟩,⟨Z2568,Z6676,Z2568,Z2568⟩,⟨Z3276,(R Z7203 u74 74),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3539,Z7391,(R u65 Z118 65)⟩,⟨Z1110,Z4957,Z1110,Z1110⟩,⟨Z1811,(R Z5803 u120 120),Z1811,Z1811⟩,⟨Z2771,Z6830,Z2771,Z2771⟩⟩,⟨⟨Z485,Z3763,Z7700,Z485⟩,⟨(R u8 Z1221 8),Z5146,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u46 Z2130 46),Z6028,(R u46 Z2130 46),(R u46 Z2130 46)⟩,⟨(R u121 Z2942 121),Z6954,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4116,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1423 91),Z5388,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,Z6285,Z2392,Z2392⟩,⟨Z3158,(R Z7088 u108 108),Z3158,Z3158⟩⟩,⟨⟨Z934,Z4460,Z934,Z934⟩,⟨Z1547,(R Z5663 u36 36),Z1547,Z1547⟩,⟨Z2626,Z6704,Z2626,Z2626⟩,⟨Z3297,(R Z7237 u74 74),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3596,Z7519,(R Z188 u72 72)⟩,⟨(R u85 Z1130 85),Z5029,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1889 101),(R Z5847 u120 120),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2805 u120 120),(R Z6868 u108 108),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z580,Z3820,Z7730,Z580⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5174 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2209,Z6068,Z2209,Z2209⟩,⟨(R u121 Z2974 121),Z6988,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z813 80),Z4192,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u85 Z1482 85),Z5432,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2427,Z6460,Z2427,Z2427⟩,⟨(R Z3207 u110 110),Z7123,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z1001,(R Z4540 u120 120),Z1001,Z1001⟩,⟨(R u27 Z1572 27),Z5723,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2658,(R Z6731 u74 74),Z2658,Z2658⟩,⟨Z3326,(R (R Z7276 u74 74) u108 108),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R Z7286 u74 74),(R u1 Z5 1)⟩,⟨Z1010,(R Z4556 u36 36),Z1010,Z1010⟩,⟨(R u91 Z1590 91),(R Z5739 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2670 u36 36),Z6739,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3613,Z7535,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1135,Z5064,Z1135,Z1135⟩,⟨(R u101 Z1895 101),(R Z5853 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2817,Z6878,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z608 80),Z3828,(R Z7780 u108 108),(R u80 Z608 80)⟩,⟨Z1329,Z5180,Z1329,Z1329⟩,⟨Z2222,Z6084,Z2222,Z2222⟩,⟨(R u121 Z2979 121),Z7005,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4220,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1500,Z5458,Z1500,Z1500⟩,⟨Z2433,Z6478,Z2433,Z2433⟩,⟨Z3219,(R Z7138 u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3397,Z7332,(R u65 Z32 65)⟩,⟨Z1030,Z4628,Z1030,Z1030⟩,⟨Z1641,(R Z5763 u36 36),Z1641,Z1641⟩,⟨(R Z2696 u120 120),(R Z6762 u74 74),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z343,Z3645,Z7566,Z343⟩,⟨Z1180,Z5091,Z1180,Z1180⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5957,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2860,Z6899,Z2860,Z2860⟩⟩,⟨⟨Z671,Z3863,(R Z7830 u108 108),Z671⟩,⟨(R u91 Z1378 91),(R Z5276 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6116,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3072,Z7034,Z3072,Z3072⟩⟩,⟨⟨Z896,Z4304,Z896,Z896⟩,⟨Z1516,Z5479,Z1516,Z1516⟩,⟨(R u121 Z2525 121),Z6592,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3265,Z7170,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3465,Z7367,(R u65 Z67 65)⟩,⟨(R u85 Z1083 85),Z4700,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R Z5788 u36 36),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6802,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3743,(R Z7671 u108 108),(R u65 Z450 65)⟩,⟨(R u8 Z1204 8),(R Z5123 u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R u104 (R Z2062 u72 72) 104) u120 120),(R Z6004 u108 108),(R (R u104 (R Z2062 u72 72) 104) u120 120),(R (R u104 (R Z2062 u72 72) 104) u120 120)⟩,⟨(R u121 Z2931 121),Z6923,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z722 u74 74) u110 110),Z4052,(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨(R u27 Z1396 27),(R Z5373 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 Z2342 46),(R Z6222 u74 74),(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u57 Z3112 57),Z7057,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z922,Z4412,Z922,Z922⟩,⟨Z1536,(R Z5581 u120 120),Z1536,Z1536⟩,⟨(R Z2588 u98 98),Z6686,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3281,(R Z7211 u74 74),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3568,Z7501,(R u65 Z130 65)⟩,⟨Z1115,(R Z5002 u36 36),Z1115,Z1115⟩,⟨Z1817,(R Z5811 u120 120),Z1817,Z1817⟩,⟨(R Z2779 u38 38),Z6837,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u91 Z544 91),Z3784,(R Z7714 u108 108),(R u91 Z544 91)⟩,⟨Z1238,(R Z5154 u36 36),Z1238,Z1238⟩,⟨(R (R (R (R Z2165 u74 74) u98 98) u108 108) u110 110),(R Z6034 u74 74),(R (R (R (R Z2165 u74 74) u98 98) u108 108) u110 110),(R (R (R (R Z2165 u74 74) u98 98) u108 108) u110 110)⟩,⟨(R u57 Z2947 57),Z6971,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z761,Z4140,Z761,Z761⟩,⟨(R u91 Z1428 91),Z5400,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2407,(R Z6374 u108 108),Z2407,Z2407⟩,⟨(R u46 Z3174 46),Z7094,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R u27 Z954 27),Z4492,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1552,Z5678,Z1552,Z1552⟩,⟨Z2642,Z6715,Z2642,Z2642⟩,⟨Z3309,(R Z7246 u74 74),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3372,(R Z7290 u74 74),(R u1 Z10 1)⟩,⟨Z1014,(R Z4580 u36 36),Z1014,Z1014⟩,⟨(R u91 Z1597 91),(R Z5749 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2675,Z6745,Z2675,Z2675⟩⟩,⟨⟨(R u8 Z261 8),Z3617,(R Z7548 u108 108),(R u8 Z261 8)⟩,⟨Z1139,(R Z5069 u120 120),Z1139,Z1139⟩,⟨(R u101 Z1901 101),Z5860,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2830,Z6882,Z2830,Z2830⟩⟩,⟨⟨Z640,Z3833,Z7790,Z640⟩,⟨Z1351,Z5184,Z1351,Z1351⟩,⟨Z2229,Z6090,Z2229,Z2229⟩,⟨Z2999,(R Z7017 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4244,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1504,(R Z5464 u36 36),Z1504,Z1504⟩,⟨Z2441,Z6488,Z2441,Z2441⟩,⟨Z3234,(R Z7153 u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3417,Z7339,(R u1 Z36 1)⟩,⟨Z1034,Z4648,Z1034,Z1034⟩,⟨(R u80 Z1646 80),(R (R Z5775 u36 36) u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u37 Z2703 37),Z6768,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3661,Z7639,(R (R Z350 u69 69) u72 72)⟩,⟨Z1184,Z5096,Z1184,Z1184⟩,⟨(R u101 Z1995 101),(R Z5962 u74 74),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2866,(R Z6905 u74 74),Z2866,Z2866⟩⟩,⟨⟨Z679,Z3873,Z7844,Z679⟩,⟨(R u91 Z1383 91),(R Z5323 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2291 37),Z6150,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3076,(R Z7039 u74 74),Z3076,Z3076⟩⟩,⟨⟨Z905,Z4328,Z905,Z905⟩,⟨Z1520,Z5492,Z1520,Z1520⟩,⟨(R u34 Z2547 34),(R Z6638 u108 108),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3269,(R Z7177 u74 74),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,(R Z7379 u108 108),(R u1 Z92 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4716 u120 120),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1765,Z5793,Z1765,Z1765⟩,⟨Z2757,Z6818,Z2757,Z2757⟩⟩,⟨⟨Z475,Z3749,Z7680,Z475⟩,⟨(R u8 Z1211 8),Z5131,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u121 Z2093 121),Z6018,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2935 121),Z6929,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z744,Z4080,Z744,Z744⟩,⟨(R u27 Z1400 27),(R Z5379 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z6230 u74 74),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R u121 Z3137 121),Z7064,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z926,Z4428,Z926,Z926⟩,⟨Z1540,Z5602,Z1540,Z1540⟩,⟨(R Z2592 u98 98),Z6693,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3285,(R Z7227 u74 74),Z3285,Z3285⟩⟩⟩,⟨⟨⟨Z175,Z3574,Z7508,Z175⟩,⟨(R u85 Z1123 85),(R Z5020 u36 36),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u104 Z1863 104),Z5815,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2797,Z6853,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z554 91),Z3810,Z7723,(R u91 Z554 91)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5161 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R (R (R (R Z2169 u74 74) u98 98) u108 108) u110 110),Z6046,(R (R (R (R Z2169 u74 74) u98 98) u108 108) u110 110),(R (R (R (R Z2169 u74 74) u98 98) u108 108) u110 110)⟩,⟨(R u57 Z2951 57),Z6978,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z770,Z4156,Z770,Z770⟩,⟨Z1447,Z5405,Z1447,Z1447⟩,⟨Z2414,Z6390,Z2414,Z2414⟩,⟨Z3186,Z7113,Z3186,Z3186⟩⟩,⟨⟨(R u91 Z973 91),Z4512,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1559 27),(R (R Z5713 u36 36) u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2647,Z6722,Z2647,Z2647⟩,⟨(R Z3314 u120 120),(R Z7261 u74 74),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,Z7309,(R u65 Z19 65)⟩,⟨Z1019,Z4597,Z1019,Z1019⟩,⟨(R Z1627 u16 16),(R Z5753 u36 36),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2682,(R Z6750 u74 74),Z2682,Z2682⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3632,Z7557,(R (R Z296 u69 69) u72 72)⟩,⟨Z1148,Z5081,Z1148,Z1148⟩,⟨(R u101 Z1941 101),(R Z5870 u120 120),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2847,Z6887,Z2847,Z2847⟩⟩,⟨⟨Z647,Z3840,Z7796,Z647⟩,⟨(R Z1357 u74 74),Z5190,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2236,Z6094,Z2236,Z2236⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7021 u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4260,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1508,(R Z5470 u36 36),Z1508,Z1508⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6522,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3251,(R Z7157 u108 108),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,(R Z7346 u108 108),(R u1 Z40 1)⟩,⟨Z1038,Z4664,Z1038,Z1038⟩,⟨Z1650,(R (R Z5779 u36 36) u120 120),Z1650,Z1650⟩,⟨(R u37 Z2714 37),Z6776,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u8 Z359 8),Z3668,(R Z7653 u108 108),(R u8 Z359 8)⟩,⟨(R u85 Z1189 85),Z5101,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1999 101),Z5976,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2874,(R Z6912 u74 74),Z2874,Z2874⟩⟩,⟨⟨(R u46 Z689 46),Z3880,Z7848,(R u46 Z689 46)⟩,⟨(R u91 Z1388 91),Z5346,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2320 101),Z6161,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3099 u108 108),(R (R Z7046 u74 74) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z909,Z4360,Z909,Z909⟩,⟨Z1527,(R Z5505 u120 120),Z1527,Z1527⟩,⟨(R u34 Z2558 34),(R Z6646 u108 108),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3273,(R Z7185 u74 74),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3512,Z7388,(R u65 Z115 65)⟩,⟨Z1107,Z4732,Z1107,Z1107⟩,⟨(R Z1791 u33 33),(R Z5798 u120 120),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2764,Z6825,Z2764,Z2764⟩⟩,⟨⟨Z482,Z3756,Z7685,Z482⟩,⟨(R u8 Z1218 8),Z5136,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u121 Z2109 121),Z6022,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2939 121),Z6948,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 Z752 80),Z4104,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1404 27),Z5384,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2382,Z6280,Z2382,Z2382⟩,⟨(R u121 Z3144 121),Z7083,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z931,Z4448,Z931,Z931⟩,⟨Z1544,Z5622,Z1544,Z1544⟩,⟨Z2600,Z6700,Z2600,Z2600⟩,⟨Z3293,(R Z7234 u74 74),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z182,Z3591,(R Z7515 u108 108),Z182⟩,⟨(R u85 Z1127 85),(R Z5025 u120 120),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1885 37),(R Z5834 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2802 u120 120),(R Z6865 u108 108),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z560,Z3816,Z7727,Z560⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5165,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2175,Z6056,Z2175,Z2175⟩,⟨(R u57 Z2955 57),Z6983,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z807 80),Z4180,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u85 Z1475 85),(R Z5412 u120 120),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2420,Z6450,Z2420,Z2420⟩,⟨Z3199,Z7117,Z3199,Z3199⟩⟩,⟨⟨(R u91 Z982 91),Z4528,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1566 27),Z5719,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2652,Z6728,Z2652,Z2652⟩,⟨Z3318,(R (R Z7273 u74 74) u108 108),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3390,Z7316,(R u65 Z25 65)⟩,⟨Z1026,(R Z4608 u120 120),Z1026,Z1026⟩,⟨(R Z1631 u16 16),(R Z5758 u36 36),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2689,(R (R Z6757 u74 74) u108 108),Z2689,Z2689⟩⟩,⟨⟨(R u8 Z305 8),Z3639,Z7561,(R u8 Z305 8)⟩,⟨(R u85 Z1175 85),Z5085,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1971 37),Z5953,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2854 u120 120),(R Z6894 u108 108),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R Z666 u69 69),Z3859,(R Z7826 u108 108),(R Z666 u69 69)⟩,⟨(R u27 Z1365 27),(R Z5212 u36 36),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2245 u36 36),Z6100,(R Z2245 u36 36),(R Z2245 u36 36)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7030,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z883,Z4280,Z883,Z883⟩,⟨Z1512,Z5474,Z1512,Z1512⟩,⟨(R u57 Z2493 57),Z6527,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3260,Z7166,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3446,Z7351,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u85 Z1069 85),Z4684,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5784 u36 36) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6795,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3716,Z7658,(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1199,Z5113,Z1199,Z1199⟩,⟨(R (R u104 Z2058 104) u120 120),Z5986,(R (R u104 Z2058 104) u120 120),(R (R u104 Z2058 104) u120 120)⟩,⟨(R Z2885 u40 40),(R Z6916 u74 74),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u80 Z699 80),Z3885,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1392 91),(R Z5359 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 Z2335 46),(R (R Z6206 u74 74) u108 108),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R Z3103 u108 108),(R Z7051 u74 74),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z914,Z4392,Z914,Z914⟩,⟨Z1531,Z5552,Z1531,Z1531⟩,⟨Z2574,Z6678,Z2574,Z2574⟩,⟨Z3277,(R Z7204 u74 74),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3550,Z7392,(R u65 Z125 65)⟩,⟨Z1111,Z4958,Z1111,Z1111⟩,⟨Z1812,Z5804,Z1812,Z1812⟩,⟨(R Z2774 u38 38),(R Z6832 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u27 Z518 27),Z3775,Z7702,(R u27 Z518 27)⟩,⟨Z1223,Z5147,Z1223,Z1223⟩,⟨(R u34 Z2132 34),Z6029,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u121 Z2943 121),Z6955,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4120,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1424 91),Z5390,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,Z6290,Z2401,Z2401⟩,⟨Z3160,Z7090,Z3160,Z3160⟩⟩,⟨⟨Z935,Z4464,Z935,Z935⟩,⟨Z1548,(R Z5669 u36 36),Z1548,Z1548⟩,⟨Z2627,Z6710,Z2627,Z2627⟩,⟨Z3300,(R (R Z7241 u74 74) u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3599,Z7520,(R Z189 u72 72)⟩,⟨(R u85 Z1131 85),Z5033,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1890 101),(R Z5848 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2806,Z6874,Z2806,Z2806⟩⟩,⟨⟨(R Z586 u16 16),Z3821,Z7731,(R Z586 u16 16)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5175,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2217 u108 108),(R Z6074 u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2975 121),Z6989,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4200,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u85 Z1487 85),Z5437,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2429,(R Z6466 u108 108),Z2429,Z2429⟩,⟨(R Z3208 u110 110),Z7124,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z1002,Z4544,Z1002,Z1002⟩,⟨(R u91 Z1580 91),Z5724,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2660,Z6732,Z2660,Z2660⟩,⟨Z3327,(R (R Z7277 u74 74) u108 108),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,(R Z7287 u74 74),(R u1 Z6 1)⟩,⟨Z1011,(R Z4568 u36 36),Z1011,Z1011⟩,⟨(R u91 Z1591 91),Z5742,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2671 u36 36),(R Z6741 u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3614,Z7536,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1136,Z5065,Z1136,Z1136⟩,⟨(R u101 Z1896 101),Z5854,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2824,Z6879,Z2824,Z2824⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3829,(R Z7781 u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1330,Z5181,Z1330,Z1330⟩,⟨Z2224,Z6086,Z2224,Z2224⟩,⟨(R u121 Z2980 121),Z7006,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4232,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1501,(R Z5460 u120 120),Z1501,Z1501⟩,⟨Z2435,Z6482,Z2435,Z2435⟩,⟨Z3220,Z7140,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3399,Z7334,(R u65 Z33 65)⟩,⟨Z1031,(R Z4636 u120 120),Z1031,Z1031⟩,⟨(R u80 Z1642 80),(R Z5767 u36 36),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2698 u120 120),(R Z6763 u74 74),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3647,Z7634,(R (R Z347 u69 69) u72 72)⟩,⟨Z1181,(R Z5092 u36 36),Z1181,Z1181⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5958,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2861,Z6900,Z2861,Z2861⟩⟩,⟨⟨Z676,Z3864,(R Z7831 u108 108),Z676⟩,⟨(R u91 Z1379 91),Z5278,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6122,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨Z3073,Z7035,Z3073,Z3073⟩⟩,⟨⟨Z898,Z4308,Z898,Z898⟩,⟨Z1517,Z5480,Z1517,Z1517⟩,⟨(R u121 Z2529 121),Z6593,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3266,Z7171,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3491,Z7368,(R (R Z87 u74 74) u98 98)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4704,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z5789,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6803,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z455 u74 74),Z3745,(R Z7672 u108 108),(R Z455 u74 74)⟩,⟨Z1206,Z5125,Z1206,Z1206⟩,⟨(R (R u104 (R Z2063 u72 72) 104) u120 120),Z6014,(R (R u104 (R Z2063 u72 72) 104) u120 120),(R (R u104 (R Z2063 u72 72) 104) u120 120)⟩,⟨(R u121 Z2932 121),(R Z6925 u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z724,Z4060,Z724,Z724⟩,⟨(R u27 Z1397 27),(R Z5376 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2345 46),(R Z6224 u74 74),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u57 Z3118 57),Z7059,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z923,Z4416,Z923,Z923⟩,⟨Z1537,Z5587,Z1537,Z1537⟩,⟨Z2589,Z6688,Z2589,Z2589⟩,⟨Z3282,(R Z7212 u74 74),Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z141,Z3569,Z7503,Z141⟩,⟨(R Z1116 u21 21),(R Z5012 u36 36),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u104 Z1850 104),(R Z5812 u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2784,Z6838,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z546 91),Z3786,(R Z7715 u108 108),(R u91 Z546 91)⟩,⟨(R Z1248 u72 72),(R Z5156 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R (R Z2166 u74 74) u108 108) u110 110),(R Z6036 u74 74),(R (R (R Z2166 u74 74) u108 108) u110 110),(R (R (R Z2166 u74 74) u108 108) u110 110)⟩,⟨(R u57 Z2948 57),Z6973,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z765,Z4144,Z765,Z765⟩,⟨(R u91 Z1429 91),Z5401,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2409,(R Z6376 u108 108),Z2409,Z2409⟩,⟨(R u46 Z3175 46),Z7107,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R u91 Z964 91),(R Z4500 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1553,Z5695,Z1553,Z1553⟩,⟨Z2644,Z6717,Z2644,Z2644⟩,⟨(R Z3311 u120 120),(R Z7247 u74 74),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3373,(R Z7291 u74 74),(R u1 Z13 1)⟩,⟨Z1015,(R Z4584 u36 36),Z1015,Z1015⟩,⟨(R u91 Z1598 91),Z5750,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2676,Z6746,Z2676,Z2676⟩⟩,⟨⟨(R Z272 u38 38),Z3618,(R Z7549 u108 108),(R Z272 u38 38)⟩,⟨Z1140,Z5071,Z1140,Z1140⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5863 u120 120),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2831,Z6883,Z2831,Z2831⟩⟩,⟨⟨Z642,Z3835,Z7792,Z642⟩,⟨(R Z1354 u74 74),(R Z5187 u120 120),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2230,Z6091,Z2230,Z2230⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7018 u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4248,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1505,(R Z5465 u36 36),Z1505,Z1505⟩,⟨(R u46 Z2447 46),Z6489,(R u46 Z2447 46),(R u46 Z2447 46)⟩,⟨Z3245,(R Z7154 u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3420,Z7340,(R u1 Z37 1)⟩,⟨Z1035,Z4652,Z1035,Z1035⟩,⟨Z1647,(R Z5776 u36 36),Z1647,Z1647⟩,⟨(R u37 Z2706 37),(R Z6772 u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z352 u69 69),Z3663,Z7640,(R Z352 u69 69)⟩,⟨(R u85 Z1186 85),(R Z5098 u120 120),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1996 101),Z5973,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2868,(R Z6906 u74 74),Z2868,Z2868⟩⟩,⟨⟨(R u46 Z680 46),Z3874,Z7845,(R u46 Z680 46)⟩,⟨(R u91 Z1384 91),Z5326,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2313 101),Z6152,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3089,(R Z7041 u74 74),Z3089,Z3089⟩⟩,⟨⟨Z906,(R Z4332 u36 36),Z906,Z906⟩,⟨Z1521,(R Z5495 u120 120),Z1521,Z1521⟩,⟨(R u34 Z2553 34),(R Z6640 u108 108),(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3270,(R Z7179 u74 74),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3508,(R Z7380 u108 108),(R u1 Z101 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4720 u120 120),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z1786 u33 33) u36 36),Z5794,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2758,Z6820,Z2758,Z2758⟩⟩,⟨⟨Z478,Z3750,Z7681,Z478⟩,⟨(R u8 Z1213 8),Z5132,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u121 Z2096 121),Z6019,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2936 121),Z6930,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4088,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1401 27),(R Z5381 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6246,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u121 Z3138 121),Z7065,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z927,(R Z4432 u36 36),Z927,Z927⟩,⟨Z1541,(R Z5608 u36 36),Z1541,Z1541⟩,⟨(R Z2593 u98 98),Z6694,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3288,(R Z7229 u74 74),Z3288,Z3288⟩⟩⟩,⟨⟨⟨Z176,Z3575,Z7509,Z176⟩,⟨(R u85 Z1124 85),Z5021,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5816,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2798,Z6854,Z2798,Z2798⟩⟩,⟨⟨(R u91 Z555 91),Z3811,Z7724,(R u91 Z555 91)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5162,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2170,Z6053,Z2170,Z2170⟩,⟨(R u57 Z2952 57),Z6979,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z776,Z4160,Z776,Z776⟩,⟨(R Z1469 u21 21),Z5406,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2415,Z6393,Z2415,Z2415⟩,⟨Z3188,Z7114,Z3188,Z3188⟩⟩,⟨⟨(R u91 Z977 91),(R Z4516 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1560 27),(R Z5714 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2648,(R Z6724 u108 108),Z2648,Z2648⟩,⟨(R Z3315 u120 120),(R Z7262 u74 74),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,Z7311,(R u65 Z21 65)⟩,⟨Z1021,Z4600,Z1021,Z1021⟩,⟨Z1628,(R Z5754 u36 36),Z1628,Z1628⟩,⟨Z2683,(R Z6752 u74 74),Z2683,Z2683⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3633,Z7558,(R (R Z297 u69 69) u72 72)⟩,⟨Z1158,Z5082,Z1158,Z1158⟩,⟨Z1958,(R Z5871 u120 120),Z1958,Z1958⟩,⟨Z2850,Z6889,Z2850,Z2850⟩⟩,⟨⟨Z651,Z3841,(R Z7823 u108 108),Z651⟩,⟨(R Z1358 u74 74),Z5191,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2239,Z6095,Z2239,Z2239⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7027,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4264,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1509,(R Z5471 u36 36),Z1509,Z1509⟩,⟨(R u80 Z2471 80),Z6524,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3257,Z7163,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3441,Z7348,(R u1 Z41 1)⟩,⟨Z1039,Z4668,Z1039,Z1039⟩,⟨(R u80 Z1651 80),(R Z5780 u36 36),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u101 Z2729 101),Z6777,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u8 Z365 8),Z3670,Z7655,(R u8 Z365 8)⟩,⟨(R u85 Z1190 85),Z5106,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z2000 101),Z5981,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2877,(R Z6913 u74 74),Z2877,Z2877⟩⟩,⟨⟨(R u46 Z690 46),Z3881,Z7849,(R u46 Z690 46)⟩,⟨(R u91 Z1389 91),(R Z5348 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2322 101),Z6162,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3100,(R Z7048 u74 74),Z3100,Z3100⟩⟩,⟨⟨Z910,Z4364,Z910,Z910⟩,⟨Z1528,Z5506,Z1528,Z1528⟩,⟨(R u34 Z2560 34),(R Z6648 u108 108),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3274,(R Z7186 u74 74),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3515,Z7389,(R u65 Z116 65)⟩,⟨Z1108,Z4943,Z1108,Z1108⟩,⟨Z1799,Z5799,Z1799,Z1799⟩,⟨Z2766,Z6826,Z2766,Z2766⟩⟩,⟨⟨Z483,Z3757,Z7686,Z483⟩,⟨Z1219,Z5137,Z1219,Z1219⟩,⟨(R u46 (R u34 Z2122 34) 46),Z6024,(R u46 (R u34 Z2122 34) 46),(R u46 (R u34 Z2122 34) 46)⟩,⟨(R u121 Z2940 121),Z6950,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z753 80),(R Z4108 u120 120),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1421 91),(R Z5386 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2388,Z6282,Z2388,Z2388⟩,⟨(R u121 Z3150 121),Z7084,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z932,Z4452,Z932,Z932⟩,⟨Z1545,(R Z5653 u36 36),Z1545,Z1545⟩,⟨Z2601,Z6701,Z2601,Z2601⟩,⟨Z3294,(R Z7235 u74 74),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z183,Z3593,Z7517,Z183⟩,⟨(R u85 Z1128 85),Z5026,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1886 37),(R Z5839 u120 120),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R Z2803 u120 120),(R Z6866 u108 108),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z565,Z3817,Z7728,Z565⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5171,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2193,Z6058,Z2193,Z2193⟩,⟨(R u57 Z2956 57),(R Z6985 u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z809 80),Z4184,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1476,(R Z5414 u120 120),Z1476,Z1476⟩,⟨Z2421,Z6452,Z2421,Z2421⟩,⟨Z3202,Z7119,Z3202,Z3202⟩⟩,⟨⟨Z985,Z4532,Z985,Z985⟩,⟨(R u27 Z1570 27),(R Z5721 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2654,Z6729,Z2654,Z2654⟩,⟨Z3321,(R (R Z7274 u74 74) u108 108),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3392,Z7317,(R u65 Z26 65)⟩,⟨Z1027,Z4612,Z1027,Z1027⟩,⟨(R Z1632 u16 16),(R Z5759 u36 36),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2693,(R Z6759 u74 74),Z2693,Z2693⟩⟩,⟨⟨(R u8 Z308 8),Z3641,Z7562,(R u8 Z308 8)⟩,⟨(R u85 Z1176 85),Z5086,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1972 37),Z5954,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2855 u120 120),Z6896,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z668 u69 69),Z3860,(R Z7827 u108 108),(R Z668 u69 69)⟩,⟨(R u27 Z1372 27),Z5217,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2247 u36 36),(R Z6101 u74 74),(R Z2247 u36 36),(R Z2247 u36 36)⟩,⟨Z3052,Z7031,Z3052,Z3052⟩⟩,⟨⟨Z885,Z4292,Z885,Z885⟩,⟨Z1513,Z5475,Z1513,Z1513⟩,⟨(R u57 Z2499 57),Z6530,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3262,Z7167,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3449,Z7352,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u85 Z1070 85),Z4688,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5785 u36 36) u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2738 101),Z6797,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z406,Z3726,(R Z7668 u108 108),Z406⟩,⟨Z1201,Z5115,Z1201,Z1201⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5988,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u57 Z2915 57),Z6918,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u80 Z700 80),Z3886,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1393 91),Z5364,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 Z2336 46),(R (R Z6208 u74 74) u108 108),(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨Z3105,(R Z7052 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z918,Z4400,Z918,Z918⟩,⟨Z1532,Z5553,Z1532,Z1532⟩,⟨Z2578,Z6680,Z2578,Z2578⟩,⟨Z3278,(R Z7206 u74 74),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3563,Z7393,(R u65 Z126 65)⟩,⟨Z1112,Z4963,Z1112,Z1112⟩,⟨Z1813,Z5805,Z1813,Z1813⟩,⟨(R Z2776 u38 38),Z6834,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u27 Z522 27),Z3776,Z7703,(R u27 Z522 27)⟩,⟨Z1228,(R Z5148 u36 36),Z1228,Z1228⟩,⟨(R u46 (R u34 Z2134 34) 46),Z6030,(R u46 (R u34 Z2134 34) 46),(R u46 (R u34 Z2134 34) 46)⟩,⟨(R u121 Z2944 121),Z6956,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z758 80),Z4124,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1425 91),Z5394,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2403,Z6354,Z2403,Z2403⟩,⟨(R u46 Z3166 46),Z7091,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z936,Z4468,Z936,Z936⟩,⟨Z1549,(R Z5671 u36 36),Z1549,Z1549⟩,⟨Z2632,Z6712,Z2632,Z2632⟩,⟨Z3302,(R Z7243 u74 74),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3602,Z7521,(R Z190 u72 72)⟩,⟨Z1132,Z5039,Z1132,Z1132⟩,⟨(R u101 Z1891 101),(R Z5849 u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2811,Z6875,Z2811,Z2811⟩⟩,⟨⟨(R Z588 u16 16),Z3822,Z7732,(R Z588 u16 16)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5176,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2219 u108 108),(R Z6076 u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2976 121),Z6991,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z816 80),Z4204,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u85 Z1488 85),Z5443,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2430,(R Z6468 u108 108),Z2430,Z2430⟩,⟨(R Z3209 u110 110),Z7125,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z1004,Z4548,Z1004,Z1004⟩,⟨(R u91 Z1584 91),(R Z5734 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2662,Z6734,Z2662,Z2662⟩,⟨Z3337,(R Z7283 u74 74),Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38647 ok38647)
