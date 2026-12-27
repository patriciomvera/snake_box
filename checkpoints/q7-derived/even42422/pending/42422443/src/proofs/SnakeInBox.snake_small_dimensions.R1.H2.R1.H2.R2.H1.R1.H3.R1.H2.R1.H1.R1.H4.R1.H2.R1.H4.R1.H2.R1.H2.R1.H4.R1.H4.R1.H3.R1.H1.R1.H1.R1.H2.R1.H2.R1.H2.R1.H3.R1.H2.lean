import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s14296 : Store4 := (node (node (node (node (node (lf 155653) (lf 35738221977629) (lf 3178761) (lf 14765416540)) (node (lf 1269787) (lf 14832771277) (lf 3293515) (lf 107759522054152)) (node (lf 10625756967207516225564) (lf 13060772240729089523746) (lf 864786795630952494) (lf 882808885621522446)) (node (lf 1450033) (lf 16174948529) (lf 98415686025224) (lf 7231970441589584003104))) (node (node (lf 1188989886728839172) (lf 8523358271) (lf 3195157) (lf 120958292443228)) (node (lf 33537051025429) (lf 1513271052884099144) (lf 3440993) (lf 8707556834106585333772)) (node (lf 1026919682631073957) (lf 1099008066820014244) (lf 138548129792120) (lf 7231844334202947633172)) (node (lf 8855234388183685070992) (lf 991351) (lf 12013633548) (lf 7674638258362913259556))) (node (node (lf 1216014782356905994) (lf 11806208975238511067168) (lf 3309861) (lf 129749619949576)) (node (lf 88521223397517) (lf 1613973) (lf 3375481) (lf 8707745985290935238668)) (node (lf 33538393350157) (lf 68727060930605) (lf 9371720700947792756776) (lf 990873289264693268)) (node (lf 9002857885867424759956) (lf 2072701) (lf 120958292295694) (lf 13154238532))) (node (node (lf 5570224147) (lf 1459221259480481796) (lf 3350935) (lf 87968312459272)) (node (lf 8117414157133615890572) (lf 1810525) (lf 1134999473396146216) (lf 10737680398)) (node (lf 130304812884109) (lf 13503584177088541573166) (lf 9297996775047603634216) (lf 8117414153830718210074)) (node (lf 1581241) (lf 9335178535360133824700) (lf 98416626352154) (lf 990899677543759940)))) (node (node (node (lf 9518817198302440800260) (lf 139100906021045) (lf 3178765) (lf 990895284127760444)) (node (lf 85232590957988797898440714) (lf 15906480325) (lf 3244369) (lf 129749754937352)) (node (lf 106113677910161) (lf 59930162274341) (lf 95667176276014) (lf 1062957271447273486)) (node (lf 62125695688745) (lf 2056371) (lf 98417296834568) (lf 8707745996286051516448))) (node (node (lf 1155085) (lf 12953575599) (lf 3162395) (lf 693631310173929480)) (node (lf 51131384569883) (lf 131955422757008) (lf 3424613) (lf 8707601870102859120652)) (node (lf 26940786647049) (lf 16175112361) (lf 6862945485923151052828) (lf 107762072190996)) (node (lf 434227) (lf 1693419988264583224) (lf 990890333708189708) (lf 990882085357715492))) (node (node (lf 114909770817677) (lf 12953559217) (lf 3211569) (lf 9932275720)) (node (lf 121506572230805) (lf 188024407908374) (lf 3473785) (lf 1062926485256241164)) (node (lf 59927477723173) (lf 13429788191944845590572) (lf 8855220874082240544808) (lf 90170288537626)) (node (lf 1564857) (lf 14020088513050675216444) (lf 12013699092) (lf 129757136912476))) (node (node (lf 1243008891726479364) (lf 180325276262408) (lf 3547567) (lf 11811553288)) (node (lf 34636831121423) (lf 1567320846287716380) (lf 756690508969213980) (lf 990879885126008846)) (node (lf 8707709976289488437388) (lf 1974385) (lf 9371810772940340330536) (lf 990876587799576602)) (node (lf 94905178124558541550665754) (lf 2089151) (lf 1062947929088426016) (lf 94905178124558541550665754)))) (node (node (node (lf 4630585349) (lf 139100905906333) (lf 3293453) (lf 107764152909892)) (node (lf 119859250954395) (lf 15906480269) (lf 3424599) (lf 6493920523659648335884)) (node (lf 1351717) (lf 13134604257418382180388) (lf 1080962876280012852) (lf 84672327663636)) (node (lf 11215908654132681343016) (lf 8121131109) (lf 114361222430728) (lf 1062937480372518944))) (node (node (lf 9887652997285959254020) (lf 17114325179) (lf 3326235) (lf 882782497342062600)) (node (lf 33537319477261) (lf 1810643) (lf 3285391) (lf 114358605185036)) (node (lf 11879653541) (lf 7449960547) (lf 7084333436405832597532) (lf 9933013012)) (node (lf 1482931) (lf 8523833403) (lf 98417296834574) (lf 129754184122416))) (node (node (lf 114359947894924) (lf 12953460897) (lf 3359031) (lf 81371242594312)) (node (lf 88521223348365) (lf 6241869851) (lf 3391869) (lf 990873288056143886)) (node (lf 97318390243469) (lf 139104127590605) (lf 810740296735686696) (lf 120956614574106)) (node (lf 3825639465) (lf 16980549869) (lf 98416223698964) (lf 7674728336952530599984))) (node (node (lf 1286293) (lf 876611) (lf 3260741) (lf 14764703752)) (node (lf 10805829787) (lf 2080986) (lf 783718703803252776) (lf 936838887815544846)) (node (lf 61026184060943) (lf 62129722499121) (lf 9372080988917983051816) (lf 7674584212968361459744)) (node (lf 1126004372998078618) (lf 139654890127552) (lf 936847139790258212) (lf 1126004372998078618)))) (node (node (node (lf 4630683653) (lf 9298010295745849426076) (lf 3260687) (lf 1062963873282097232)) (node (lf 18143888236557) (lf 7449731087) (lf 3277149) (lf 666609718046916620)) (node (lf 98967590600869) (lf 16443547845) (lf 1080969473349779520) (lf 7674539170375017906196)) (node (lf 11216124835161333661736) (lf 2072821) (lf 7986855944) (lf 114360215797796))) (node (node (lf 112161729937549) (lf 35738356162593) (lf 3277089) (lf 87963077820424)) (node (lf 51129237020685) (lf 1810629) (lf 3391859) (lf 7231916387398939181068)) (node (lf 1417261) (lf 68727060930667) (lf 6420241649148895789096) (lf 8707745989688981749780)) (node (lf 93091568025198314593337364) (lf 16980598971) (lf 98418102239246) (lf 129754989428796))) (node (node (lf 936845490254913676) (lf 811075) (lf 3359035) (lf 84669777526792)) (node (lf 103914386137229) (lf 14832853147) (lf 3383707) (lf 882790193923571726)) (node (lf 130304007577741) (lf 9298240007368015970476) (lf 9371756729744811786280) (lf 7674638252865355120666)) (node (lf 8120639529) (lf 16980353213) (lf 882803943590625306) (lf 8707854091473201627184))) (node (node (lf 1319061) (lf 1925325) (lf 3457353) (lf 990888681219162120)) (node (lf 1318945) (lf 17047437470) (lf 783720902826508332) (lf 13959299086)) (node (lf 12752126127) (lf 16175177905) (lf 1080959575597318190) (lf 114359947362336)) (node (lf 68723839311931) (lf 3162371) (lf 12617932860) (lf 68723839311931))))) (node (node (node (node (lf 548869) (lf 68723839311925) (lf 3211529) (lf 15839158380)) (node (lf 50031738724379) (lf 15906513101) (lf 3342667) (lf 1062963868517138440)) (node (lf 1297089473536073756) (lf 1876069) (lf 95667175882798) (lf 990895278289027086)) (node (lf 26941189365801) (lf 958563) (lf 12012601352) (lf 846764698258341920))) (node (node (lf 106507) (lf 4228341791) (lf 3227925) (lf 129754385465452)) (node (lf 51129237069845) (lf 1513271053890756686) (lf 3228003) (lf 693631315811188748)) (node (lf 3154452519) (lf 1974501) (lf 6420178592157042720796) (lf 7674566191972782178324)) (node (lf 8855301943827497320592) (lf 1040503) (lf 846775145632071692) (lf 7231970443788607258660))) (node (node (lf 1216014783430647818) (lf 12953575601) (lf 3375401) (lf 7382089736)) (node (lf 121506840682651) (lf 14832672917) (lf 3408249) (lf 882782500161093644)) (node (lf 59927477755949) (lf 68726792429613) (lf 6641611585233067819048) (lf 87971265249306)) (node (lf 9002839869819446395028) (lf 68727732019293) (lf 129754385448974) (lf 120960238452816))) (node (node (lf 5570256915) (lf 15302492357) (lf 3375425) (lf 11006148616)) (node (lf 1302559) (lf 68725987057693) (lf 1080959575597105163) (lf 792721498568917006)) (node (lf 1062952877965025444) (lf 13503521126143666798638) (lf 9371783751342576058408) (lf 8707745992987516633114)) (node (lf 1515689) (lf 2089087) (lf 806234503990509600) (lf 1062957271581818948)))) (node (node (node (lf 872488965) (lf 139100906021037) (lf 3195149) (lf 103366106398780)) (node (lf 102265185861787) (lf 13758931085) (lf 3293521) (lf 9395355660)) (node (lf 10805813393) (lf 13134604257418382426148) (lf 1135002773273673774) (lf 107759522054158)) (node (lf 62126769446959) (lf 1728691) (lf 1466376) (lf 882793495277371424))) (node (node (lf 1206980094170578948) (lf 12953575583) (lf 3195163) (lf 720652908340805640)) (node (lf 18143888187405) (lf 16107839632) (lf 3178861) (lf 738667312084975628)) (node (lf 31339370061833) (lf 16107995304) (lf 7084306414808068325404) (lf 114359142055956)) (node (lf 483379) (lf 206716307161144) (lf 1062947927746248716) (lf 107763951239216))) (node (node (lf 114910844559501) (lf 12953559201) (lf 3309873) (lf 882786895388639240)) (node (lf 103914386186381) (lf 1794139) (lf 3187075) (lf 720657306387382286)) (node (lf 59926403915789) (lf 132507057873069) (lf 9297942731852075089960) (lf 103364428267546)) (node (lf 1564851) (lf 16980599021) (lf 936847138716516372) (lf 14764851292))) (node (node (lf 1243022086335799314) (lf 745551) (lf 3178821) (lf 12616957960)) (node (lf 17044242358287) (lf 1567320846489067548) (lf 85771571429404) (lf 87968312459278)) (node (lf 1433647) (lf 62129856946257) (lf 92367030583336) (lf 1062934181837635610)) (node (lf 105016045559963) (lf 17114833137) (lf 98417029005344) (lf 105016045559963)))) (node (node (node (lf 1409392645) (lf 7084401006900703232156) (lf 3326221) (lf 107760126378052)) (node (lf 119859250970779) (lf 8707854109071898083468) (lf 3178845) (lf 6936642381429482881036)) (node (lf 55528357437477) (lf 16443613413) (lf 1135006071808557108) (lf 6493947549655459119124)) (node (lf 91882494649641645491191848) (lf 8121131061) (lf 120958292295688) (lf 96768029491236))) (node (node (lf 95118293082253) (lf 17114325167) (lf 3440927) (lf 1062926485121237000)) (node (lf 51129505521677) (lf 1728709) (lf 3309935) (lf 120955675049996)) (node (lf 12416524453) (lf 16846266603) (lf 9297969746852769595420) (lf 7674638249566820237332)) (node (lf 1532083) (lf 17114833147) (lf 417806) (lf 107764756545596))) (node (node (lf 114361021636748) (lf 7121298999747529801888) (lf 3408183) (lf 10334978056)) (node (lf 103914654638221) (lf 1810651) (lf 3416479) (lf 81371242594318)) (node (lf 130304007577765) (lf 9298240007368016167116) (lf 810740298346299432) (lf 10335666202)) (node (lf 8120639541) (lf 16980549853) (lf 806234503587856410) (lf 8117450194722365145136))) (node (node (lf 1482901) (lf 876635) (lf 3293509) (lf 15838576648)) (node (lf 12819112095) (lf 1786014) (lf 864783497096069160) (lf 990882084149297166)) (node (lf 61026049777679) (lf 1974509) (lf 7084333445201925619756) (lf 738678307201253408)) (node (lf 1548349) (lf 17047716032) (lf 990890335318802468) (lf 1548349)))) (node (node (node (lf 4630814725) (lf 9298023808193998979228) (lf 3293455) (lf 1062963869255565392)) (node (lf 33537319477275) (lf 1712209) (lf 3342685) (lf 6493947545257412608012)) (node (lf 125355869667493) (lf 16443547813) (lf 1135012668878323776) (lf 8117261028144852451348)) (node (lf 106114751766697) (lf 16980549813) (lf 98415686041612) (lf 120957285662756))) (node (node (lf 918828892453732493) (lf 35738221944865) (lf 3326241) (lf 114696)) (node (lf 51131384569877) (lf 2007261) (lf 3424627) (lf 8117360102938608271372)) (node (lf 33538393350181) (lf 68726792478821) (lf 6641602578033813061672) (lf 882786898207604756)) (node (lf 103916265447589) (lf 17114816747) (lf 103366105989134) (lf 114362363281476))) (node (node (lf 1543675923) (lf 1613893) (lf 3440955) (lf 10737680392)) (node (lf 121506572181645) (lf 1794259) (lf 3408255) (lf 1062934181702746126)) (node (lf 103915460010125) (lf 9298226494919463764140) (lf 7084387486198430908456) (lf 8707655920994969059354)) (node (lf 12953526453) (lf 139104664527069) (lf 936847139119169562) (lf 990888682427482160))) (node (node (lf 1515669) (lf 1925339) (lf 3162443) (lf 882808885621522440)) (node (lf 53328528793629) (lf 53332555735073) (lf 864785696119324716) (lf 14764703758)) (node (lf 1441967) (lf 1974481) (lf 1080959575597514798) (lf 120957017227296)) (node (lf 33539064504349) (lf 3227907) (lf 13154803780) (lf 33539064504349))))) (node (node (node (node (lf 286739) (lf 68723570810909) (lf 3227913) (lf 1466478)) (node (lf 85232590831888008332066826) (lf 14027432077) (lf 3178833) (lf 1062970465587003400)) (node (lf 106113677910173) (lf 59930162520133) (lf 1026916382216585262) (lf 103361475477518)) (node (lf 62125695688749) (lf 111830139851395718072385586) (lf 98416222961672) (lf 7674728328156437577760))) (node (node (lf 122891) (lf 8523341883) (lf 3277077) (lf 76966753566728)) (node (lf 33537051025421) (lf 16107839692) (lf 3375461) (lf 720652913575460876)) (node (lf 1384489) (lf 1876137) (lf 6346436651858344083484) (lf 720657311621971988)) (node (lf 8855301943827497287824) (lf 974935) (lf 882803942651101196) (lf 8117504231320823922724))) (node (node (lf 9961593105864873598986) (lf 12953575585) (lf 3457321) (lf 693635708220506120)) (node (lf 86322065875085) (lf 16443482261) (lf 3424633) (lf 8707854071681992327180)) (node (lf 59926672416781) (lf 13429734148749317144620) (lf 6862972514117985091624) (lf 7231844337501482516506)) (node (lf 93696104730989123072213014) (lf 68727329366109) (lf 12013387790) (lf 129756331606096))) (node (node (lf 1220629) (lf 44535120437257) (lf 3408193) (lf 882795691481792520)) (node (lf 18144022454287) (lf 1567305453124927516) (lf 1080959575597277230) (lf 846764694902669326)) (node (lf 1062946280693858444) (lf 110621361578709332567638062) (lf 864783495485456424) (lf 882790196742488090)) (node (lf 1531963) (lf 1720444884832141374) (lf 12013797408) (lf 8707854109065387671632)))) (node (node (node (lf 1409359877) (lf 139101174472885) (lf 3244301) (lf 990899682174271556)) (node (lf 119857371906203) (lf 15906611405) (lf 3342673) (lf 76973196034060)) (node (lf 864779649745649808) (lf 13134568224772871192612) (lf 864790094165835828) (lf 1062970465587003406)) (node (lf 62125695672361) (lf 137455329755314) (lf 103366105989128) (lf 8707854082677108604960))) (node (node (lf 1206988890263601156) (lf 12819325103) (lf 3244315) (lf 9395339272)) (node (lf 33537319477269) (lf 12470404365078690807826) (lf 3195245) (lf 96766418878476)) (node (lf 10920724719606218145828) (lf 1925227) (lf 756690507358601244) (lf 120956211920916)) (node (lf 417827) (lf 8523849851) (lf 98415686828044) (lf 114361021104176))) (node (node (lf 114910844690577) (lf 12953526449) (lf 3391797) (lf 990873288056143880)) (node (lf 121506572230797) (lf 6241869907) (lf 3219847) (lf 846758097832804366)) (node (lf 59927477723149) (lf 139104127639781) (lf 6862999535715749363752) (lf 107762474844186)) (node (lf 12752191666) (lf 139105067180253) (lf 990890334245060628) (lf 15838593132))) (node (node (lf 10182836931262867980292) (lf 876623) (lf 3195205) (lf 13153894408)) (node (lf 10551816850382935736334) (lf 1135028616763637916) (lf 1080949682140479516) (lf 11006148622)) (node (lf 61026184060967) (lf 62129856946225) (lf 1134999473396580392) (lf 90170691190816)) (node (lf 138001394393243) (lf 17114734785) (lf 12013830180) (lf 138001394393243)))) (node (node (node (lf 2483134469) (lf 9298023808194401697948) (lf 3162383) (lf 990906279244038224)) (node (lf 1286173) (lf 7449747535) (lf 3195229) (lf 8117234002149041668108)) (node (lf 88253503491431971867082756) (lf 15906676933) (lf 864793392700719162) (lf 6936669407425293664276)) (node (lf 11216124826914795126824) (lf 8389566517) (lf 129754385448968) (lf 103365099356196))) (node (node (lf 94568470151309) (lf 17114325151) (lf 3178785) (lf 76973196017672)) (node (lf 51131384602653) (lf 1728661) (lf 3482023) (lf 129751768203276)) (node (lf 12416589993) (lf 16779149547) (lf 6641584558137745408030) (lf 7231970434992514236436)) (node (lf 33538661720085) (lf 16980599019) (lf 1466382) (lf 114361826410556))) (node (node (lf 936845490254913676) (lf 565315) (lf 3424567) (lf 882790193923571720)) (node (lf 121506840682637) (lf 14832853203) (lf 3539325) (lf 792718200033984526)) (node (lf 103915728511117) (lf 9298240007368016167084) (lf 810740299956912168) (lf 6936768489915630878746)) (node (lf 4362543145) (lf 16980484317) (lf 12013748250) (lf 8117504237917893689392))) (node (node (lf 2080563219) (lf 12175328519692063621130) (lf 3342661) (lf 901128)) (node (lf 12819095707) (lf 17047437470) (lf 1080956279210246184) (lf 90167335747598)) (node (lf 61027123585039) (lf 16175177937) (lf 9297969755648862617644) (lf 103364830920736)) (node (lf 35738222026805) (lf 17047617728) (lf 98417297440804) (lf 35738222026805)))) (node (node (node (lf 145138219294724) (lf 4362592315) (lf 3326223) (lf 114361222676560)) (node (lf 51129505521691) (lf 53331750412361) (lf 3318163) (lf 6936669403027247153164)) (node (lf 125356406538405) (lf 15369543845) (lf 131951059927112) (lf 693635713857699860)) (node (lf 7084346957107568115856) (lf 16443547829) (lf 806229005090111500) (lf 129753378816036))) (node (node (lf 112161730035853) (lf 35737953509409) (lf 3391779) (lf 107756703039496)) (node (lf 51131384569869) (lf 1810581) (lf 3473779) (lf 8707655913298387664908)) (node (lf 26941055082509) (lf 68726792478765) (lf 6862963506918730334248) (lf 8707800032884510294036)) (node (lf 103915996881045) (lf 17114816731) (lf 107764152565774) (lf 120959433146436))) (node (node (lf 1812111379) (lf 1459205866317692932) (lf 3522875) (lf 882793492458504200)) (node (lf 121508719730829) (lf 2056411) (lf 3441023) (lf 84669777526798)) (node (lf 130304812884133) (lf 9298240007367613317292) (lf 837761896110571560) (lf 792718204194914330)) (node (lf 12416622761) (lf 139104664395965) (lf 990890334647713818) (lf 8117450201319434911804))) (node (node (lf 1515681) (lf 15705260236) (lf 3195211) (lf 103361475477512)) (node (lf 1297071879269629980) (lf 193520556802080) (lf 1080958478233501740) (lf 15838576654)) (node (lf 12752126127) (lf 1974449) (lf 1080959576134516782) (lf 129753110380576)) (node (lf 68723570860085) (lf 3252619) (lf 13154312260) (lf 68723570860085))))) (node (node (node (node (lf 548883) (lf 95509714830349899516968988) (lf 3326217) (lf 98418102747184)) (node (lf 85232590957989897477251082) (lf 14832738501) (lf 3211601) (lf 120953661784072)) (node (lf 10805829777) (lf 64328745918533) (lf 1080959577745129518) (lf 990899676335603726)) (node (lf 35737416622121) (lf 2007219) (lf 98416625664008) (lf 8117450185926272122912))) (node (node (lf 221195) (lf 8523341855) (lf 3326229) (lf 666609712007053320)) (node (lf 51129237069837) (lf 14027423888) (lf 3391845) (lf 90169349013516)) (node (lf 26940786663433) (lf 1974441) (lf 6641584557038233780252) (lf 96766955749396)) (node (lf 8855301943827363070096) (lf 206716307161204) (lf 936847138179645452) (lf 8707854084876131860516))) (node (node (lf 97317584773261) (lf 106115557105825) (lf 3178801) (lf 720657306387382280)) (node (lf 103914386186389) (lf 1098999269451923604) (lf 3449251) (lf 990868891218182156)) (node (lf 33538124849165) (lf 13429788193594314407980) (lf 7084333443002902364200) (lf 8707583863400931000346)) (node (lf 1515699) (lf 68726792364093) (lf 806229005626982420) (lf 13959544912))) (node (node (lf 10182836931262867980292) (lf 180324806459400) (lf 3440961) (lf 90167335747592)) (node (lf 18144022421519) (lf 12839492374438441861148) (lf 711654512695427100) (lf 882793492458504206)) (node (lf 1062952877965025420) (lf 13503584176538449985582) (lf 9298023796645367906344) (lf 8707854079378573721626)) (node (lf 11585104751533025091634) (lf 2089211) (lf 936847139521822752) (lf 1062970465721352284)))) (node (node (node (lf 2483101701) (lf 106115557073053) (lf 3260685) (lf 1062957276212330564)) (node (lf 981886983952629915) (lf 14832738445) (lf 3342675) (lf 5682263784414951669772)) (node (lf 10699552943005363372067) (lf 13134604253569890156580) (lf 1026919680751468596) (lf 120953661784078)) (node (lf 62126769446953) (lf 8389599349) (lf 107764152565768) (lf 990879886334459936))) (node (node (lf 1206988891270258698) (lf 12819325087) (lf 3277083) (lf 792710503452475400)) (node (lf 51129505521685) (lf 1794259) (lf 3309933) (lf 107761535320076)) (node (lf 10920724719606218145800) (lf 7449976939) (lf 9297915703657241051164) (lf 129752305074196)) (node (lf 417811) (lf 8389615675) (lf 98416222961678) (lf 120958090969136))) (node (node (lf 96767761850508) (lf 12953526433) (lf 3424565) (lf 1062930883167813640)) (node (lf 121508719730843) (lf 8255152219) (lf 3375485) (lf 882786895388639246)) (node (lf 103915728511141) (lf 139104396091565) (lf 7084360464600666636328) (lf 114359544709146)) (node (lf 4362543157) (lf 139105067049149) (lf 1062947928283119636) (lf 846773494351364144))) (node (node (lf 1243022086335799300) (lf 647179) (lf 3227973) (lf 13959299080)) (node (lf 105014166282395) (lf 17114554527) (lf 783713206245113886) (lf 882795691481792526)) (node (lf 61027123601455) (lf 62129856716849) (lf 1144006672785539112) (lf 7231862355198526914592)) (node (lf 1126004373065261234) (lf 16980517057) (lf 846775147242684452) (lf 1126004373065261234)))) (node (node (node (lf 4630618117) (lf 9298023808194401632412) (lf 3211535) (lf 1062963868517138483)) (node (lf 18143888236565) (lf 5436465167) (lf 3244381) (lf 8707529812508821061644)) (node (lf 125906229469349) (lf 15906676901) (lf 105562780532800) (lf 7231817312605183361044)) (node (lf 11216124835161333678124) (lf 16980549861) (lf 12013387784) (lf 107763145932836))) (node (node (lf 112160656195725) (lf 1581121) (lf 3244321) (lf 84664140283912)) (node (lf 33537050976269) (lf 14832787605) (lf 3359091) (lf 9396142092)) (node (lf 101166882300068) (lf 1941613) (lf 6420241643651337650206) (lf 8117414150532183326740)) (node (lf 93091568025198314593337380) (lf 16980599003) (lf 974862) (lf 120958896275516))) (node (node (lf 114361021759633) (lf 680003) (lf 3473719) (lf 1062934181702746120)) (node (lf 121508719763613) (lf 16846135515) (lf 3359103) (lf 846761396367736846)) (node (lf 130304812916909) (lf 8855504637150434525356) (lf 9297969753449839362088) (lf 7231916395095520575514)) (node (lf 8120705081) (lf 16980484285) (lf 846775146571595802) (lf 8707800048277673082928))) (node (node (lf 5838725143) (lf 1794253) (lf 3375433) (lf 882802288551657480)) (node (lf 104464343359642) (lf 2080926) (lf 1134999474738790440) (lf 13153894414)) (node (lf 12752126127) (lf 16175177905) (lf 8855247898978539700270) (lf 107762877497376)) (node (lf 35738222026781) (lf 16913400000) (lf 12013928496) (lf 35738222026781)))) (node (node (node (lf 145140366778372) (lf 4362592303) (lf 3178773) (lf 1062970470351863900)) (node (lf 15944730714125) (lf 1513262256791076936) (lf 3375457) (lf 8117261023746805940236)) (node (lf 125356406571173) (lf 130307497435301) (lf 131951059992688) (lf 87970862596116)) (node (lf 8855301943827497320616) (lf 2007221) (lf 806234502648332300) (lf 11006754852))) (node (node (lf 1215997190170861578) (lf 11806208975238779568160) (lf 3457315) (lf 120952453185544)) (node (lf 88521223397525) (lf 2007237) (lf 3252619) (lf 8117414146134136815628)) (node (lf 59926672416805) (lf 62129722662957) (lf 7084324435803647606824) (lf 936830093736149012)) (node (lf 6936804533563976614036) (lf 17114816699) (lf 114361222430734) (lf 129755526299716))) (node (node (lf 5570207763) (lf 11953940559313576148996) (lf 3309885) (lf 1062937480237678600)) (node (lf 8117414155484147122316) (lf 1794203) (lf 1134999473395925003) (lf 738678302235164686)) (node (lf 130303739076749) (lf 13503584177088541573198) (lf 837761897721184296) (lf 7231970438291049119770)) (node (lf 1515701) (lf 139104127525053) (lf 1062947928685772826) (lf 882808888440160316))) (node (node (lf 12349341844) (lf 14027432133) (lf 3260747) (lf 1062957271447273480)) (node (lf 1297089471455674396) (lf 193520556703776) (lf 810743600102408238) (lf 901134)) (node (lf 1556655) (lf 16174948529) (lf 864790090273521716) (lf 10738319392)) (node (lf 68723570860061) (lf 3383707) (lf 13960110160) (lf 68723570860061))))))
set_option maxRecDepth 524288 in
private def p14296 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11b4439486d812e21b245dc017112d20864108030917312e403681fd05d1134e16884d28933126417448b78862126a45ac25d09320b92459c4ad054522c6005801e876f004c05c802a874f135c12e4391802e00aa1aec09700ba01a420f87ef0fda2182105c2d9019a0244295803d05da08bc10583b886ab0e441d3427986aa09e41ae43b5876a0edc13e48af844208fa456c2970542107402148ab86ea22a614182a4914f00540a5802c914b054401e432d865a0f041ac48a388a612ac1a340db81b600f2450c00d003d227e15882bb10a1227616f80c50119226e44c84ad110122660058897816600aa44ac0d510b1224e03e81cc9123134420040bf817e03c4046488f86ba0d5c1da838c911b04c40a981a691170024206488987aa0bb413d8352910f03c4086488585f6039414b8883053d107620e848c91071344242488185f60a7a43fc407091920ee005883a90fb12b4016487b85a2115a223c7ef088d2036406825e897b0a644314455897a115243cc125034121de16e827c8037006c184826090eb05c402243a183a60e82439c01904b921c60ac803890df0d8c259841a90db003400f8403080210ac3f7886090d7039402041c183be070217cc0e305f121a6064809090cf0494195483b815620ec00f486585a2039420c808480f701ec0e6486381c60102430c0e504df09bc020485f80ba01a242ec0410fe200aa429c8530055216e148815f00792166148804702b200ea264c4c904c1215e212840e90ab04f401648538992097a428c3330719213e16a838d066609f2426c30304bd212e144827c90930a2418f8262879b0a3418982d505da0f3426044cd813e133241dc83b0055211e05c83fc855f0abc16e838c908b102c0184843862a1fa23fbc2990fed2106199882f85660afc1c6469f88ea104c01544c7898e134e02e80a3010913463f78040883310bc20c8040899b017404244cb86d204940d244c7905e098216bc2d704bd12fe1458036810f0b4404344bd89660d8a25dc7ed05a20214003845289730b4425ac05d011112a61f1835e894f002c01543bf828a2092118c3bf046207ba251c32f02e20d9224ec409091f1fbc0214469821e11ea1fec0230d3d0f9600b83fc87530954420425d84aa0972130c25504c1097e12a825e87430e841d443a387460f92044c0270111021e0138086810b009c0424045804a01120dbc1a9036d00fe012803e80830094020402b804600aa017c023005d00c60118030877306cc1dc445d88d211721c2c4c7070910fe263843e88c3131c254443188c210c2213c461084d1076230841c88af133422b410f896a043a23cc4b508f1120626984b887f7134c1fd447f89a6134223ec4d3094d117e24e845e860312fc1804009897e0022229c4cb08a50fe626583f8870b12ec1c2447b897a0e12180c4a306010ab624782ac84eb11fc13a445788fa09d222ac48104e9114e23d8274838b115c0e2443f88aa071221ec4530389043e21f810e87f710f4087400987f600221fcc3f9001107c60d981f0838306c40e042d788da100a16ac2d705a912ce24e84b286330c641c64841802e052c18483fc907f100c00f4809808e0a3c4044287850e011c404440788c2101a3f9c1c5070a1fcc229483d8266073216ac2d5071910ae266842a9077100c205c4cd081512c630481cc89331264258847090730f1c1a34429885201a4265841e906f0c7408e44b989720e12210c4cd084120d61bd883384fe0a92418c40f0872040a211c4bf084520be21484cb08d51246263849083df06cc0f7482d86f60a92415c2d305d910ee230843a87730ee40f748118ac207d42ab426f84de09ac408441388c2104a21cc4b108711256266849490530a2c413c31d04c52096005802c885f12c42174823904200b2127c3c7029a02f41a387eb005d0916122824f039920863f5834688971274225481f891a126c14f881d84d60b9234fc0170d3d206e0118013015600aa257c49d095d2066145803c902f09ec1794415882a132c2004483890609d226bc46d090d12b620984610919101625f840483b3076426b41e9899a12b20d5c1ab03d120560e480f69027118c26cc4d909ad204602e8084901f1324016480d882e11b6266846c8e6f1fb4204469f80560974264c41308c211d2227c4c7089d116626c845887570e841d5445183520e4c22844c185620e32228c3a103a61cda221c1c508a2110a1cdc0bb0d3d06e60d481b8841b028c3a241db836208340ed839b0381076626c84c0825f07641d0812e898b119c222c4c7098904be09783a9088a12d42644737875206dc22684c28e2b08d407b44b78e2a029c39b43ff87fe12dc1c2444d89a611320e1c1b103851e4e3c987b102961ab2405c3af03cf06ac0f3442589621092295c2d9011906fe0d881be83f714ac2a781fb0ab5090610f8241038a1144231480981aa00da403c0d1006d20161268243039911be0af829100710e9625f846e85930e941644803851600e2400c15100711ffe0ca840b099a11221fec02d081a0ff4237825e8ffb12c424c47fb84aa0c2400d825e8883127422047f985b60e323fbc17100851fd61e38348805b008c0164043804a010a3f9c4d30971114626c84508fe310243f7c4cb08291fb626584288fd712bc24e84108fd30a2c1314135826a07321d3c3a1074d) (ReplayFast.packedGroup 6 0x17140e646f5802e0fcc1d486f48ddb04e4376813106fa068228ec51d10ce19ba4afc2df05e5219e1be801712be20941f2840d06061014433802092bf00a40ee80510a3a0ea43cc8139029a069c12487b48a3b0df40b5802903ba01444af851d06d61bfa4afc017052e257c24e802c92c705344b141a782620df40d344c181e20bca1eec5e103990f3e1e783dd0981082610480909163122420288b092cb100c458496390c219aa4b0c01707b30f644124861829e21824acc29710f90f66206831b880a007a0eec1dd06360df4474866e86370c6c0ee837d04a20f644ac495d81e224824acc017005a104420684af074a0fdc1e088210036199a410c32f06d60d1a406c32f06d60d121ecc14b0cc50f4e1d486628637077418d837d04a204c41e98139029a067c1fa83f704660f642c6889287a704c41be8017005a10341d2832b0606098218dc1dd066e162c18d43b3817a20820eec95707a6077413283b312260ecc1be8251066e005c12d8825081a10141fb895b0de325641cb832a8767099419b85ff06370df412883f707ea0ecc098832b06360f840a7819f0466224a0eec95706fa09440ee86f10752259446446f183ba1bc4376c14b0dd91bc60ee8957002e0ea437883f30de90776098895706fa09444ae88c902720b5c0cf816b07ea0f8c3e38017065e0a6440681dc87a7255c1be825107a605344b1826512c1258e1e9814b12ae0df4128895d12c625963cc82d78272005c4af816b033e049443f8021067e0b5a4b1c14d02720df41288131033e05ac4af8961928e1ed24afc017052e22b4406c043067e20324aec957002e1be437f83a7123d2516236825c87a7255c4648017005a10342028411095e0df412883d3066e096c4a2895912b7049400e495986420caa4a2c26506fa04c41fb832b07820c0c4a2834892af0df4474495586f60aaa4a9c2d9019e0bb24a8c37b0655253e1f483f4893f0a044164469813e00aa1f9c36b052a21f21b0c22106c10e8e1f183f2811f030c04741ad835a11a217ec3a3093e0bf21b1c29506c5253609e879c898f0b442634455865e115245bc94b116e134a1b1c32f06c5252e16880a305c925261e380a905cd251e1ec83f68ff700443fd812908ea101c0104943804e250a4a2c32f0f8d250e16888c4928306c408e403582b6036401a493f818e024241cc1431071228e197836d114524f601382d112022314242493b895e0d22047c2d9011d24e616f8092845708ac12942d585da0aec16a486985b221a249bc12103b6069a10dc247043524d60ab893387be09e243ec87d054109ee14683df04f624360ab890c909f0a3442748eb86ee23aa498c1b3012109ee13d82ec86b709dc13d835a916722cc01541a38492068a497c805033d24b614683df01ae20aa446c249034d21860de812090430534410424183aa090204bc09710c1219604e8864898f006426344bb804e12ea105c28f04152226146888889470db4251424f8046093a0d4c00d03510d76006835c908f0ddc446430184aa211a12cc2590601043e0d6810e87f706b41fd42ad84ae0ab2492c01904c1131614889248443088426244b9814612e206dc28f01b523fe14788fe89af135c150490d851a243226bc4d704bd24ae1ea827892530ddc493c3170655222e16c80c305d906be0d781ad002e222c1c848bd802e13241db452b84aa0ff20d4c1af0352019a064c0c90a55220645e8880924b058401c449b8936104c1db492385020a9a485c901095a242a1dcc475080e22c20f7c3b903de0ccc1ac481f85f6099400880af103e101c00f492189520bda48fc29506d60a8243cc16b10f123de18e88f6817f0b7c05f491d85120c541314883852e220c440491b88d611d41d287ef080e1224021802103120a8248cc37f11dd245e1bf804e922b0a5c440403d852200f20e0c3af079101ce1cf807303810eae23384450755243e1d881e68e27089448743a187260e82116c713014e1a420f8c1f1045a067a0dcc3950371244e0a58798898b0eb41d143a1898a0e82461c297073b230c2534365879211fc26141dd85320d920e1c3d905d9045e0ee839d022e070a488c30310a5243e1d883a2908b105c0058844921b0f7c1ac490b816600ba484c19503aa065a47fc0dd11fd241e0a080bd005d215600a885485eb0b4c17a4133837604cc08c4037818a00da482c7f702e2240e223819492030bec15148ff82b600f20efc0af01fd06fe0ef81be86cb0d9402140e781ce0102448c891003d0d9620d84b306c923f60da851290ff0a5c150887f004123ee0b887ff8ffe00ba410c3c7065e2082074c0e9008123e614a836b054523de13f826291eb0a54150403b8522058401d48f38022099412e48f1802e0972477c281054923b60a2802c91d70c5c13c48e9809a0aaa473c3d704f1239616982f091ab103420288d491c70dfc15242f987c60be214fc265053d23861bf832a91bf0a541b782a091bb051c01848d7829a235a46dc89100410f4e1e983f691b3035c10b48d7828e1e7246ac2650022007a469c0170059234614b804290a7005c429449f89b2127a120c18702460902467c297054123361c983a09197116426748c9802e203c12e48c7801e00821f2c25507c92316197829508a5230e2688408918305141b68346917f038c1794085814e0b4404248bd890e)) (q (ReplayFast.packedGroup 6 0x7ec01984f28117179404580c70b69036e17d88f8818f0a5c06d80c701ca026446180fb10360e4401585850b1e000416188650b2503ee06380e508120a5c26840c78baa036c14b831f018e0b9420440c7812a206c253802f0b0a1654063814d0b19036e07d829701b60b963f781b31119036e06d85d481f7161c07d80db0802107c21a848509260b9418f85df0bba0bec2d442e5812a0b942ee8593018a032c2e6860911420034132860d105217cc0da806e85cb0bec17285df0b5323e42f042e585f602540d982e50596024c07180fe8b3b072c0e386670c1e207c2ca458781f6036c43885d481f7036c0d9859d0b0e03ec434886c81f716ac2d482fb01f61fbc24288f90b59036e06d829711220174432835d0b252246448889b0672173244dc0e5052e226c2c982fb013a219c21a80fe9137039414b80410fde121419c889b123e188244dc2650582183219cc29701ca01043f78485082e125401282fb013a0b44432890105ce001c19c84569123187c44885cf0b2a221413282c10c1d22461ae859481b7036c15e85c890db071c03f47a382a21e8a064c48511f1022e2f281cb038e022c06486630b6a026407288c30b15219e3f7886a8193022c2fb85e501b603222d7c1b31271161e07181b3127216722c0c1cb038e198a18fc2df126103ee14b804081b7071c032807e819306cc06485c910d21752064c0c901b6172407d82c10b1e169430688910166230a07dc265052e06cc2c085870b2622ec20487ef1119036e2d782c10b7a09942c140c98192036c2da85810b260a5c48a80b3090e121420587ef005600bc00a81390082038c44880fb03b706c418f811e81f706cc49c85d281b709ec2c040c9853601440ed801101f604e406480db07b216a20edc1db01b6183410bc2c10b99036e14b81b31106226c06d41db8b82166c44d82950b8903ee07d80c98b5e03242cd40fb8022076c2d480fb042e00aa0edc1b303b6220c06dc8670b39022e2fb85e50366056445888d50b1616d406d85d510e2180440f888311ae022a06dc86d110a172406d860091af06cc06285af10ce220a46ac8b1119309942c548b1908617ea448c1b301c6039449c85d8911b219c0204837836220da10bc00b052e1024206840b0fde1014243821690f3051c2fc4871819a2132433c0e3127107061ca81c090c3058401e485380ba2192426c2d9126120ee09889268fd71fac40647b784ca04ba23dc1350de110a621484d288f311e423d47a382620f4a3cac13112511e36098837d063a0caa0f6c37d03d91d9e1ea828d113e0d4a290c28d0a4107be18a81ee8ec30f04124874986fa0fda1f2c157062a0f923a3c29110e11c6e00a88dc8deb05340a587a28ddb09dc372c3e305e1199e2e781cc8cc716840e64623813e1d8228ec0b30a3912de31181cc814b12dc05280bd0e3517a62f481cc8bc7055c2f141a382ae0de40d145e386f22232290c3df12a50d0e1a186e901621c0a201c5e3016617ca1fec2df05e603d40e6420985be0242090c209024103be16982f2811f03bc0f5808e85af11c4212885e858b054c372427b9192199c13d82c5060214ac05b87b6858b04e43318377058a148405b866a858b09541fe8017012a0b5c201866284f7199c331837704f60c0416286708dcb0ddc0988317126e23aa290c52110a5199e06486668a430c0c495427b926a148413d4667858a1922331c12f058a19ca285c017074d07260e4817e83df0ddc0f74343816602f437241ef82ae239a089c8d510490326464834302720ee408981470686005c064802b0816259433140c986ee051c0f98139014a02f43a4879b10d20324146822f03dd0ee6098850a8687044c09786730272005c46b813107720d0a326c13111c1148604a89108a3b02643b3431b8f1a029c3a3427b86ee09ea07dc297002e0c6c14f80fb11210d0e1a1825e8a170c5c08d438d87960e32089c113058a19aa201c3771111044e0898139037a04c408c4217919e0da420141138226085c256c3770492101e1eb83f68807008443c8042842f005c201825e83cb0b9c0f283c1042d100e23a8407025e005c00f867282270c0c09c84ad0a16044c09780170ce600844a284028a1704bc3ce44ad86ee239a1f2c3771265069e0a781a68117038c04543d3836204620d3c249034d07b6124894683b7245425688ba825f076c1e9812f026207b41f243a9816602ac32641ed860625420edc3d3058a076c09881ed0ce20c0405986490a16214a0f6c2c507a604c40a6866b02720ea42c580990156194c0f686488a170c0c4b141db858a076a1e9c2c507a50fce09a832a8753214c1a1c30302350b5e18183b904bd07b60f68868858b259423688f0856f0c6c46741ed856e0b140f6838c83b7077432d41a5860606761be832a825f04bc337812f12c207740a687b5122604c400b877910761cac4b2886108da2132097c51d00520774028801705ae0ea4376812f07e625641b486670262069400b83f3049a090c2cb81cc825f0ea40c080170272198c09881a1033a0da4467848708da097c18183070686258c09081db0a1613dc091812f0a410b5e00b83d902721bb428e802903ba014416b813103420da445888ce85af053437683a906fa0b5c124879486370c6c24446ed8a3a00a40ee8051002e1bb41f986f502620df40d2824d0486) (q (ReplayFast.packedGroup 6 0x20e11b803501f2073c100821d047e119c2318465089e111422c84d908fe233404183eb0e2615ba041c02d0396071c0d981b1042a182c14a81ab0962070442684df09c214bc2eb8083114506ae19b856d075e06e41d081ab014614921d0c395036e04440b14201846e00d407c81cb038e06cc0d8853d0a5208042b082150a3a0e84258451d846e06cc01a80f9040200b419b81b3036208542af8451022220ac1478168874306cc171855c8403073c1f585630abe0e8445741f7836606c428e81f7040114760d981b10a4e07d429444f5836606c41f683ef0ae215842ab856d03b3076446644bb836606c42a781fd0ab511de0d981b11022114e0d981b103f2080c2a644478fde234219fc5bd106e16c215bc26500220cfc15b43d18f56051435743bd802e203c130439b85be24fa1c6c3bd0ff108361c6820d0e410e3604e80af0e2d0d06051869a867b1e4c09f86a68637147418d42fd80260bf219dc4470f250bf605c83b710ae01ba113c3ad044e0bf20ecc1d90e25099e3d987bd016a02a43a241db8f6a02ec0548718814b099c0ed80a50172188a0edc26703b50afe05c873484e3082407b426784ce09c434780a90d2909c6050839a84cf02dc052422385e603ee0798892810b00943f78453008200c616588be803f22640598830800700c419b866b0016102c243840f0ffa103420280a705a2007c174829d000500c605384f50055000e00182fb0f72029c1688027010a10244a184530c161e0c19e833b00621f7c044c2bf01f5021605382d1004e00bc015839104a60cf41a0800109060a842188267010a022423b84590445000e0538255000609c40158411081212cc1c684bb01c60bcc490881704ee1f7c3058550871b1ee41b5837105f61f3c266878285db0a3416983d505da025429542bb85620aec42743138612160215ac2b506e60c4a1abc2d305e61c54472431386ae21441e8831304f10d5e1ab835906260e32007c00f003916a602589548b3b03644304219878e0862064c8c50191164e22c851e89830b7c260458d84fe0a9a2c3c8631241161614282a68b03052c018455190ee20ba2a2c0e309a5088e111880a8a47087c10e854487170a341c541c183fa0702251c2990945022e069808a8a3f0894487451782a623aa28ac0350bcd1446016861889ff0b7c27dc0e301190d8e1b5836289ef029c14c80e50976102444b800110c913d6005866a89e7219c24244e98252231a266c3c1099309443a44475865e2302234c29910e9111e0a2894c8063005c2648030883b005c34f82608807240c02143a78026133439b846887170f54176434f87c62392172c2df04f90abe420884a8553005c12a802305a2114c204818a853f0cbc1b6883884a7029c25342198a5e00cc27b4213801600c20dec1bd023d076e35f869301461a720c5c0a70055058614282a8826f13d4279818b09e103ee44980f3055e0bca078c035005a07742fd8093826220da016c093005a17ea02ac16b11a100b63018093005a0154464827a80b30b7c0d9805880ab168401a8387071621640688895058d00b63018055005a17dc1b780fb062e16b40d880f081f7162c02a85f70c0600b41b48317022600a409c88e70a2903c60af811e805b084c2c5801104ca071c09b8369006a06cc0d8816106de0cac181825f01f617442fa84750aa2104c0da802d0c1603c42d6416186d20044132832b0606097c303846b0fde076c2dc405584260582016c0550059084e03c803483b71fdc2fb417784ca237c20e87f682c305842c5860504ca059e1d388f482c3004400c858481e3034c0b082188187030c426408b836606c40aa808a81272474301408b848e084a02cc0f1012501562fb813d0bd900d6045815d00b200d404581cb038e015430181450cc5015614d808b0302016401a8055039605dc0d884ff09f2059c0f98165022211442844059806a022c0c0829b05ca016402a815d06e6141a0aec605018f05c42da405980b2022c1b7834f03b60ae430881130b2d016612983d701160dbc1b4834f05ca179401a81810536071c0ae840b090e1884059829f0c22031c18a805901f604dc13c84f109d2062c10784f2853f0bec201829f0b2d100e14b85c482bb0d3c12981db02ba022a1a7c0350b0105760178855012a100c0ae851085cb022c0c081cb02f10646223819084a7022c0c081cb038e094c2f28035053613ec2fc823b00aa0b941a7851906de181227dc29b011600d42f281db0302072c0e382530bf208ec02c84fa83b700d404581db0a2b16040a085f883b700d40e581c703b6198a200c2fb0032220413588b483b7022c09c8511012a04f42f680c70bf60e44205848703b6237c30241db818e23242fd40c782ba076a01ac0c7080200d428a808b0b1617ec2f682650ff6131430140c7811600d40c081cb038e094c2f285f90476031a100c2010a9914460d981b104330f5c10c40358116060414d80570a2a17ec01a88c9011606040e581c704a617e42f2823b0a2d00d60d8815b0232047c0458317065223fc0f981110a2a100401a85e5036214441b8859d0c3d144628f84510a2113be291803309dd146e065831e8a2b0b04436450d80ae12fa200c08b03020a6c02b42e5836606c4286851503fa146a07dc597025217d2063c5ed027606040e381370b1604a40d981b10a7e) (ReplayFast.packedGroup 6 0x6ba057c0af0801082633982650f8908161e887be84030e6416341c78dee071c3d541ff86de21f20ecc2fb03b10456002811483f71fc4412403d8142006401e41f7816e1c6a0fac49b05d106e60dc83410d75063e11b8369031e04da0f8c0d11041079e40a822a83b30a5c27982a283af1fdc0b8829910dd008620a802083a70dcc1e58352839f04f435741cb861a0e0c18841c782e21f020e0c1c106761ad20e0c33b067906f613b82a6822f005c476409f813e045c3294157866e00b40ab4117822e027c3a7809f016e1d2c04a81b905020a9401783cf05a906e605c809f0ea106de47687f10fed04be1258406822f027c08b80b90ea1045e04f8013016e025408b81b703721ee415c875f04ca1edc36b812f0ea906e604f80b7022e02542eb83cd06e622220dbc2b90ebe06dc3dc82d3071506de3db83710ea9045e15c80ab013e1d0c08b82650bb206ce169822282af0a341ef82d4822f02ac04f8743125a045a097c14512b1045e08b809f00260f6409787570eb61b5441f846d056e097a097c09f028a1d8c36d816111e5045e055809f0e86004c0328095022e055c097827b0ec60dac3b2412f8e9a04bc0b3876a82af09943a64117848e055c1ef821b11b20ddc0ab890d126a0ccc08b81f083270d341a8827c807b0174168887308d611c43f684250ffa22e201bc291018a00dc01e805682fb032c0aa8818825b048c0c3812c82f3082c1ab413f892a115c19682e6807b056401e408d85be0232078c13f025203c20b0c2970022099448d411f828a1df408f813d062e1db208fc141027a04e408f877b0eda1dd41eb827902c20dd43bc416186b617940b082af0eed05860b0840d074a23cc32d4161876e06f438f411f8eea0f7c3bf82790cb60da415c83750eee1de413282950a160a82078c36d120902660a5882481170b7417840718066038202cc04b00b217ea025c071005a17fc2fb802f11d2162c03885f7005e23bc0e581c71156170c2f4861f009616ac44c8409054a1fbc25b8277097a0bca025c04b02c101c60458099005e072c0e381b3054a09dc17980f7041201c403f4099811617dc01788e881270cbc14c8482811717fc2fb803503ba168402c8387066e17dc01a87a30642011c03c808b036217b42fc85c9061206d42874059832617dc04980590bee024c08f85ff01320ae407880a7013e085a078c5dd01720b042e340998bee047c078817d0056104420484b302f202640db417982f2047c078817d0056102420884b3036f1fb43f7802d00f20ae431085cd0b82177414c832f06d609bc0d5c0e3124105e60bc83c1048e00bc1fb4179823e03c40be802d0056103c3fe8411095e072c0e381790ba6052c0d5417985a20ba204cc11f01e205f408f8029005a03c40bc802b082212bc0e581c70132175c1e381ab90420f7204cc2d10056103c3fe84cd05d1024e08f8029006a014428a85910b7e026404980950be206ac2ed81b70372102410988a710f20f9428841b98fde1fb404b82c30b9506de28a80350bb6185444c84090fde06dc43541ab806a16fc2c885150b5e038c0d58615113210243f78041036f0a6430e41ab838e06cc434807e813300d42df851503960c7c2ed80f701320394273417d801600542c4411f823e05f42d3819384fe00bc152417d8b5217fa08fc0350b42011c145808b050e1e8c403860107120e1c016833707c217e401681b1078e17b447e85c8805f00bc1be85f6805f05f408f802f0c0604fc2f6417d866e00b41ba85fe823f00bc09c81b102fa0ca408f417d805e04e41e9417982f2052c0a685ee82f3167c0a485a282d31274412402f86fa0dec193802e820b099443f40d189561fbc3fb402f8bfe17dc01783690b1604a406885f50b8a20dc308826502ba22b2068c129005a034448f8487090a07a43f7880d0fee0c0c4a085b081a304a40168265067e031e3fb81710107106c2598362805f17dc1b48389070e06c42ff8035005a03e419b808302f207cc0178111018e05a406a80d107c211dc0be84bb078e0fb408285cd036a15642a982270a6905f623b84f50acd031e0d981b10a7a14ec0fa81fd09ea14fa017c1f3012a00b419b803507120e1c01785f5018e16b406a83e10c4208641e940c782ba1ffa017c095005a00d414a832f005e031c0be84030b3505f60f9833707120e1c06a83e108ee064c22481e910720d142f98303128100be016802f082212bc225834708a606620bcc15d012a072c0bc860b02fa16ec29c88fb09e200cc2d14179835600d407c81cb049605e40d981b10a8e14e42918543039e084411f854b08ce0e5422781b6835700b419b8035039604440d580d302f2059429c41ab8c160a5420185ba8107020c0d981b103ee07ec27a81ab03fa07fc29341ab836606c42a682050a51020e0d981b1010606ac2ad854d0a520fb41f785630abe15842ae83ad0726233417183648357020c0d581b907de0fac2b481d90ac906e60418035035607040168337036606c40dc81d3119a130c22681d70a7e159c10a83a083af092c1f6851f0ae20e842a041b98aca06e41f684cf0b2615ba0e0c45b08ba111426a88cd037315941f7852d0ada0704171856a835706c42a7852707da0fbc2ac85550aae154c1d88225071e0b8c0f388cb0791020e01a80f9036606c4041854d043a15540eb83ab047d)))) (q (q (ReplayFast.packedGroup 6 0x33c048417582fe1efa073c6f70d5e0a6c02881750336039c0d1877681cf039c3c3419b85761f720bac00b02ea1c24380832f06d605340b9882306060f041be819d09fa066c1fb417582ea1ecc0d0814d0f12068e058824b1185068641284090fde0a54125804082eb1e1c3ee80e78162039c461409980b2000c04581b30f79022e00182b9011624743e4408b82ea016404c82b90e1e022c3c686f281170dac1978295114e1044259835f105e0f8c045409985721e3414b817503421ea404c84090fde010407180e10f1e21ac4af876883431e6c0bfc36b065e0a5c04c8411081212cc3f7858682eb0ae435941738fd6209204ec3150512074c4174003813a000c3d5415385c206e41164003813a000a081c2e1075202e4323409d80b2027417883e7105d04060e481cc81ff194c0ec865a81d302142044083866e0b7c17280830669038602c808881b3038c179809d85ba20ba043c27705e5020e1dd82f0800719b402c8003001b0df40bf40038eee016400187c1001a020c170826705f60a5437b874d01ca090c07f4083801a020c17d829502aa03842ce80d90e121d8c14782d101ca027420b82430202021c24a823703c90386006815501060bec14a820d01d2009408187390e2e0a4414782d110ca0ddc0704103852a214c3a640e9895a1c22041c6f706721d32006c77701060da4006811101d20a44172880507ee07541a683f281d30b8408c4083801a020c14a8901090a122424687ef080a10ec02088d101c605ac17d82e102a605640468095001e040c092823706ee067a041c2fb001a0684041829505c20a6c3848701006e02d436781b501d224041b48001084610dc11281de81d302d417d8202801b1ddc041800d06d21e5c41d87be801b0a5448084850fde05d404a80c50dee03a446881730019068604182150f7d05d63df885b0f2d020e19b82e10106054e0888118825b0104073c37d0449020e1b582950dee020c0b9817502a60254062800d8eee17f439482fb1202121c2428489091a10843f784050876039c00681a9003a04b4081415386d60a543bb87971202229424282770fde13ec020413f89fe0102041c08311a104661be8201100a03d423d83f681c3001c09f409185be02340488119045e06ea00fc37d0401000e357866d003e000c14d80590f82054c0d0805103460ddc05e829500160b840ea80e110ba0896071820183aa0bcc0e682db049a0fdc03d820081c30b8437382fb09d601ec07041a38f021c0405988c301c603944af875e8343054c1bb817f83aa224a0a9c2950016054c0bf8055044a1e220bfc2950f021ee417d80b3056d054e0a980550f7d054e00587b90dea05fa00fc66d00060a6c02c800b0f820a5400f80f905f602cc02888b306d20dac112824907ae068c2f183f1046604d200fc01f025e1dda00fc01f0f7e002c197836b0f2e052c0a9417f865e0dac0a9c4cd1045007e005876f0f12052c197836b0ec2208a001c2530006007c3574055865e0dac127401f8cda0a6c00f80f905f62264028840b090e04c402a829511f224041b4822502a6211c0bf81a0844b226420487ef01661c24461886b01c6257c3b140558262226420487ef044a054c1bb870b00aa0682112c899081e1ff405982fb0e161f8c46182e70449007e00f813105aa002c3d982e30f7d007e03c878a80071abc129829b000603e417d8051003e192c1db840b090e1a0447c82c50cfd007e14d800301f2014417d88990816121c18688f9058a1c2400f873880071f04001864b0cf6004c1be82e3107619fa001c795057e129c2058487082212cc3df829500160cbc1b588f90766000c3c0895d0ebd0b8e1b583b284a7094c14d831101f20b8a188c0790eed0c36340873b003e1c2a171c051034d007e17d801f046e0edc2058487081a101420487ef00260a5c468801d120205ac26542538d5e0b8c18687c1052a19b439487bf0e9a094c197836b05a20e9c20880e309662482186c7c1052a19b439486f7001602e4177c85d05cf038c4af42e387ae145a019c5730a6200cc28042d586e6249a163c3c70612006c163847304e624ea163c4990035019e0da80b700cd09f60e3827c807b1b74369803d0e090b0e14b885c857f02f415f42b786d622ca157c265107d04160088104844b1d9411287de8547105c022418f8546063c34c42a3813e1b1c05186a2851f0a6443542878022099426b427d82f6141a0c7c741014e1c7209bc137050e063c13e42878a32061c28341ff852a07fa097c373025d06be01181ae84170a541054093804a024a13ec1890a0106ee0dd81cc84f3004400c80170c4d097e09d87b28497038c077424389a210d208ac1b5016e0454036418b8316225c3a1423f81ca236a115c21d00ae1312114c669028219aa113c1410f650896168894884370cdc016821a81430174050806c84470bec05988b2843b034c430417f845205fa10dc3730ecd070e14781c28433130c1aa4203890e123424a842108760bac000820302050756121894e82fb05f4065850c825b0754221812c804f009c43d41d785de0fd209fc13f082d021e20c8086823f04940ce406f823e234a035c32f06da075a000c06f000201aa10bc04f1245070e06e81c2842b032c43042118f5a05c437c41d38666074a096c1d502590126024858484170dac49e41af84aa) (q (ReplayFast.packedGroup 6 0xc00f8035018e1bda01ac00d0f8100b6010828b04c6007c006800306e206040bd808906460c940d8815d0a9215dc2be812908a217cc2fa80390b6100860068003003e060419b829b00ae12fc401828b04c606040bd8163041e0c8c1928136801f00a40068003003e0efc20787fd08121fbc005802106e200b400782b9104e09dc01a829700a722fc02040358b8a0224029400f877e103c3fe840d080a10243f7800b06e20ae4007803500a60a5c06c804080a71c3c37580b304460bec40e400f811217d4094800e805b007c0068003077e1044259814506e20a5419781730606098c376835e80430034357800d0006007c016800b06e200841df84090fde1044259800b06e20a5419787f70dce088c1af834f0e0d00b600f800d00061f041df84090fde104425984af06e20a5419784750fee0f042de835f048a0e8a010c70b0d861e2c14b8223019d007e0378053003e00b44248020805b00b400f809d0105029614b864281070034001863d0c621a04332817110aa111c204406f803e19ca029c843003e0086006866c803f007c029828b104e0034001801f0042014c3f4802d03020a6c0bd808900ae0c8c19284bf100604dc107816280a70a6c00680030302014c010801f01061bf4088831d030205ec0378505039611f410c85088107008414d800d0006060402981c102ca1bf40c0817b09f201be0b887cc8043247400fc00d003e00843df846f10b60a6c00680030302042c02b4021801a1efc14d800d0006060402987c106de0dcc13e401f801a000c00f87bf001a1e5c00687c1001a000c094818105360dbc37b89050456097a00fc7970252073c3e0836f120a1bda006c14f0cea003405280c70151003600f8083001a0b4c0e1400d80de19c414a80a506d601bc006801f01060084054865b120212143f780cb027d02a6037863a804301bc338800d00420094052836b065e0a5412a80a905f62404064848b090a0b2c25987ef00820be41af40a9814a0034010832f04aa01640cd829504b61d0c013841702590086037802104aa18e4073863e810701bc316808306de09540118017014a0cbc4768411081212cc46282cb052a12a417840a5804201bc33940918c5200f616884548073050c1e381f08043008433a8091007a00e40528181053608aa01cc0a5004202a4338803d0536060402b802106de0a4405682e502f600e41a5850702e218ea056c02106de03fc31d40a9814a008426080790ce218ec3fb8417084219ac32486530152006442f40a5803e12b40cd403d804219d401e8091866e00b415d403d804218b4041803d002e0dbc14a80210cb6088c338403d807a0cdc01681b2807b04bc01e80210d0e18d400b80830cfa241c05e840d0846008426080790cb2217c328403d812200f406b8156807b008401e862c812304bc14d80830302014c1b780790982029406f837309d900f60418181004208a446984090fde1fdc31d40218042064c01e402180421adc0ba803d06de0a541438303043500f601e806f0f9600840ba818104ca0a6c0978057016200ec2ce80cb015e05844398725110a1c7201ec06f0f9600f414b86fe807b0a6c0ba8181007a015c01080b108de099404882a109121014056409182ea099406d8091015f1bac05786d281b705d4008829b0302015c01080b104ca00dc0bd86ff0a0606243a9823f0efd02c613286a50d1a220c44280e312be1a8a056c4e90f3d00f60ba826500f200f4048c16110e61cc201ec4c1007901be132817506de00440b3402180420994176402182ea01bc08986ff0022099414b8021119e04142428183091d00860c2818d0042010a037c01104ca237c0bb81ff090e050420584a701221bec44c812f00dd0246132870306860c0403c86cc8107007c0cd81ed001a007c0cd81750006096c14d8059095a0a4c33880ad012209e44af80e30162020c31940b182060e44161840b0c72190c320848701b502b6056862b0c66189419c8628815b095400b818b08121fbc05680e7052e21ac111865906d6195a056c6610e86250c32f4091873607ac03d401f803e024400681788123024400f800d02ea000c335865b0c762394077823101c621a413c80ad058618b2056c0b1015a189a048c00d06ae007a02ac28d02fd007e04880590006066c00f805504b60df408c81d502a204c4080892e80ab05d4338800d02ea19ac0cd8175000601640d08091034618b414d827b00aa0822048c059000602440cd41a1812206820d1c0b505f618d434488bb078e103c3fe82ea834318ac33080550cbd007e001800d0336016400f40e78c6e19041058642803f096c1be80e7003d02a605480bb0c89003602c800d033705d4334408b80b2022a0c9c17905a603541c5417f86f20f5444f835882eb000c0a7c8f308da004415740c18182221a048c25b012103de173871081230ddc00f880507ee07541f981d70325022e0d981788007022c3d582b900061ebc045c091011619b2048c08b00060ae4338408b8116000c02c80910f7a20240bc40e783aa03da048c0910572210c3e4409181220ae437d409181220a2c041409181120ae404880e706ba1d42073c2b901330b04396409185721dea045c08b0006016435780990122033e3f0870b0f16092c46180ab057a1cea048c6f701ce1abc25687bd02ea1e5c1ab8131029e) (ReplayFast.packedGroup 6 0x1a243438659006a0ff408a824d07820e041fb4005806222ac00280b700de004c40d840d080a0074092803101560dfc48c82a5106609dc17980e3073a0a643f3800f0fc5001605b806f0026206c2068405003a04940558423035210243f7840f087210442578031010e023c071839d007e03f4135826d02d6087c091823711c60a0413f837f033e04e4092842300260cac1818069083a0d24002805b0fc2184c1e1825900bd023e179827711c5021e018806f1036104425980ab0532023c1ce836901c6021c15240b78062005404d4035802600d445e40b1906a00c2037c031106a00540378031013700a40b2406f802a01bc3c580950f2200c448c878f017222f418983030c9a1dca037c29900620054014809b00de027e48c8216813700c400a8013005202e404d804f0186217204dc0b90062004c1bf82a504ee22fc42e4095915600c2037c0150ef5017e00982fd00d204540e8805f072a1fca021c32f029a1fd201ac035060a0c1c16682cf08f100d607f825c8063005404e881b08121fbc3f6809700620a6403940318082038c015c95f01750056018802b002a046c01a81ef012a041201ac02b012a00c406b804300de1fdc20b840b076e026c42480348087037c06b802b00620ae402180ad0fee04f44224043817202a200ac0430029026e15c80da8087035c06f87f70fe2050200ac0b7012a00c406b82990056037c07c8013013607dc0da814708221024206844108be1fbc20284230086027c058812d022613241e0801481630c5408f8102813f040418a837306560494081409b813601be080884900dd026e3c68038812b00ac06b8013036e00c404a80ad0f1a04ba04ac02b01ae037c0188095081a101420884af065e004c0db80ad09920f041a4830312b6067200ac2070136016c00a409b84820072018c0d7053200ac00980ef01d2027c018809b076e10243f787f702020cbc15484c1016100c604f80d7053200ac06f81dd0992036c1e080b9073a00c408a40ef8056029407780df076e035c14c84090fde1fdc05c839d01c600ac45e8303076e103421180b900261304179881704ee0b2c08a83c100d20d4c02e8377016103be01580a9013f035c14c80df098203bc04f817281d300ac05240d7805601ca01ac2b9006902561db8175005720d44ab80d70056071c04a40d7805620d43e040c381c606f4179402b893e00ac1bd82a511d209dc06187db076e10243f684c105e615143ae40c380560dec15282771152096c24f80290186045c20487ef0fda1304179809f02ce1da2061c0c304d604541e0837b054a09dc15582f302120fda061c0df01720dec1528277117e0e72015c8ab12ae030c4ab849f01ae00ac3ec40d792ae0edc20487ef0fee1ec2061c29904aa0cbc06180e9076d030e00981b7093e1eba04ac49f0532010c20b840b076e00ac3e9408f85320cbc0d5839c8057037c00981b70fee105c205846d02ee0254015882501ae0a040c08013027204f40bf8391013e030c445808f04c20c0c3ce82d9107a04820bfc2b900520812015c0950fee105c20580130a4200aa04ac0df0fee105c205814108da004c0db87b9057205fc04a8391044d025609c82810026025404f884d11160f6c158822704c20c0c1408375111d05fe0fd87f682ef004c0db88ab0f91050605b8140822b02e40fa40df81be255c05740df8cd219d407c801302ee0cdc4768145082200cc257844b0966037c14f811482ef19cc45580ae82eb0ae4054417381c60e72038c5750a2601c4299416781c609ba0b2c04f12a9058e42980ba822f1f9c36381170fc1007e11d801e82c3012c2c7414f804e105c43541418282084a033c0670026192a08ac171065e0db425183471212065c45788130441040e0a38013022902f608181b7017900ae04f802a80eb01d41fc40df8cf206dc342409b81be06dc06d40678cee06dc33f403391da104420484b30fde128c23483e3029d005600a8066803f07cc07c80e50136007c0f3803282bb04a43fb823b027606420abc0cf015e0d7405d414f81c60bd20a1c04b0b49000e0018210826f000c0ed412f8006244a096c0030c35046e00187b48233000c2ff41138006185a088c00305fd042e0018682820b000c3e2410380061cf2080c0030fad03fe001826881cf000c3e840df80061f5206dc0030fc903660018784819f000c39540c980061cfa063c0030e4502f600187328177000c3a740b180061d62057c0030cdd02b600187ac8153000c3e140a580061eea04ec0030ef1020e00186f880e7000c3e3406f80061e8201ec0030ee100e60018798806b000c3d2402d800617c2010c0030d61007e2778536801f069445e400d829202ec1634003806a003c00182950149000e01c8021001e0034001801f005a0222010c03900420ae40068003003e05140078371018e18e4485863e8073003c2cb80390112198201cc00d0006007c0108145001e0dc448582b90d0d008600780210c5900b6063858280430084007858b011100864148020801f003c016801f001a000c35b80c70d1500b60068003003e00b401c81790366184403585bc80730ae4016c02d105200e400f800d00060dc40c0829b02f6071c13e857909c6139402b84c10af60a7401e80c70f8100f6383870b007a1b6201cc323064e047408d815b00e500b60168035801a))) (q (ReplayFast.packedGroup 6 0x50c1bf802707e60c0c00782e100be1a64492847308d612bc009826d0031006e002800d002206040a1800f000e00041708299065e006400984aa8033009c1bf8957026a0fcc181805f00fe07841fb83f507821bc41cb83e706920f8409c813280270dfc15282770fde014a008c00100220592007c007000a1ad2006c8350001001e4558001802a003c04e80070002055a003c001019e01cc010832f000e0b7c00c811b0102004c0c0805905320294006802b0072038c07a8151008200b40e640078032046c04e80b50002004c0c0805905c20a2c0678021056620a41e381bf0fd200e418c81b502920ed40384001800e046c04e80010033006c0394007813a01cc0108007017600640f9808d05be03d4138823105e100660628001817600040398105000f0a640038024802701cc056817100320a640098021113a038c022841703d20a7c00d811a802700840078073015a0cbc0b88299013a004c05d4025865e0a640a740198032046c056807301a201cc14f802080330084056801900e603c40574019801e0064039801b01750066039832f015a05c414c802505a2015c00980c7007a028c02e815b1006036412a8019005209d2009c013000f001c432402d883612cc17883e306ce0d7c0f1816b06d207840cf402786fa075200dc0150022146c0658299004205f409f80a5011a105c03580f508da02b40e6801b02aa04cc01c4021820a00060398299002a004404e80010042167401d80cf0196058a010c0210072004404e8073023602bc01380ad00060572013c0010e8e0052000c011013a04640398299002a0a4402b8159000202ec42982b5019d0006010803900220274013811b016a01cc00a8037019e06d44af829901c6010420b84210001009e008809d00e60a6400a859d019e214c10a80ba8043004400a846f02be005e1dc80568027039401382a28023001400b8021001f004400b80ad002e004c05d800f002e00b2007c251001e005c00c80330236028c02e806505a2011c07c803100d2107c21187ed092e12e4269894b05d203ac0fc81fd0222128424882f3059209dc2bf8801037d00c60078017003200cc08d80a300ba0b44018829904aa03e401280e3116e134c263842d085e1fb4218842304ea124c049806d06620ba41ca81b502221284230830a8067028c02e804701a6091c08680e3085100c600b80728023005c0398017002200b603c80ce802300b43fb841b0966105c0b88299001e0044260801700d600c408280650856108424a821d023604dc17480bb014207f425a403184e60b2c3728366805b02bc00bc049001e005c0088957005a22ac01880050d7a003c12a84c100f21a6c0a9869105a20174049842700d100c60078011000a1fdc20b8421098201ac35080790d2e01740518068805b001401688ab0d9100b600b80050b5a003c00882e100f2130434c818f0d460b5c00d82610d560c0c07d82f305ee09dc1c682a5064e0e7c08e4029884a01a200bc957000a18d414c800f04aa00943178171115618cc1b684c10121003e0078835001e02bc00a8829002e01cc01480f101c100a60168088802f00544218104802b00140104013808e0944060400f814a003c0028283050a1b0436189570025003e002800f0d86029445586c1054e0134009c06b0d71003e02480a4800b00544558013057a02a400280cf015e003c14c800b002e0274059885d01c600a40154017802e00a6005800f0532029c42e80e500f2027200bc0bf0175005600a82bd000a033c00b80050e4e246400a4017802a003c14c818102e200a40a2816900620ae4019801700cd00a600a800500520af43274029830200a4018c2bd002900a60058015000a00a401a85cf124606cc0274015801e01ec00b8031036e01bc0568015001e00c403d806f002e06dc2fb803e802b01bc007807b002e00c40db801480f701ec41a866d001e00c4037800b036e1eaa03dc03100de003c057800b00f606dc073407b80de003c002800b058202f2018c0310c060414037803f805201e402781bd007d01be0c0806f000a01ec04c808700be0212043c04b0c190216002806f0e5901ee054806f80de02bc007807b065e021404384f70ca5021e4ab800f00f60cbc042808705321d0c154865c810f003c00282c10b1a191402684f70c8d0216007829912ae0dfc419808505de005c33640858166196a03dc0050c9e042c2ca805e80df01bc0828957010a01bc007829900f60c6c1ce80e3011d0216018806f830201bc02c81dd010a0224052408592ae01be007832f001601bc160807b03161024042877709ee1d32042c00f065e0a6412a808480f70b7c0c08059007d01be007832f0532001438f80b309ee03dc1ce400f80f600a4039806f01f2021c0c0809500be003a04ac04b0c21021e41989170b1901ee03780f9013601ca037c06f000a01e4398406f80e60014014872502ca17ac02fc37f00b70a9413b803f85e60bc411a807a806b001405e80c8806300143974015800a1c9a009c005019d003e398800580520054018809f000a00c40078013106a1a02009c06f103610243f787ed012e003c00280ab00260a64058885d05ce1952007c0b700de206c20683a508121fb43f78255012a001401880ab0026025c007829910ba0214071832f12be195a007c0ab035e096c0c081610b32) (q (ReplayFast.packedGroup 5 0x12bc00c4007801a00cc0b24003803a002401e80170066000c02c8007003e0274008813107022544181805b117a00b2001c03d001200cc00181650159000e007803d002e002c00a8003112e10442578033003600e40288131034e046c0d280428037003c01e8017001600540018897082212bc19783370036008441a80188037006c01e8017001e002402588f70016225c20884af002a000c19783370031007601e8003003a005c0a5830907790076002801b86f600da008c033013a20d400d4009800600f400b800f00160efc2068405001204a400e4009800600541b6803d002e0514197800f077e10442578345004e00241828011007220d40124011807600aa004c015007a005c0078003028a0db41df84110052112c023840f087210342098045007e06640cb812b02de00440058023016600240318061087e10cc01a80fc80130b3412b8009021e071407e8077055900fe01e80170006003c1df8015008a00a420684050016004411c823d008205141b683bf0822112c023832f0966002c4118409004600fc12b84db09ba0fec21f806107f1011e0b681270329011600a803d002e003c0018145065e0db41df8411081200a42578345081e10e420684050966112c005882307860f141ff83850902129426e803f02de05b40d680110016008c059804103320c3c0958255087a01d407e4041830e0072003c033000d00460198010807f0db41978361032d000e01f800280330dfc4778018806f00dc1524033800a0104017c02f054a00bc41980450302012c0194045805e0aac1428277009e041c179404180fa073407983e905ed00fe4558004807b0034002403b91ee001201bc27f00550006000870c806b00040764033800216f2018c0010da100b600086ca8057000437b4029800216ca013c0010b6d009600086ee804300042d8401f80021b8a00dc0010dcd005e000868a802b000437f401380021ba2008c0010dc1003e000863a800f000436f40058002020a001c6fd00030004006800280030004007400380220006001800500d60002002c49f00e50006000808b000a1ab400a89190003004400785a900021eba001c00700021f2424f80028023000400286b2800f22ac001c015000e000c082400f800202a2001c0010152000c14883d51055000e00880dd02360334007817b00e6000c05680bb0276007a008c0d50139003e0ac818100b20152003c00f000e041400a80010152216c237815f01aa005a007c00d11560014000849f0d89001e0028039000e22ac35440078072000445587a7009205e2000c001000e0036142882c800f0034002800700361b0c00880010302) (ReplayFast.packedGroup 1 0x28033000220cc2c6837f001a013a000c003000e22ac24f8000800f00bc0198003002a0cdc006832f002e001c1bf88ef0026016c018881b0822)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14296 : (runProg 6 (evenMask 217) (s14296,get4 s14296 0) p14296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h47 h52 h85 h99 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u111 (R u101 (R u99 Z1995 99) 101) 111)
  have u107 := (R u111 (R u108 (R u99 Z2201 99) 108) 111)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have u115 := (R (R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103) u107 107)
  have u67 := (R (R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103) u107 107)
  have u106 := (R (R (R u108 (R (R Z2270 u100 100) u107 107) 108) u112 112) u124 124)
  have u76 := (R (R (R u108 (R (R Z2274 u100 100) u107 107) 108) u112 112) u124 124)
  have u51 := (R u115 Z2594 115)
  have u113 := (R u116 (R u115 (R u99 Z2623 99) 115) 116)
  have u119 := (R u116 (R u115 (R u99 Z2626 99) 115) 116)
  have u83 := (R u116 (R u115 (R u99 Z2630 99) 115) 116)
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u12 := (R u76 Z565 76)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s14296 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1512,Z3351,(R (R Z6426 u21 21) u85 85)⟩,⟨Z618,(R u101 Z1933 101),Z3668,(R (R Z6846 u68 68) u119 119)⟩,⟨(R Z801 u8 8),(R Z2511 u51 51),(R Z4815 u8 8),(R Z7118 u71 71)⟩,⟨Z1201,(R u128 Z2905 128),(R Z5954 u68 68),Z7434⟩⟩,⟨⟨(R (R Z164 u3 3) u8 8),(R u27 Z1560 27),Z3413,(R Z6666 u119 119)⟩,⟨Z677,(R (R Z2034 u8 8) u38 38),Z3760,Z6929⟩,⟨(R Z935 u66 66),(R Z2592 u113 113),(R (R Z4901 u8 8) u124 124),Z7192⟩,⟨Z1250,(R u57 (R u27 Z3003 27) 57),(R (R Z6050 u21 21) u85 85),Z7504⟩⟩,⟨⟨(R (R Z322 u3 3) u8 8),(R Z1631 u64 64),Z3495,(R (R Z6745 u68 68) u71 71)⟩,⟨Z699,(R u108 (R u106 Z2158 106) 108),Z3858,Z6998⟩,⟨Z1109,Z2768,Z5326,(R Z7281 u119 119)⟩,⟨Z1356,Z3158,(R Z6146 u71 71),(R (R (R Z7595 u21 21) u85 85) u119 119)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1737 u38 38) u42 42),Z3613,(R (R Z6791 u68 68) u119 119)⟩,⟨Z723,Z2329,Z4307,(R (R (R Z7069 u21 21) u71 71) u85 85)⟩,⟨Z1141,(R Z2828 u51 51),Z5361,Z7347⟩,⟨(R u91 (R u76 Z1426 76) 91),Z3209,(R Z6286 u119 119),(R Z7757 u119 119)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u3 3),Z1533,Z3372,Z6510⟩,⟨Z643,(R u101 Z1937 101),Z3691,(R (R Z6881 u68 68) u119 119)⟩,⟨Z811,Z2560,(R (R Z4823 u8 8) u124 124),(R Z7134 u71 71)⟩,⟨Z1208,(R u121 Z2941 121),(R Z5974 u68 68),Z7450⟩⟩,⟨⟨Z247,(R u91 Z1584 91),Z3441,(R Z6715 u68 68)⟩,⟨Z681,(R (R Z2061 u103 103) u112 112),Z3778,Z6956⟩,⟨Z1001,(R u116 Z2686 116),Z5076,(R (R Z7217 u21 21) u85 85)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z3076 u44 44) u52 52),Z6078,(R Z7555 u119 119)⟩⟩,⟨⟨Z394,(R u128 Z1647 128),Z3546,(R (R (R Z6751 u21 21) u68 68) u85 85)⟩,⟨Z704,(R (R (R Z2195 u35 35) u44 44) u47 47),Z3862,(R Z7034 u119 119)⟩,⟨Z1113,(R Z2778 u38 38),Z5336,(R (R Z7307 u21 21) u85 85)⟩,⟨(R u91 Z1379 91),(R Z3181 u64 64),(R (R Z6182 u21 21) u85 85),(R (R Z7620 u21 21) u85 85)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R (R Z1843 u35 35) u44 44) u52 52),Z3620,(R (R (R Z6806 u21 21) u68 68) u85 85)⟩,⟨Z732,(R (R Z2354 u38 38) u42 42),(R Z4752 u8 8),(R Z7076 u71 71)⟩,⟨Z1147,Z2859,Z5372,(R Z7386 u119 119)⟩,⟨Z1470,(R u128 (R u111 Z3247 111) 128),Z6338,Z1470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1546,Z3378,(R Z6562 u119 119)⟩,⟨(R (R Z669 u69 69) u73 73),(R u101 Z1941 101),Z3719,Z6905⟩,⟨Z883,(R Z2567 u52 52),(R Z4834 u8 8),(R (R Z7175 u21 21) u85 85)⟩,⟨(R Z1222 u8 8),(R u57 Z2948 57),(R Z5998 u68 68),(R Z7486 u119 119)⟩⟩,⟨⟨(R Z272 u38 38),(R u91 Z1592 91),Z3449,(R Z6721 u68 68)⟩,⟨Z685,(R u108 (R u106 Z2144 106) 108),Z3823,(R (R Z6963 u21 21) u85 85)⟩,⟨(R u116 Z1028 116),(R u37 Z2712 37),Z5104,(R (R (R Z7225 u21 21) u85 85) u119 119)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u57 Z3118 57),(R Z6114 u71 71),(R (R Z7575 u21 21) u85 85)⟩⟩,⟨⟨(R (R Z401 u68 68) u71 71),(R u128 Z1652 128),Z3572,(R (R Z6762 u68 68) u119 119)⟩,⟨Z708,(R u37 Z2285 37),Z3874,(R Z7047 u71 71)⟩,⟨Z1133,Z2796,(R Z5342 u100 100),(R (R Z7326 u21 21) u85 85)⟩,⟨(R u27 Z1396 27),(R u128 Z3195 128),(R Z6226 u119 119),Z7644⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R u37 Z1883 37),Z3637,(R (R (R Z6812 u21 21) u68 68) u85 85)⟩,⟨(R u111 Z754 111),(R (R u111 (R (R Z2429 u103 103) u107 107) 111) u112 112),(R Z4785 u8 8),(R Z7087 u71 71)⟩,⟨Z1158,Z2875,Z5417,Z7403⟩,⟨(R Z1499 u85 85),(R u128 (R Z3312 u124 124) 128),Z6370,(R Z1499 u85 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1551,Z3386,Z6618⟩,⟨Z673,(R u37 Z1974 37),Z3746,(R Z6915 u119 119)⟩,⟨(R (R Z930 u66 66) u81 81),(R u116 Z2581 116),(R Z4855 u8 8),Z7180⟩,⟨(R Z1227 u8 8),(R u121 (R u106 Z2978 106) 121),(R (R Z6023 u68 68) u119 119),(R (R Z7493 u21 21) u85 85)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1614,Z3472,(R (R Z6733 u68 68) u71 71)⟩,⟨Z689,(R u108 (R u106 Z2154 106) 108),Z3835,Z6972⟩,⟨Z1095,Z2755,Z5313,Z7254⟩,⟨Z1330,(R u121 Z3138 121),(R Z6122 u71 71),(R (R Z7585 u21 21) u85 85)⟩⟩,⟨⟨(R Z405 u68 68),(R u37 (R u1 Z1678 1) 37),Z3589,(R (R Z6777 u68 68) u119 119)⟩,⟨Z714,(R u101 Z2311 101),Z3881,(R Z7058 u71 71)⟩,⟨Z1137,Z2803,Z5351,Z7335⟩,⟨(R u27 Z1403 27),(R u128 Z3200 128),Z6254,Z7675⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R u101 Z1892 101),Z3656,(R Z6823 u68 68)⟩,⟨Z777,(R u111 (R (R Z2434 u103 103) u107 107) 111),(R Z4799 u8 8),(R (R (R Z7099 u21 21) u71 71) u85 85)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R u128 Z2900 128),(R Z5547 u100 100),(R (R Z7415 u21 21) u85 85)⟩,⟨Z1504,Z3317,(R (R Z6406 u21 21) u85 85),Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1513,Z3352,(R (R Z6438 u21 21) u85 85)⟩,⟨Z628,(R u101 Z1934 101),Z3670,(R Z6860 u68 68)⟩,⟨(R (R Z803 u8 8) u12 12),Z2541,(R (R Z4816 u8 8) u100 100),(R Z7122 u71 71)⟩,⟨Z1202,(R u57 Z2916 57),(R (R Z5958 u68 68) u71 71),(R Z7442 u119 119)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u27 Z1565 27),Z3415,(R Z6702 u119 119)⟩,⟨Z678,(R (R Z2035 u8 8) u38 38),Z3769,(R Z6930 u119 119)⟩,⟨(R u27 Z941 27),(R u116 (R u115 Z2674 115) 116),Z5059,Z7194⟩,⟨Z1251,(R u57 (R u27 Z3012 27) 57),Z6058,Z7512⟩⟩,⟨⟨(R (R Z323 u3 3) u8 8),(R u128 Z1641 128),Z3508,(R (R (R Z6746 u68 68) u71 71) u119 119)⟩,⟨Z701,(R u106 Z2161 106),Z3859,(R Z6999 u119 119)⟩,⟨Z1110,Z2771,Z5327,(R (R Z7294 u21 21) u85 85)⟩,⟨Z1357,Z3166,(R Z6158 u71 71),(R (R Z7606 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z1761 u66 66) u97 97) u100 100),Z3614,(R (R (R Z6793 u21 21) u68 68) u85 85)⟩,⟨Z724,Z2345,Z4405,(R Z7070 u71 71)⟩,⟨(R Z1143 u85 85),(R Z2829 u51 51),Z5362,Z7359⟩,⟨(R u91 (R u76 Z1428 76) 91),Z3211,Z6294,(R Z7766 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1535,Z3373,(R Z6526 u119 119)⟩,⟨(R (R Z665 u69 69) u73 73),(R u101 Z1938 101),Z3694,(R (R (R Z6888 u21 21) u71 71) u85 85)⟩,⟨(R u76 Z814 76),(R Z2563 u52 52),(R Z4824 u8 8),(R (R Z7135 u71 71) u119 119)⟩,⟨Z1210,(R u121 Z2944 121),(R (R (R Z5978 u21 21) u68 68) u85 85),(R Z7451 u119 119)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R u91 Z1585 91),Z3443,(R Z6716 u68 68)⟩,⟨Z682,(R (R (R Z2062 u100 100) u103 103) u112 112),Z3810,(R Z6957 u119 119)⟩,⟨Z1006,(R (R u116 (R Z2699 u100 100) 116) u124 124),Z5077,(R (R Z7219 u21 21) u85 85)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z3077 u44 44) u52 52) u64 64),Z6090,(R (R Z7568 u21 21) u85 85)⟩⟩,⟨⟨Z395,(R u128 Z1648 128),Z3550,(R Z6754 u68 68)⟩,⟨Z705,Z2276,Z3866,(R Z7038 u71 71)⟩,⟨Z1114,Z2783,Z5338,(R (R Z7321 u21 21) u85 85)⟩,⟨(R u91 Z1383 91),(R u128 Z3186 128),Z6202,(R (R (R Z7621 u21 21) u85 85) u119 119)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R u37 Z1879 37),Z3632,(R (R (R Z6807 u21 21) u68 68) u85 85)⟩,⟨Z735,(R (R Z2355 u38 38) u42 42),(R (R Z4761 u8 8) u112 112),(R (R Z7080 u71 71) u119 119)⟩,⟨Z1148,Z2862,(R (R Z5400 u112 112) u124 124),(R Z7395 u119 119)⟩,⟨Z1476,(R u128 Z3292 128),(R Z6342 u119 119),Z1476⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1547,Z3380,(R Z6563 u119 119)⟩,⟨(R (R Z670 u69 69) u73 73),Z1957,Z3742,Z6906⟩,⟨Z896,(R u116 Z2578 116),(R Z4836 u8 8),Z7176⟩,⟨Z1223,(R u57 Z2950 57),(R Z6006 u68 68),(R (R Z7489 u21 21) u85 85)⟩⟩,⟨⟨Z287,(R u91 Z1597 91),Z3463,(R Z6728 u68 68)⟩,⟨Z686,(R u108 (R u106 Z2145 106) 108),Z3824,(R (R Z6965 u21 21) u85 85)⟩,⟨(R u116 Z1030 116),(R u101 Z2734 101),Z5125,Z7230⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u121 Z3132 121),(R (R (R Z6117 u21 21) u71 71) u85 85),(R (R Z7578 u21 21) u85 85)⟩⟩,⟨⟨(R (R Z402 u68 68) u71 71),Z1653,Z3574,(R (R (R Z6766 u21 21) u68 68) u85 85)⟩,⟨Z711,(R u111 (R u101 Z2304 101) 111),Z3875,(R (R Z7051 u71 71) u119 119)⟩,⟨Z1134,Z2800,(R Z5345 u112 112),(R (R (R Z7330 u21 21) u85 85) u119 119)⟩,⟨(R u27 Z1398 27),(R u128 Z3196 128),Z6238,Z7646⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),(R u37 Z1885 37),Z3639,(R (R (R Z6815 u21 21) u68 68) u85 85)⟩,⟨(R u111 Z760 111),(R (R u111 (R (R Z2430 u103 103) u107 107) 111) u112 112),(R Z4788 u8 8),(R Z7089 u71 71)⟩,⟨Z1167,(R u128 (R u116 Z2896 116) 128),Z5420,(R Z7409 u119 119)⟩,⟨Z1500,(R u128 (R (R Z3313 u112 112) u124 124) 128),Z6378,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1552,Z3388,Z6619⟩,⟨Z674,Z2011,Z3749,Z6920⟩,⟨(R (R Z932 u66 66) u81 81),(R u116 Z2582 116),(R Z4857 u8 8),Z7182⟩,⟨Z1238,(R u121 Z2979 121),(R Z6030 u71 71),(R (R Z7495 u21 21) u85 85)⟩⟩,⟨⟨(R Z297 u69 69),Z1620,Z3475,(R (R (R (R Z6735 u21 21) u68 68) u71 71) u85 85)⟩,⟨Z690,(R u108 (R u106 Z2155 106) 108),Z3837,Z6976⟩,⟨Z1106,Z2758,Z5314,(R Z7255 u119 119)⟩,⟨Z1344,(R u121 Z3142 121),(R Z6126 u71 71),(R (R Z7589 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z408 1),Z1712,Z3593,(R (R (R Z6780 u21 21) u68 68) u85 85)⟩,⟨Z715,(R u111 (R u101 Z2313 101) 111),Z3882,(R Z7065 u71 71)⟩,⟨Z1138,Z2804,Z5352,Z7340⟩,⟨(R u91 Z1421 91),Z3201,Z6262,(R Z7676 u119 119)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R u101 Z1901 101),Z3661,(R Z6829 u68 68)⟩,⟨Z781,Z2450,(R Z4802 u8 8),(R (R (R Z7101 u21 21) u71 71) u85 85)⟩,⟨(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119),(R u128 (R u116 Z2902 116) 128),(R Z5568 u112 112),(R (R Z7417 u21 21) u85 85)⟩,⟨Z1506,Z3321,(R (R Z6410 u21 21) u85 85),Z1506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1519,Z3353,(R (R (R Z6442 u21 21) u85 85) u119 119)⟩,⟨Z640,(R u101 Z1935 101),Z3689,(R Z6871 u68 68)⟩,⟨Z806,Z2547,(R Z4820 u8 8),(R (R Z7126 u71 71) u119 119)⟩,⟨Z1205,(R u57 Z2929 57),(R Z5962 u68 68),Z7445⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u27 Z1566 27),Z3417,(R (R Z6713 u68 68) u71 71)⟩,⟨Z679,(R (R (R Z2058 u100 100) u103 103) u112 112),Z3775,(R Z6944 u119 119)⟩,⟨Z989,(R u116 (R u115 Z2677 115) 116),Z5073,(R Z7200 u119 119)⟩,⟨Z1252,(R u57 (R u27 Z3015 27) 57),Z6062,Z7540⟩⟩,⟨⟨(R Z324 u8 8),(R u128 Z1642 128),Z3512,(R Z6748 u68 68)⟩,⟨Z702,(R u106 Z2162 106),Z3860,Z7024⟩,⟨Z1111,(R Z2776 u38 38),Z5328,Z7297⟩,⟨(R u27 Z1377 27),Z3175,(R (R Z6162 u71 71) u119 119),(R (R Z7609 u21 21) u85 85)⟩⟩,⟨⟨Z459,Z1831,Z3615,(R Z6796 u68 68)⟩,⟨Z726,(R (R Z2351 u38 38) u42 42),Z4407,(R Z7071 u71 71)⟩,⟨(R Z1144 u85 85),Z2830,(R Z5370 u124 124),(R Z7360 u119 119)⟩,⟨Z1447,(R (R Z3234 u47 47) u64 64),(R (R Z6298 u21 21) u85 85),Z7805⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1539,Z3375,Z6546⟩,⟨(R (R Z666 u69 69) u73 73),(R u101 Z1939 101),Z3696,(R (R Z6899 u71 71) u119 119)⟩,⟨(R Z827 u112 112),(R Z2564 u52 52),(R Z4827 u8 8),(R Z7160 u71 71)⟩,⟨Z1214,(R (R u121 (R Z2945 u113 113) 121) u123 123),(R Z5986 u68 68),Z7476⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R u91 Z1590 91),Z3445,(R (R (R Z6718 u21 21) u68 68) u85 85)⟩,⟨Z683,(R Z2086 u42 42),Z3811,(R (R Z6959 u21 21) u85 85)⟩,⟨(R Z1011 u52 52),Z2700,(R Z5085 u124 124),(R (R Z7221 u21 21) u85 85)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R u57 Z3106 57),(R Z6094 u119 119),(R (R Z7570 u21 21) u85 85)⟩⟩,⟨⟨Z399,(R u128 Z1650 128),Z3564,(R Z6758 u68 68)⟩,⟨Z706,(R u37 Z2281 37),Z3868,(R Z7042 u71 71)⟩,⟨Z1115,Z2784,Z5340,(R (R Z7322 u21 21) u85 85)⟩,⟨(R (R u91 (R (R Z1393 u75 75) u83 83) 91) u123 123),Z3192,Z6210,(R (R (R Z7630 u21 21) u85 85) u119 119)⟩⟩,⟨⟨(R Z484 u42 42),(R u37 Z1880 37),Z3633,(R (R (R Z6808 u21 21) u68 68) u85 85)⟩,⟨(R Z750 u47 47),(R Z2379 u112 112),(R Z4764 u8 8),(R (R (R Z7082 u21 21) u71 71) u85 85)⟩,⟨Z1155,Z2863,(R Z5415 u124 124),(R (R Z7398 u21 21) u85 85)⟩,⟨Z1483,(R u128 Z3299 128),(R (R Z6350 u21 21) u85 85),Z1483⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1549,Z3382,Z6606⟩,⟨Z671,(R u37 Z1961 37),Z3743,Z6911⟩,⟨Z904,(R u116 Z2579 116),(R Z4838 u8 8),Z7177⟩,⟨(R Z1224 u8 8),(R u57 Z2953 57),(R Z6018 u68 68),(R (R Z7490 u21 21) u85 85)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u91 Z1598 91),Z3469,(R (R Z6729 u68 68) u119 119)⟩,⟨Z687,(R u108 (R u106 Z2147 106) 108),Z3830,(R (R Z6968 u21 21) u85 85)⟩,⟨(R u116 Z1033 116),(R (R (R Z2748 u85 85) u113 113) u119 119),Z5195,Z7238⟩,⟨Z1324,(R u121 Z3136 121),(R (R (R Z6118 u21 21) u71 71) u85 85),(R (R Z7580 u21 21) u85 85)⟩⟩,⟨⟨(R Z403 u71 71),(R u37 (R u1 Z1666 1) 37),Z3575,(R Z6769 u68 68)⟩,⟨Z712,(R u101 Z2307 101),Z3879,(R Z7056 u71 71)⟩,⟨Z1135,Z2801,(R Z5349 u124 124),Z7332⟩,⟨(R u27 Z1399 27),(R u128 Z3198 128),(R (R Z6242 u21 21) u85 85),Z7661⟩⟩,⟨⟨(R u27 Z524 27),(R (R u37 Z1888 37) u38 38),Z3641,(R (R (R (R Z6816 u21 21) u68 68) u85 85) u119 119)⟩,⟨(R u111 Z766 111),(R (R u111 (R Z2432 u103 103) 111) u112 112),(R Z4795 u8 8),(R (R Z7093 u71 71) u119 119)⟩,⟨Z1168,(R u116 Z2897 116),Z5441,(R (R Z7412 u21 21) u85 85)⟩,⟨Z1501,(R u128 (R (R Z3315 u112 112) u124 124) 128),(R Z6394 u119 119),Z1501⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R u27 Z1554 27),Z3390,(R Z6622 u119 119)⟩,⟨Z675,Z2016,Z3756,Z6921⟩,⟨(R (R Z933 u66 66) u81 81),(R u116 Z2583 116),(R (R Z4864 u8 8) u100 100),(R Z7186 u119 119)⟩,⟨Z1248,(R u121 Z2981 121),Z6038,(R (R Z7498 u21 21) u85 85)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1623,Z3479,(R (R Z6738 u68 68) u71 71)⟩,⟨Z691,(R u108 (R u106 Z2156 106) 108),Z3839,Z6979⟩,⟨Z1107,Z2762,Z5315,Z7269⟩,⟨Z1350,(R u121 Z3143 121),(R Z6130 u71 71),(R (R Z7591 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1734 u38 38) u42 42),Z3596,(R Z6783 u68 68)⟩,⟨Z717,(R u111 (R u101 Z2316 101) 111),Z3883,(R (R Z7066 u71 71) u119 119)⟩,⟨Z1139,Z2805,(R Z5356 u112 112),(R Z7341 u119 119)⟩,⟨(R u91 Z1422 91),Z3203,Z6270,Z7691⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3663,(R (R Z6837 u68 68) u119 119)⟩,⟨(R (R Z798 u8 8) u12 12),(R (R (R Z2458 u44 44) u47 47) u64 64),(R Z4809 u8 8),(R (R (R Z7104 u21 21) u71 71) u85 85)⟩,⟨(R (R (R Z1199 u71 71) u83 83) u119 119),(R u128 (R u116 Z2903 116) 128),(R Z5581 u124 124),(R (R Z7420 u21 21) u85 85)⟩,⟨Z1507,Z3322,(R (R Z6411 u21 21) u85 85),Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1526,Z3359,(R Z6486 u119 119)⟩,⟨Z642,(R u101 Z1936 101),Z3690,(R (R Z6872 u68 68) u119 119)⟩,⟨(R u76 Z808 76),Z2558,(R Z4822 u8 8),(R Z7131 u71 71)⟩,⟨Z1206,(R u121 Z2934 121),(R Z5966 u68 68),Z7447⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u27 Z1572 27),Z3420,(R Z6714 u68 68)⟩,⟨Z680,(R (R (R Z2059 u100 100) u103 103) u112 112),Z3776,(R (R Z6946 u21 21) u85 85)⟩,⟨Z995,(R u116 (R u115 Z2680 115) 116),Z5075,(R (R Z7215 u21 21) u85 85)⟩,⟨Z1253,(R (R (R Z3073 u44 44) u52 52) u64 64),Z6070,Z7554⟩⟩,⟨⟨Z393,Z1646,Z3545,(R Z6749 u68 68)⟩,⟨Z703,(R u106 Z2168 106),Z3861,(R Z7025 u119 119)⟩,⟨Z1112,(R Z2777 u38 38),Z5329,Z7304⟩,⟨(R u91 Z1378 91),Z3178,Z6170,(R (R (R Z7610 u21 21) u85 85) u119 119)⟩⟩,⟨⟨(R Z480 u12 12),(R (R (R Z1842 u35 35) u44 44) u52 52),Z3616,(R (R Z6804 u68 68) u119 119)⟩,⟨Z729,(R Z2353 u38 38),(R Z4751 u8 8),(R Z7072 u71 71)⟩,⟨(R Z1145 u85 85),(R Z2832 u51 51),Z5371,Z7385⟩,⟨(R Z1469 u21 21),(R u128 (R u111 Z3240 111) 128),Z6318,(R Z7840 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1540,Z3376,Z6558⟩,⟨(R Z668 u69 69),(R u101 Z1940 101),Z3706,Z6901⟩,⟨(R Z852 u21 21),(R Z2565 u52 52),(R Z4832 u8 8),(R (R Z7161 u71 71) u119 119)⟩,⟨Z1219,(R u57 Z2947 57),(R Z5990 u68 68),(R Z7477 u119 119)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R u91 Z1591 91),Z3446,(R Z6719 u68 68)⟩,⟨Z684,(R u121 (R u106 Z2096 106) 121),Z3816,(R (R Z6961 u21 21) u85 85)⟩,⟨(R Z1014 u52 52),(R u37 Z2703 37),Z5086,(R (R Z7224 u21 21) u85 85)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R u57 Z3112 57),(R Z6102 u71 71),(R (R Z7572 u21 21) u85 85)⟩⟩,⟨⟨(R (R Z400 u68 68) u71 71),(R u128 Z1651 128),Z3566,(R Z6761 u68 68)⟩,⟨Z707,(R u37 Z2284 37),Z3873,(R Z7043 u71 71)⟩,⟨Z1132,Z2794,Z5341,(R (R Z7324 u21 21) u85 85)⟩,⟨(R u27 Z1395 27),Z3194,Z6222,(R Z7641 u119 119)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R u37 Z1881 37),Z3635,(R (R (R Z6810 u21 21) u68 68) u85 85)⟩,⟨Z753,(R u111 Z2424 111),(R Z4770 u8 8),(R Z7085 u71 71)⟩,⟨Z1157,Z2869,(R Z5416 u124 124),Z7401⟩,⟨(R Z1495 u85 85),(R u128 Z3305 128),Z6358,(R Z1495 u85 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1550,Z3384,Z6617⟩,⟨Z672,(R u37 Z1962 37),Z3745,Z6914⟩,⟨Z924,(R u116 Z2580 116),(R (R Z4849 u8 8) u100 100),Z7178⟩,⟨(R Z1225 u8 8),(R u121 Z2977 121),(R (R Z6022 u68 68) u119 119),(R (R Z7491 u21 21) u85 85)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1606,Z3471,(R (R Z6732 u68 68) u71 71)⟩,⟨Z688,(R u106 Z2150 106),Z3833,(R (R (R Z6969 u21 21) u85 85) u119 119)⟩,⟨(R (R Z1036 u68 68) u83 83),Z2753,Z5208,Z7242⟩,⟨Z1329,(R u121 Z3137 121),(R (R (R Z6119 u21 21) u71 71) u85 85),(R (R Z7582 u21 21) u85 85)⟩⟩,⟨⟨(R (R Z404 u68 68) u71 71),(R u37 (R u1 Z1677 1) 37),Z3577,(R Z6776 u68 68)⟩,⟨Z713,(R u101 Z2310 101),Z3880,(R Z7057 u71 71)⟩,⟨Z1136,Z2802,Z5350,Z7333⟩,⟨(R u27 Z1401 27),(R u128 Z3199 128),Z6250,Z7664⟩⟩,⟨⟨(R u27 Z531 27),(R u101 Z1891 101),Z3652,(R Z6819 u68 68)⟩,⟨(R (R Z771 u71 71) u75 75),(R (R u111 (R (R Z2433 u103 103) u107 107) 111) u112 112),(R Z4797 u8 8),(R (R (R Z7097 u21 21) u71 71) u85 85)⟩,⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R u116 Z2898 116),Z5517,(R (R Z7413 u21 21) u85 85)⟩,⟨Z1503,(R u128 (R (R Z3316 u112 112) u124 124) 128),(R (R Z6402 u21 21) u85 85),Z1503⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R u27 Z1558 27),Z3412,Z6662⟩,⟨Z676,(R (R Z2033 u8 8) u38 38),Z3758,Z6926⟩,⟨(R (R Z934 u66 66) u81 81),Z2586,(R (R Z4898 u8 8) u124 124),(R (R Z7189 u21 21) u85 85)⟩,⟨Z1249,(R u121 (R u106 Z2982 106) 121),Z6046,(R (R (R Z7499 u21 21) u85 85) u119 119)⟩⟩,⟨⟨(R (R Z321 u3 3) u8 8),(R Z1629 u64 64),Z3483,(R (R Z6742 u68 68) u71 71)⟩,⟨Z698,(R u108 (R u106 Z2157 106) 108),Z3854,Z6986⟩,⟨Z1108,Z2766,Z5316,(R Z7270 u119 119)⟩,⟨Z1354,(R u121 Z3144 121),(R Z6138 u71 71),(R (R Z7594 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z415 1),(R Z1735 u38 38),Z3603,(R Z6790 u68 68)⟩,⟨Z722,(R u111 (R u101 Z2317 101) 111),Z4305,(R Z7068 u71 71)⟩,⟨Z1140,(R Z2827 u51 51),(R Z5360 u124 124),Z7343⟩,⟨(R u91 (R u76 Z1423 76) 91),Z3204,Z6282,(R Z7695 u119 119)⟩⟩,⟨⟨(R u76 (R (R Z612 u68 68) u75 75) 76),(R u101 Z1932 101),Z3666,(R Z6845 u68 68)⟩,⟨(R (R Z799 u8 8) u12 12),(R (R (R Z2460 u44 44) u47 47) u64 64),(R Z4813 u8 8),(R (R (R (R Z7105 u21 21) u71 71) u85 85) u119 119)⟩,⟨(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119),(R u116 Z2904 116),(R Z5600 u107 107),(R (R (R Z7421 u21 21) u85 85) u119 119)⟩,⟨Z1510,Z3341,(R (R Z6418 u21 21) u85 85),Z1510⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14296 ok14296)
