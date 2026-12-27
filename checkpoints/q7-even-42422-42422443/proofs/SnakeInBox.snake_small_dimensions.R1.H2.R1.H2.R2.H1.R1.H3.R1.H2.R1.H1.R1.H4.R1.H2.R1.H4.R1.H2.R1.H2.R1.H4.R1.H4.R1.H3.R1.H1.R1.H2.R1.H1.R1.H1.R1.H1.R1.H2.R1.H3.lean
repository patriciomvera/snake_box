import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s33735 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539287) (lf 8707755012281399296048) (lf 57349)) (node (lf 88255274414894044026257412) (lf 105563317338136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11658900736126092673052) (lf 9371900858127027437632) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 139104127590573) (lf 8191020979543525720078) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 756688309476966532) (lf 11678081070) (lf 9445732885811436437596) (lf 756688309476966532)) (node (lf 1400875) (lf 12080513076) (lf 1400875) (lf 1400875)) (node (lf 1925339) (lf 1112518862144634928) (lf 1925339) (lf 1925339)) (node (lf 7852564565) (lf 8707583860102396117012) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429642899) (lf 1134992877333479452) (lf 14429642899) (lf 14429642899)) (node (lf 97318524510351) (lf 810731503327019032) (lf 97318524510351) (lf 97318524510351)) (node (lf 16980353243) (lf 972852292208508936) (lf 16980353243) (lf 16980353243)) (node (lf 141304224653533) (lf 15570108442) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 87971467526284) (lf 1116999922052169780) (lf 87971467526284) (lf 87971467526284)) (node (lf 93696104730989123072213014) (lf 8486529180390187106332) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9003074085041039229092) (lf 9445399575458545303564) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260687) (lf 8707863089876363362336) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204363) (lf 3539301) (lf 120960775323736) (lf 1204363)) (node (lf 8412490009117514285188) (lf 117658213859356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325087) (lf 1135043453861691504) (lf 12819325087) (lf 12819325087)) (node (lf 140203773452463) (lf 8117288046444081840142) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1215997190170861574) (lf 1138800) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1417261) (lf 136352327729216) (lf 1417261) (lf 1417261)) (node (lf 51133264076821) (lf 17181335680) (lf 51133264076821) (lf 51133264076821)) (node (lf 974935) (lf 127553281785876) (lf 974935) (lf 974935))) (node (node (lf 88520954929301) (lf 878300894658461736) (lf 88520954929301) (lf 88520954929301)) (node (lf 8781442908838841073806) (lf 9372080980121890029592) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 17114587351) (lf 8117306057544056471560) (lf 17114587351) (lf 17114587351)) (node (lf 140204578824383) (lf 1153042459476590618) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88521357582479) (lf 954870336271843392) (lf 88521357582479) (lf 88521357582479)) (node (lf 1515577) (lf 8412490009113151242280) (lf 1515577) (lf 1515577)) (node (lf 9076870068535266394278) (lf 8117288045344570212364) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178785) (lf 130852890460196) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 130857453863016) (lf 11074084997)) (node (lf 15503515783) (lf 139648580960286) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695649) (lf 972875935332892686) (lf 141300197695649) (lf 141300197695649)) (node (lf 13577380161132323242088) (lf 8191147080333092323342) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 46731190542357) (lf 878307490654584856) (lf 46731190542357) (lf 46731190542357)) (node (lf 59926672416781) (lf 17046683760) (lf 59926672416781) (lf 59926672416781)) (node (lf 9076770979996205891734) (lf 1153051258992459884) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445854497302812360888) (lf 8781650059574266019860) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7969822190145161576584) (lf 878304193461829676) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11216124835161333678124) (lf 9150341751067296202780) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1810649) (lf 122054918258696) (lf 1810649) (lf 1810649)) (node (lf 70926621089857) (lf 8117333092335960277024) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 35736342732825) (lf 1117009268907638868) (lf 35736342732825) (lf 35736342732825)) (node (lf 12416524441) (lf 783720900679024684) (lf 12416524441) (lf 12416524441)) (node (lf 13282196226605860044840) (lf 120955675049996) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326251) (lf 118758665027626) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 9445777909713082318918) (lf 11208351879)) (node (lf 97318121824393) (lf 125355869110316) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503909063) (lf 10738393120) (lf 15503909063) (lf 15503909063)) (node (lf 2023635) (lf 8781695092272004923406) (lf 2023635) (lf 2023635))) (node (node (lf 117110136348821) (lf 810733704162213916) (lf 117110136348821) (lf 117110136348821)) (node (lf 1062946280693907620) (lf 7084261376612771282968) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16711885013) (lf 7969633025762309292040) (lf 16711885013) (lf 16711885013)) (node (lf 16846119099) (lf 792726996127137818) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946378253) (lf 1035923581135798318) (lf 1946378253) (lf 1946378253)) (node (lf 1532083) (lf 7084360458003596869660) (lf 1532083) (lf 1532083)) (node (lf 15504007331) (lf 9445795890026731372552) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 130852622024736) (lf 3514795) (lf 3514795))) (node (node (lf 864779649745649816) (lf 1135033563021803622) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 3959857197) (lf 9371981913024715604014) (lf 3959857197) (lf 3959857197)) (node (lf 15906726059) (lf 9445705820233207054348) (lf 15906726059) (lf 15906726059)) (node (lf 3277117) (lf 8707854088174666743850) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 286727) (lf 3195229) (lf 8781623053369664536624) (lf 286727)) (node (lf 99517413499043) (lf 126454038577176) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523358271) (lf 1135023662652325972) (lf 8523358271) (lf 8523358271)) (node (lf 138554371768492) (lf 765690004797341710) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1155085) (lf 12483387450) (lf 9445777922907221852254) (lf 1155085)) (node (lf 1342104577880981547) (lf 105565599039546) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 893021) (lf 14496981080) (lf 893021) (lf 893021)) (node (lf 16712114389) (lf 7969732111551181389844) (lf 16712114389) (lf 16712114389))) (node (node (lf 7895918115861830975622) (lf 864777999202385950) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015240155279) (lf 837753101091291160) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832803997) (lf 1071931485487054856) (lf 14832803997) (lf 14832803997)) (node (lf 1153060609606975708) (lf 972886377069330458) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 120956816359564) (lf 878307492936286266) (lf 120956816359564) (lf 120956816359564)) (node (lf 1515671) (lf 1035913683719208988) (lf 1515671) (lf 1515671)) (node (lf 1099008067021611172) (lf 9395453964) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3195157) (lf 7305676355290286866468) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3211625) (lf 130856380121176) (lf 1597587)) (node (lf 1368103) (lf 136349911810076) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 16577003528) (lf 17114325151) (lf 17114325151)) (node (lf 139654017630382) (lf 6493992582353198022670) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 95667109314694) (lf 16912572540) (lf 95667109314694) (lf 95667109314694)) (node (lf 59926672416811) (lf 138552693194836) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510330785941) (lf 990910677290549336) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023639) (lf 8117459186528457113620) (lf 2023639) (lf 2023639))) (node (node (lf 88520954912905) (lf 954870334661230632) (lf 88520954912905) (lf 88520954912905)) (node (lf 1450033) (lf 7084261378811794538524) (lf 1450033) (lf 1450033)) (node (lf 122610245099679) (lf 7969759126551875895304) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881518900173848766) (lf 1153043558988234778) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 122606218043535) (lf 1026927930309902400) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362543129) (lf 8412580081105698816040) (lf 4362543129) (lf 4362543129)) (node (lf 1908841) (lf 8781370831999322030092) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 8117540260117842952228) (lf 3178789) (lf 3178789)))) (node (node (node (lf 738671712145571973) (lf 3375481) (lf 140753461313646) (lf 738671712145571973)) (node (lf 26940786663433) (lf 102265856147496) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231119008) (lf 1112510064172433428) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13577380161132188991536) (lf 122055320911886) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 83418980732527781374738436) (lf 83572212760600) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234829) (lf 5829873772398985314328) (lf 7315234829) (lf 7315234829)) (node (lf 66526426882133) (lf 630578716367486984) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056315) (lf 765699900402040858) (lf 2056315) (lf 2056315))) (node (node (lf 1270031589472165906) (lf 107213927350316) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 106114751783085) (lf 7822194192156302082076) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810593) (lf 140746616209416) (lf 1810593) (lf 1810593)) (node (lf 141304359002305) (lf 8781415878990712094752) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1297071879269629980) (lf 117657073221718) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 4228341787) (lf 9297969755648862617644) (lf 4228341787) (lf 4228341787)) (node (lf 128108608659625) (lf 130851279847436) (lf 128108608659625) (lf 128108608659625)) (node (lf 3244337) (lf 129753781469226) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7305658333200028598407) (lf 3178881) (lf 8707854113463434182744) (lf 7305658333200028598407)) (node (lf 128104984289445) (lf 139649520484396) (lf 128104984289445) (lf 128104984289445)) (node (lf 1777863) (lf 1112507865954451488) (lf 1777863) (lf 1777863)) (node (lf 1859795) (lf 9932324884) (lf 1859795) (lf 1859795))) (node (node (lf 7822230218758660702340) (lf 864776899690758172) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1062946280693858444) (lf 8412471985918548705304) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1777817) (lf 5903624711100845686792) (lf 1777817) (lf 1777817)) (node (lf 8389615709) (lf 990885382684229658) (lf 8389615709) (lf 8389615709))) (node (node (lf 2214830101) (lf 1135014320159031342) (lf 2214830101) (lf 2214830101)) (node (lf 3557072917) (lf 8412553052910864777244) (lf 3557072917) (lf 3557072917)) (node (lf 59930430971941) (lf 7305550241306580729868) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211529) (lf 8707755003485306273824) (lf 3211529) (lf 3211529))) (node (node (lf 11476967587) (lf 139651063988336) (lf 11476967587) (lf 11476967587)) (node (lf 8389091373) (lf 9298023803242437673012) (lf 8389091373) (lf 8389091373)) (node (lf 15772442795) (lf 8707863078881247084556) (lf 15772442795) (lf 15772442795)) (node (lf 3375425) (lf 8781650071668893925418) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3244383) (lf 8707863098672456384560) (lf 1138821)) (node (lf 125905692598437) (lf 139648178307096) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228243487) (lf 1035945569556414550) (lf 4228243487) (lf 4228243487)) (node (lf 69826572574767) (lf 990869989521309710) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 85771370446980) (lf 14228217940) (lf 9445804952201567518828) (lf 85771370446980)) (node (lf 102816082665643) (lf 136351925076026) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839167571) (lf 14899634270) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 93468420816916) (lf 16980549813) (lf 16980549813))) (node (node (lf 48930482233365) (lf 86870747643934) (lf 48930482233365) (lf 48930482233365)) (node (lf 131403384971431) (lf 9150449835259330035736) (lf 131403384971431) (lf 131403384971431)) (node (lf 69825364418591) (lf 8117288043145546956808) (lf 69825364418591) (lf 69825364418591)) (node (lf 2089087) (lf 990910671452045338) (lf 2089087) (lf 2089087))) (node (node (lf 18144022454287) (lf 107214866874426) (lf 18144022454287) (lf 18144022454287)) (node (lf 1466519) (lf 1144000075715706908) (lf 1466519) (lf 1466519)) (node (lf 61029808136231) (lf 1044912086343434252) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408153) (lf 8117360116132747804708) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3244399) (lf 129757136912476) (lf 872488965)) (node (lf 11342766243) (lf 94568603549726) (lf 11342766243) (lf 11342766243)) (node (lf 8657575969) (lf 16577036300) (lf 8657575969) (lf 8657575969)) (node (lf 62129856946225) (lf 6494019603950962294798) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1812111379) (lf 702645114081869848) (lf 1812111379) (lf 1812111379)) (node (lf 3020251149) (lf 15301738596) (lf 3020251149) (lf 3020251149)) (node (lf 1098997070630109332) (lf 1153040260453302323) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 113643749955258445950943288) (lf 8707836061681529323540) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 119309428007061) (lf 107213658914856) (lf 119309428007061) (lf 119309428007061)) (node (lf 62125695688745) (lf 9150296715071022415900) (lf 62125695688745) (lf 62125695688745)) (node (lf 17248805085) (lf 96766150443016) (lf 17248805085) (lf 17248805085)) (node (lf 70927023841393) (lf 1153051255569743898) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 999903581619609750) (lf 1116999922857476160) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8120639513) (lf 1026913081534218280) (lf 8120639513) (lf 8120639513)) (node (lf 66528037642343) (lf 6494019602851450667020) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309861) (lf 8191345250811324891172) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3473785) (lf 8781623065464292442182) (lf 2617319431)) (node (lf 31338833158153) (lf 11275206696) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 1466394) (lf 1630403) (lf 1630403)) (node (lf 111830139851395718072385586) (lf 140747018862606) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86321931657363) (lf 1135014318682636312) (lf 86321931657363) (lf 86321931657363)) (node (lf 95119232770189) (lf 7084252369413516525592) (lf 95119232770189) (lf 95119232770189)) (node (lf 1549287205854937112) (lf 5460875831733246869512) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 17114833147) (lf 990879885126008858) (lf 17114833147) (lf 17114833147))) (node (node (lf 1286173) (lf 1144021519279570988) (lf 1286173) (lf 1286173)) (node (lf 97318457409704) (lf 9150359765465805717532) (lf 97318457409704) (lf 97318457409704)) (node (lf 2105505) (lf 8191327221019652587528) (lf 2105505) (lf 2105505)) (node (lf 141304224751809) (lf 8560081971703559094304) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10805829789) (lf 1035953271707844708) (lf 10805829789) (lf 10805829789)) (node (lf 1126004372998078634) (lf 7896161321232462676012) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16712016101) (lf 8191246158425383026700) (lf 16712016101) (lf 16712016101)) (node (lf 3473717) (lf 8117459198623085019178) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1188972292462395396) (lf 10470121500) (lf 8781650096957661364312) (lf 1188972292462395396)) (node (lf 128105521225897) (lf 116559910174766) (lf 128105521225897) (lf 128105521225897)) (node (lf 15637995657) (lf 1112507866222886948) (lf 15637995657) (lf 15637995657)) (node (lf 2007157) (lf 1071938082556821524) (lf 2007157) (lf 2007157))) (node (node (lf 2080579607) (lf 963856091493089308) (lf 2080579607) (lf 2080579607)) (node (lf 61026184060943) (lf 6420241640352802766872) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832853203) (lf 81372987424776) (lf 14832853203) (lf 14832853203)) (node (lf 8658067549) (lf 972874282441244698) (lf 8658067549) (lf 8658067549))) (node (node (lf 6241394717) (lf 878307492533633076) (lf 6241394717) (lf 6241394717)) (node (lf 828761849185206420) (lf 7822284264148849655836) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 13134604257418583777316) (lf 9445372553860781031436) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3178765) (lf 8707836068278599090208) (lf 3178765) (lf 3178765))) (node (node (lf 8338730055520019054755) (lf 1144050657881211000) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8389140533) (lf 9298185932829023305780) (lf 8389140533) (lf 8389140533)) (node (lf 68727060930661) (lf 666610811921399822) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162439) (lf 108863462883376) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3342687) (lf 127556637229126) (lf 1138823)) (node (lf 125905692565637) (lf 95667980976156) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575599) (lf 1117018059967430756) (lf 12953575599) (lf 12953575599)) (node (lf 1648386740367253550) (lf 6272613639069771235342) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1171471) (lf 15301959780) (lf 1171471) (lf 1171471)) (node (lf 8633859947400709554314) (lf 117660629778496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 15839158380) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040562678857908) (lf 108861583835156) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 84628054252200188107210772) (lf 1134993976845107230) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 131403384938639) (lf 1026904285441196056) (lf 131403384938639) (lf 131403384938639)) (node (lf 1576329145188270110) (lf 9445453616455050592264) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 141304358985967) (lf 1071975465952673818) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 52229017165847) (lf 1135014320964337722) (lf 52229017165847) (lf 52229017165847)) (node (lf 1368215) (lf 7084387480700872769566) (lf 1368215) (lf 1368215)) (node (lf 131407277777063) (lf 6272613637970259607564) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244315) (lf 120957285662756) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 129757271130206) (lf 2483134469)) (node (lf 11745419427) (lf 125354929586206) (lf 11745419427) (lf 11745419427)) (node (lf 141300197744817) (lf 98415820357646) (lf 141300197744817) (lf 141300197744817)) (node (lf 70926084186217) (lf 8560054940210190172174) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161191059) (lf 878294296514854936) (lf 14161191059) (lf 14161191059)) (node (lf 26941055082509) (lf 136354877866086) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151126) (lf 1112518865097424988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641238745) (lf 8707854076080038838292) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6789122479188201341064) (lf 1144021519011135528) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62126769446953) (lf 7084306414808068325404) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967054497) (lf 8781442887394336833544) (lf 14967054497) (lf 14967054497)) (node (lf 70927023743041) (lf 8707601881097975398432) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1318945) (lf 1035944475614822484) (lf 1318945) (lf 1318945)) (node (lf 16711622837) (lf 9150620980841263448104) (lf 16711622837) (lf 16711622837)) (node (lf 62129454227497) (lf 8117360102938608271372) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195179) (lf 96768432144426) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 8560289158177139441734) (lf 10134560903)) (node (lf 89464347826477860678582280) (lf 95669054717996) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 179227241136199) (lf 122057803939866) (lf 179227241136199) (lf 179227241136199)) (node (lf 2007251) (lf 9445705821332718682126) (lf 2007251) (lf 2007251))) (node (node (lf 99516339658901) (lf 774704907143184412) (lf 99516339658901) (lf 99516339658901)) (node (lf 130304007577765) (lf 702645112269930520) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777879) (lf 6272532570977943535624) (lf 1777879) (lf 1777879)) (node (lf 17114816747) (lf 1153009474127265818) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129505521691) (lf 878307492130979886) (lf 51129505521691) (lf 51129505521691)) (node (lf 434227) (lf 7084333436405832597532) (lf 434227) (lf 434227)) (node (lf 15504023779) (lf 8191345235418162102280) (lf 15504023779) (lf 15504023779)) (node (lf 3195139) (lf 120957017227296) (lf 3195139) (lf 3195139))) (node (node (lf 106113677893785) (lf 1135032463510175844) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362559541) (lf 8486367060699206123566) (lf 4362559541) (lf 4362559541)) (node (lf 1117020816129425576) (lf 8117540246923703418892) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3424567) (lf 8707836073776157229098) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10268778631) (lf 11275427880) (lf 9445795934007196483672) (lf 10268778631)) (node (lf 8560081976655523119240) (lf 102266661453876) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15638143113) (lf 972870985987063850) (lf 15638143113) (lf 15638143113)) (node (lf 8121131061) (lf 7969714097152671875092) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671562903) (lf 85771236016156) (lf 10671562903) (lf 10671562903)) (node (lf 91277957943850287122169894) (lf 9150359763266782461976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1126021967399051474) (lf 8781316786604770230280) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 141304224768237) (lf 13288128538) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6241361933) (lf 1035935128759353396) (lf 6241361933) (lf 6241361933)) (node (lf 1098977826827436180) (lf 8412670146501176623132) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134706081112293) (lf 7969660049559096819724) (lf 134706081112293) (lf 134706081112293)) (node (lf 3293453) (lf 8560280130087163756576) (lf 3293453) (lf 3293453))) (node (node (lf 55528894308389) (lf 92369177608216) (lf 55528894308389) (lf 55528894308389)) (node (lf 8389042205) (lf 9150611983537613340730) (lf 8389042205) (lf 8389042205)) (node (lf 13429788193594314358828) (lf 81373390077966) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3293511) (lf 127555160834096) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 8117540266714912718896) (lf 155653)) (node (lf 88255274414894044227608580) (lf 116558433779736) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1564735) (lf 9150620994035402981440) (lf 1564735) (lf 1564735)) (node (lf 138554371817700) (lf 8781316789903305113614) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1155211) (lf 13087653934) (lf 8781713149551467921500) (lf 1155211)) (node (lf 32438747504683) (lf 136351522422836) (lf 32438747504683) (lf 32438747504683)) (node (lf 1794187) (lf 1112519961656279088) (lf 1794187) (lf 1794187)) (node (lf 7852564533) (lf 8781370836397368541204) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671546503) (lf 1135014318951071772) (lf 10671546503) (lf 10671546503)) (node (lf 131403519221931) (lf 9150395792063801491480) (lf 131403519221931) (lf 131403519221931)) (node (lf 14832853149) (lf 990866690986426376) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527069) (lf 15838576666) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489035404) (lf 1144013270727770164) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1515699) (lf 9150611967044938924060) (lf 1515699) (lf 1515699)) (node (lf 1062977070778040484) (lf 720652908340920332) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3293455) (lf 8781713116566119088160) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335435) (lf 3359079) (lf 122060286967896) (lf 1335435)) (node (lf 8412526037914533249156) (lf 125354795368476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325179) (lf 1144050653250650224) (lf 17114325179) (lf 17114325179)) (node (lf 139654017663206) (lf 8560009904213916385294) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 96217938911367) (lf 1597552) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941055131685) (lf 138551351017536) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308438262711230546) (lf 17181892736) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2040055) (lf 129752305074196) (lf 2040055) (lf 2040055))) (node (node (lf 84122774184073) (lf 878304193193394216) (lf 84122774184073) (lf 84122774184073)) (node (lf 8781505959783715651726) (lf 6198817663272125448220) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14967038111) (lf 8191093033839028895752) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099734106334) (lf 1044957166320730138) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 105014166282383) (lf 963875882702389312) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362543157) (lf 7084387486198430908456) (lf 4362543157) (lf 4362543157)) (node (lf 9076843046387410583718) (lf 8191075021639542636556) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211553) (lf 140748495257636) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000375941) (lf 3539313) (lf 140753058660456) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 94569274638376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197630113) (lf 972855592824274958) (lf 141300197630113) (lf 141300197630113)) (node (lf 111225898279995991999184944) (lf 108861181181966) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 46732801155093) (lf 954846693215076376) (lf 46732801155093) (lf 46732801155093)) (node (lf 3020201997) (lf 138555109113976) (lf 3020201997) (lf 3020201997)) (node (lf 9076798002144061472918) (lf 1153051255569834092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812229816) (lf 8707908119275567382548) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7969822190145161560200) (lf 878307491996762156) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11216124835161333678120) (lf 9297915703657241051164) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 17248788697) (lf 127552476479496) (lf 17248788697) (lf 17248788697)) (node (lf 14167680482238421401664) (lf 8191120068630932701216) (lf 14167680482238421401664) (lf 14167680482238421401664))) (node (node (lf 10625612834976808796184) (lf 1144030862913814612) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16711622825) (lf 6862999537914772619308) (lf 16711622825) (lf 16711622825)) (node (lf 13282196226605860028456) (lf 122055186694156) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3440943) (lf 120957688315946) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 9445795924111591833670) (lf 13355835527)) (node (lf 128104984289447) (lf 126455380754476) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503777927) (lf 16577200160) (lf 15503777927) (lf 15503777927)) (node (lf 2056419) (lf 9445795893325266255886) (lf 2056419) (lf 2056419))) (node (node (lf 6641530511650192507012) (lf 878300893853155356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8707655931444491223180) (lf 8412426949922274918424) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564368537) (lf 8190993954647226564616) (lf 14564368537) (lf 14564368537)) (node (lf 9372081034554964132026) (lf 11408850970) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51129237069837) (lf 95666840666158) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466531) (lf 9297969746852769595420) (lf 1466531) (lf 1466531)) (node (lf 15772442787) (lf 639588114645499916) (lf 15772442787) (lf 15772442787)) (node (lf 3547567) (lf 140748226822176) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 1144040762276560998) (lf 1335331) (lf 1335331)) (node (lf 3959857181) (lf 7084387492795500675124) (lf 3959857181) (lf 3959857181)) (node (lf 16040943843) (lf 8191345237617185357836) (lf 16040943843) (lf 16040943843)) (node (lf 3309885) (lf 8781641064469639168042) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 286739) (lf 3244381) (lf 8191345257408394657840) (lf 286739)) (node (lf 125905692565667) (lf 10201464856) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228341807) (lf 1144030862041284692) (lf 4228341807) (lf 4228341807)) (node (lf 1957999) (lf 792711602964217870) (lf 1957999) (lf 1957999))) (node (node (lf 1206988891270258692) (lf 13087752250) (lf 9445795937305731367006) (lf 1206988891270258692)) (node (lf 1342104577746755618) (lf 116560715481146) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 761869) (lf 16577658968) (lf 761869) (lf 761869)) (node (lf 16712114357) (lf 8117306064141126238228) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253401) (lf 878307491057238046) (lf 1253401) (lf 1253401)) (node (lf 131404458762415) (lf 9371783742546483036184) (lf 131404458762415) (lf 131404458762415)) (node (lf 16980353181) (lf 1152996279987683336) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606910172) (lf 990900775847247898) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 990879889489035404) (lf 954870335869190202) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 2023609) (lf 9150620974244193681436) (lf 2023609) (lf 2023609)) (node (lf 1892455) (lf 972854491231764492) (lf 1892455) (lf 1892455)) (node (lf 3227925) (lf 7969759141945038684196) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597603) (lf 3309929) (lf 140751984918616) (lf 1597603)) (node (lf 3154452519) (lf 138548935098396) (lf 3154452519) (lf 3154452519)) (node (lf 1581121) (lf 972875934930239496) (lf 1581121) (lf 1581121)) (node (lf 1144045712696983726) (lf 90169483231246) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95668115988618) (lf 16913031292) (lf 95668115988618) (lf 95668115988618)) (node (lf 3020251173) (lf 126458199326806) (lf 3020251173) (lf 3020251173)) (node (lf 134705007206549) (lf 1112510068735836248) (lf 134705007206549) (lf 134705007206549)) (node (lf 2039929) (lf 8191246162823429537812) (lf 2039929) (lf 2039929))) (node (node (lf 101715631349909) (lf 1026927928699289640) (lf 101715631349909) (lf 101715631349909)) (node (lf 26941189365801) (lf 7822131141761518780444) (lf 26941189365801) (lf 26941189365801)) (node (lf 1144036915530088606) (lf 8191120055436793167880) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9408965512754617893054) (lf 1062977062656868378) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122608365592719) (lf 1035935129564659776) (lf 122608365592719) (lf 122608365592719)) (node (lf 8120705081) (lf 9150449844055423057960) (lf 8120705081) (lf 8120705081)) (node (lf 62129454243941) (lf 9445453618654073847820) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195173) (lf 8191327236412815376420) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3408249) (lf 8117540278809540624454) (lf 1105927)) (node (lf 57727112241161) (lf 105564391079976) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231053472) (lf 1062947928283119636) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1007733) (lf 127552879132686) (lf 1007733) (lf 1007733))) (node (node (lf 83418980840616371656237074) (lf 107212585173016) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 97318390292645) (lf 6198808653873847435288) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106603545) (lf 6272523563778688778248) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523849851) (lf 792721498568917018) (lf 8523849851) (lf 8523849851))) (node (node (lf 1270046982769180699) (lf 1116999921515298860) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 106114751783081) (lf 8412490002516081475612) (lf 106114751783081) (lf 106114751783081)) (node (lf 17248788641) (lf 7969885227341442498568) (lf 17248788641) (lf 17248788641)) (node (lf 17249067257) (lf 9445498665645463912480) (lf 17249067257) (lf 17249067257))) (node (node (lf 1297071879269629976) (lf 117660831318102) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 3959775259) (lf 7084387488397454164012) (lf 3959775259) (lf 3959775259)) (node (lf 16712016103) (lf 140746884644876) (lf 16712016103) (lf 16712016103)) (node (lf 3309873) (lf 130853293113386) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3309953) (lf 8781641089758406606936) (lf 1122313)) (node (lf 101716168319113) (lf 98967723868206) (lf 101716168319113) (lf 101716168319113)) (node (lf 1908935) (lf 12013830180) (lf 1908935) (lf 1908935)) (node (lf 1859763) (lf 972858889278275604) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957683957892) (lf 878307490923020316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1433647) (lf 8486258962213521129496) (lf 1433647) (lf 1433647)) (node (lf 16711884953) (lf 6051198663690790535176) (lf 16711884953) (lf 16711884953)) (node (lf 8658067573) (lf 1044928579017981978) (lf 8658067573) (lf 8658067573))) (node (node (lf 51129505521685) (lf 1144021519413788718) (lf 51129505521685) (lf 51129505521685)) (node (lf 93091568007182266614972436) (lf 837755300114546716) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 13134604257418583777378) (lf 7969633027961332547596) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3227913) (lf 8117540257918819696672) (lf 3227913) (lf 3227913))) (node (node (lf 15235063971) (lf 1135043454868357240) (lf 15235063971) (lf 15235063971)) (node (lf 8389091357) (lf 954862084565925940) (lf 8389091357) (lf 8389091357)) (node (lf 16846250155) (lf 8781650055176219508748) (lf 16846250155) (lf 16846250155)) (node (lf 3440961) (lf 8781695107665167712298) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 118760544075846) (lf 1204357)) (node (lf 125906229469349) (lf 86871887822876) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341871) (lf 9150621006130030886998) (lf 8523341871) (lf 8523341871)) (node (lf 69826438291503) (lf 999877188910268430) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 94567463469188) (lf 14228676692) (lf 94567463469188) (lf 94567463469188)) (node (lf 129204361732267) (lf 138550948364346) (lf 129204361732267) (lf 129204361732267)) (node (lf 14430150867) (lf 16577708126) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 96766955749396) (lf 16443547861) (lf 16443547861))) (node (node (lf 48929945329673) (lf 107212987826206) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015105904783) (lf 9371810764144247308312) (lf 105015105904783) (lf 105015105904783)) (node (lf 192422991355990) (lf 8191075019440519381000) (lf 192422991355990) (lf 192422991355990)) (node (lf 70927023726687) (lf 999917870841004058) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 34636831121435) (lf 1116994971498381370) (lf 34636831121435) (lf 34636831121435)) (node (lf 1564839) (lf 9298275991627431346204) (lf 1564839) (lf 1564839)) (node (lf 108203214782563847118798886) (lf 1062926485121351692) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490073) (lf 8707655926492527198244) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3260783) (lf 130856648556636) (lf 1409359877)) (node (lf 11745435815) (lf 95668115193886) (lf 11745435815) (lf 11745435815)) (node (lf 70922862469153) (lf 1112507864612274188) (lf 70922862469153) (lf 70922862469153)) (node (lf 70926084202601) (lf 93468018163726) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1812127763) (lf 878287699444989976) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 136354743648356) (lf 7315234859) (lf 7315234859)) (node (lf 1098999269653364884) (lf 1062970465587003443) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113643749955258445950812216) (lf 8781623037976501747732) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 101715631349897) (lf 1116999921246863400) (lf 101715631349897) (lf 101715631349897)) (node (lf 62126769446959) (lf 6346436651858344083484) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967087265) (lf 7969786148149640167432) (lf 14967087265) (lf 14967087265)) (node (lf 70927023841345) (lf 90170691190816) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 999903581619609742) (lf 1135014321366990912) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12953526453) (lf 9150611973642008690728) (lf 12953526453) (lf 12953526453)) (node (lf 62129454243881) (lf 93467883945996) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375401) (lf 8707854084876131860516) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4764803079) (lf 3506553) (lf 8191345269503022563398) (lf 4764803079)) (node (lf 57727112224777) (lf 136350717116456) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728707) (lf 974874) (lf 1728707) (lf 1728707)) (node (lf 2023669) (lf 8117459183229922230286) (lf 2023669) (lf 2023669))) (node (node (lf 99516071190675) (lf 711654512359882780) (lf 99516071190675) (lf 99516071190675)) (node (lf 130303739125925) (lf 7822122132363240767512) (lf 130303739125925) (lf 130303739125925)) (node (lf 1549304248486494232) (lf 639585915622244360) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 16980599019) (lf 1044923081459761178) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143888236565) (lf 878300895061114926) (lf 18143888236565) (lf 18143888236565)) (node (lf 105564995961004) (lf 9297933718055750565916) (lf 105564995961004) (lf 105564995961004)) (node (lf 1153043565163249824) (lf 8560262102494514708488) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 17249050817) (lf 8707655924293503942688) (lf 17249050817) (lf 17249050817))) (node (node (lf 106113677910169) (lf 125353654616164) (lf 106113677910169) (lf 106113677910169)) (node (lf 137451705688242) (lf 9150539918246993887276) (lf 137451705688242) (lf 137451705688242)) (node (lf 136904835899561) (lf 8707754992490189996044) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522869) (lf 8560181056392919564330) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740061028098481635332) (lf 13087506460) (lf 8707908156658962727000) (lf 9740061028098481635332)) (node (lf 128104984289417) (lf 117659421818926) (lf 128104984289417) (lf 128104984289417)) (node (lf 1908953) (lf 12013879338) (lf 1908953) (lf 1908953)) (node (lf 8389599349) (lf 1153002877057450004) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838675991) (lf 963877533110681628) (lf 5838675991) (lf 5838675991)) (node (lf 25841409253391) (lf 6641602569237720039448) (lf 25841409253391) (lf 25841409253391)) (node (lf 16846135515) (lf 8191020976244990836744) (lf 16846135515) (lf 16846135515)) (node (lf 8389566557) (lf 990888681219162138) (lf 8389566557) (lf 8389566557))) (node (node (lf 1946329101) (lf 954862086377865268) (lf 1946329101) (lf 1946329101)) (node (lf 1098979476296319140) (lf 864776897878818844) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 130307766132963) (lf 666609712409772044) (lf 130307766132963) (lf 130307766132963)) (node (lf 3195149) (lf 8781623044573571514400) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 1144052856904466556) (lf 1351717) (lf 1351717)) (node (lf 8389140525) (lf 864793390553235514) (lf 8389140525) (lf 8389140525)) (node (lf 62129722662957) (lf 5903624714399380570126) (lf 62129722662957) (lf 62129722662957)) (node (lf 3211591) (lf 118759067680816) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 129755660517446) (lf 1204359)) (node (lf 125906229436549) (lf 98966515908636) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575583) (lf 9298276031209849946212) (lf 12953575583) (lf 12953575583)) (node (lf 1648386740300070958) (lf 6493974567954688507918) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 148436083138566) (lf 15302418532) (lf 148436083138566) (lf 148436083138566)) (node (lf 8633913991695816810634) (lf 125357211287616) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14698569875) (lf 16577822828) (lf 14698569875) (lf 14698569875)) (node (lf 991351) (lf 118757188632596) (lf 991351) (lf 991351))) (node (node (lf 84628054252196339615170568) (lf 1144001176099864606) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 131404458745999) (lf 1035911484695953432) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967070935) (lf 6493992579054663139336) (lf 14967070935) (lf 14967070935)) (node (lf 141304358887647) (lf 999920069864292378) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 52229017165839) (lf 1144016569262653498) (lf 52229017165839) (lf 52229017165839)) (node (lf 2023591) (lf 9298023791147809767454) (lf 2023591) (lf 2023591)) (node (lf 131407143526599) (lf 6493974566855176880140) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277083) (lf 122056797306916) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 130856782774366) (lf 2483200005)) (node (lf 15503515811) (lf 10604118046) (lf 15503515811) (lf 15503515811)) (node (lf 141300197744801) (lf 12013649934) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129722695729) (lf 96766553096206) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 945853788350218387) (lf 878297595049787416) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 59926672416805) (lf 138553901154406) (lf 59926672416805) (lf 59926672416805)) (node (lf 103367511405016791359471638) (lf 1112518865231642718) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905641238713) (lf 9445723839029763080212) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7969714099905612644488) (lf 878297596391964716) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11215908654132681343016) (lf 8412471988117571960860) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 2105567) (lf 108860778528776) (lf 2105567) (lf 2105567)) (node (lf 70926889590897) (lf 93469226123296) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 18144022470681) (lf 116557561593940) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953526441) (lf 1116985074618597416) (lf 12953526441) (lf 12953526441)) (node (lf 66527500738601) (lf 8707655913298387664908) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244331) (lf 7969786166841337839658) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 8707863110767084290118) (lf 11208302727)) (node (lf 89464347826477860678565896) (lf 98967589650476) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 179226167271430) (lf 135805524607002) (lf 179226167271430) (lf 179226167271430)) (node (lf 2007219) (lf 8191345238716696985614) (lf 2007219) (lf 2007219))) (node (node (lf 117108525703317) (lf 878296495806578716) (lf 117108525703317) (lf 117108525703317)) (node (lf 130304007577741) (lf 9150287705672744402968) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564384921) (lf 6493893499862860808200) (lf 14564384921) (lf 14564384921)) (node (lf 17114816731) (lf 11006148634) (lf 17114816731) (lf 17114816731))) (node (node (lf 15944730714125) (lf 954858787842981934) (lf 15944730714125) (lf 15944730714125)) (node (lf 483379) (lf 783712104586002460) (lf 483379) (lf 483379)) (node (lf 15772459235) (lf 8560280116893024223240) (lf 15772459235) (lf 15772459235)) (node (lf 3227907) (lf 122056528871456) (lf 3227907) (lf 3227907))) (node (node (lf 10805813401) (lf 1144039662764933220) (lf 10805813401) (lf 10805813401)) (node (lf 4362559533) (lf 9298113871936450363438) (lf 4362559533) (lf 4362559533)) (node (lf 16040960235) (lf 8191327223218675843084) (lf 16040960235) (lf 16040960235)) (node (lf 3522871) (lf 8781623050071129653290) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10268778629) (lf 13087604776) (lf 9445804941206451241048) (lf 10268778629)) (node (lf 8560118005452542083208) (lf 105565196386356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 127557845958792) (lf 1112507866625540138) (lf 127557845958792) (lf 127557845958792)) (node (lf 8389566565) (lf 8117288049742616723476) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893319) (lf 107212853608476) (lf 10268893319) (lf 10268893319)) (node (lf 91277957943850287122137102) (lf 7084360455804573614104) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1810525) (lf 765686706262458376) (lf 1810525) (lf 1810525)) (node (lf 141304224768221) (lf 14496235546) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88521223348365) (lf 98965375549492) (lf 88521223348365) (lf 88521223348365)) (node (lf 466983) (lf 954848890426392604) (lf 466983) (lf 466983)) (node (lf 130307766132901) (lf 8117234002149041668108) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162383) (lf 8707854082677108604960) (lf 3162383) (lf 3162383))) (node (node (lf 88253503491431971867082756) (lf 94568200896536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8388976669) (lf 9298185936127558189114) (lf 8388976669) (lf 8388976669)) (node (lf 139104127639781) (lf 7305577264003856629774) (lf 139104127639781) (lf 139104127639781)) (node (lf 3342663) (lf 129754184122416) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 8560262124484747264048) (lf 286725)) (node (lf 95119098552483) (lf 117657945423896) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592315) (lf 1116998268758130752) (lf 4362592315) (lf 4362592315)) (node (lf 130307833233580) (lf 720654007852548110) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1171595) (lf 12080734260) (lf 9445795936206219739228) (lf 1171595)) (node (lf 10994520702001000833058) (lf 138550545711156) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1925259) (lf 13289021510) (lf 1925259) (lf 1925259)) (node (lf 16980582645) (lf 9445453623052120358932) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429708439) (lf 1144000076588236828) (lf 14429708439) (lf 14429708439)) (node (lf 97318524477583) (lf 9297969744653746339864) (lf 97318524477583) (lf 97318524477583)) (node (lf 139103053766869) (lf 999873890375385096) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345131228) (lf 15972810778) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 120957017759892) (lf 1144021519816441908) (lf 120957017759892) (lf 120957017759892)) (node (lf 1564857) (lf 9298185919634883772444) (lf 1564857) (lf 1564857)) (node (lf 1099005867797004452) (lf 765688905285713932) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3326223) (lf 9445795903220870905888) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3408231) (lf 127557845188696) (lf 1597579)) (node (lf 8412526040113556504708) (lf 126454307012636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 1144052852273938544) (lf 12819226783) (lf 12819226783)) (node (lf 131407344877742) (lf 8707583856803861233678) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206178758790) (lf 16644137080) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3288703019) (lf 139650862661696) (lf 3288703019) (lf 3288703019)) (node (lf 102762974726248130400632852) (lf 1112510067527876678) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089207) (lf 130851816718356) (lf 2089207) (lf 2089207))) (node (node (lf 88520954929289) (lf 864783496760524840) (lf 88520954929289) (lf 88520954929289)) (node (lf 8781505959783715618958) (lf 6641539521041959993372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 17114587295) (lf 6494019600652427411464) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106302) (lf 1062971565098647578) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122606352326799) (lf 963877535526600768) (lf 122606352326799) (lf 122606352326799)) (node (lf 3825639465) (lf 7822284270745919422504) (lf 3825639465) (lf 3825639465)) (node (lf 9076870068535266164902) (lf 8560009903114404757516) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244321) (lf 7969885242734605287460) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 130857722298476) (lf 11074117765)) (node (lf 1384489) (lf 95668786282536) (lf 1384489) (lf 1384489)) (node (lf 869299194036617376) (lf 999897533097164814) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13577312605488510992432) (lf 118756785979406) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 46732801187861) (lf 954870333587488792) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234853) (lf 139654620758136) (lf 7315234853) (lf 7315234853)) (node (lf 9076798001593970114710) (lf 1153057310131617900) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9187586568371679461560) (lf 8781713109969049321492) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 32437673631771) (lf 1026927928967725100) (lf 32437673631771) (lf 32437673631771)) (node (lf 11216124835161333661736) (lf 6420241642551826022428) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14832836769) (lf 129751499767816) (lf 14832836769) (lf 14832836769)) (node (lf 141304359002361) (lf 8560054950105794822176) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1297054836638056472) (lf 1144030866671910996) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 16711622809) (lf 7084360466799689891884) (lf 16711622809) (lf 16711622809)) (node (lf 136904835916005) (lf 127552744914956) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178801) (lf 122057199960106) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 9445804931310846591046) (lf 13355901063)) (node (lf 101716705222821) (lf 11543642156) (lf 101716705222821) (lf 101716705222821)) (node (lf 127008023044231) (lf 972865486348247072) (lf 127008023044231) (lf 127008023044231)) (node (lf 2056403) (lf 720657306387431444) (lf 2056403) (lf 2056403))) (node (node (lf 7822122132367603810436) (lf 837755301926486044) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1062946280693907596) (lf 9297870665461944008728) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136903762026649) (lf 8559928836122088685576) (lf 136903762026649) (lf 136903762026649)) (node (lf 2072701) (lf 891806189405683738) (lf 2072701) (lf 2072701))) (node (node (lf 6241361947) (lf 107214061568046) (lf 6241361947) (lf 6241361947)) (node (lf 1466515) (lf 7084387479601361141788) (lf 1466515) (lf 1466515)) (node (lf 8634112179769926238370) (lf 5903597691702104670220) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3383707) (lf 7969885240535582031904) (lf 3383707) (lf 3383707))) (node (node (lf 2885984291) (lf 136352529055856) (lf 2885984291) (lf 2885984291)) (node (lf 8389091381) (lf 9297996781644673400884) (lf 8389091381) (lf 8389091381)) (node (lf 16846282987) (lf 8781641047976964751372) (lf 16846282987) (lf 16846282987)) (node (lf 3326269) (lf 8560289142783976652842) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1161947396767268868) (lf 3162463) (lf 8560280138883256778800) (lf 1161947396767268868)) (node (lf 125906229436579) (lf 136349643374616) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341791) (lf 9298276022413756923988) (lf 4228341791) (lf 4228341791)) (node (lf 69826572574823) (lf 9529671694) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95118293049477) (lf 12886040640) (lf 9445795942803289505896) (lf 95118293049477)) (node (lf 1342104577880973346) (lf 125356808634426) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 892941) (lf 14765416540) (lf 892941) (lf 892941)) (node (lf 16980549861) (lf 8191093040436098662420) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143619768329) (lf 963857191004717086) (lf 18143619768329) (lf 18143619768329)) (node (lf 131403519221903) (lf 7822284261949826400280) (lf 131403519221903) (lf 131403519221903)) (node (lf 1135028616763703452) (lf 87970057289736) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1139548161054703836) (lf 1044943972181000218) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1302559) (lf 1035935129162006586) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 1116978477548830748) (lf 1564851) (lf 1564851)) (node (lf 61029942616135) (lf 990868890009681932) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277077) (lf 96768029491236) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 122060555403356) (lf 7158066364012550996100)) (node (lf 6912548903) (lf 139648446742556) (lf 6912548903) (lf 6912548903)) (node (lf 4362477601) (lf 1112507864343838728) (lf 4362477601) (lf 4362477601)) (node (lf 62129856946281) (lf 7305649321597894688782) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 783713206178758790) (lf 17046790270) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 24741897609229) (lf 138552827412566) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098999269854716114) (lf 999917870841004083) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 70926621024345) (lf 8117540251321749930004) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 119307817394325) (lf 1035935127954047016) (lf 119307817394325) (lf 119307817394325)) (node (lf 62125695688749) (lf 7895918118056491204636) (lf 62125695688749) (lf 62125695688749)) (node (lf 14967087321) (lf 8560054936911655288840) (lf 14967087321) (lf 14967087321)) (node (lf 2105473) (lf 1153049056546455578) (lf 2105473) (lf 2105473))) (node (node (lf 855771900802154638) (lf 107215269527616) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 3825541145) (lf 8486466136592473571368) (lf 3825541145) (lf 3825541145)) (node (lf 66527500755045) (lf 90169349013516) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227941) (lf 8707836070477622345764) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1006706695) (lf 3424633) (lf 8560262136579375169606) (lf 1006706695)) (node (lf 26940786647049) (lf 125355600674856) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933327044768) (lf 1112518860265586708) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 958563) (lf 129751902421006) (lf 958563) (lf 958563))) (node (node (lf 83418980840616371454885892) (lf 1116976279800709144) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318390292621) (lf 6641530511643681980440) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882073) (lf 76974940848136) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615675) (lf 10737680410) (lf 8389615675) (lf 8389615675))) (node (node (lf 1270046982634954770) (lf 1135001673426501676) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 106114751766697) (lf 8486276978811053899804) (lf 106114751766697) (lf 106114751766697)) (node (lf 2105561) (lf 8191246156226359771144) (lf 2105561) (lf 2105561)) (node (lf 17249067201) (lf 96767761055776) (lf 17249067201) (lf 17249067201))) (node (node (lf 1297071879269613592) (lf 1117010364661170262) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 94905178124557991190806554) (lf 9297996777246626889772) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136904835915945) (lf 7969885229540465754124) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375413) (lf 140748897910826) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740061028098481635332) (lf 10201686040) (lf 9445723876413158424664) (lf 9740061028098481635332)) (node (lf 128104447385737) (lf 102266258800686) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630345) (lf 16577232932) (lf 1630345) (lf 1630345)) (node (lf 1728691) (lf 990873288056193044) (lf 1728691) (lf 1728691))) (node (node (lf 7822230220957885309060) (lf 954848892238331932) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 26941189349391) (lf 756688307798474776) (lf 26941189349391) (lf 26941189349391)) (node (lf 16711884953) (lf 6272559592575707807752) (lf 16711884953) (lf 16711884953)) (node (lf 70926889492573) (lf 1071950177184858138) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2214830093) (lf 878304193998700596) (lf 2214830093) (lf 2214830093)) (node (lf 101716973625493) (lf 9150422815860589019164) (lf 101716973625493) (lf 101716973625493)) (node (lf 107598678076773038304280612) (lf 8117206980551277395980) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260681) (lf 8191327234213792120864) (lf 3260681) (lf 3260681))) (node (node (lf 11476983971) (lf 1135043458626453624) (lf 11476983971) (lf 11476983971)) (node (lf 4362510381) (lf 9150539922645040398388) (lf 4362510381) (lf 4362510381)) (node (lf 9224444023324234498218) (lf 9445732841830971326476) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3522881) (lf 9445777894319919530026) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3293535) (lf 120959567364166) (lf 1335429)) (node (lf 99517413499013) (lf 92369446043676) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341855) (lf 1035953266137808996) (lf 8523341855) (lf 8523341855)) (node (lf 1648386740367253606) (lf 1152999578522566670) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 94568470126730) (lf 14362435670) (lf 94568470126730) (lf 94568470126730)) (node (lf 129204361715875) (lf 139650460008506) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698586323) (lf 15570722920) (lf 14698586323) (lf 14698586323)) (node (lf 16443547829) (lf 7969786154746709934100) (lf 16443547829) (lf 16443547829))) (node (node (lf 31338296188937) (lf 1116979578335592478) (lf 31338296188937) (lf 31338296188937)) (node (lf 131404458746027) (lf 954846691403137048) (lf 131404458746027) (lf 131404458746027)) (node (lf 192420910907422) (lf 8560009900915381501960) (lf 192420910907422) (lf 192420910907422)) (node (lf 115457138711704186634747966) (lf 1044953867785797658) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52229017165851) (lf 1116999922454822970) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564823) (lf 9372080982320913285148) (lf 1564823) (lf 1564823)) (node (lf 131407277777123) (lf 1071933684510310412) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162395) (lf 108862657576996) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 140752253354076) (lf 2483101701)) (node (lf 11342766215) (lf 105563719991326) (lf 11342766215) (lf 11342766215)) (node (lf 96718788228421268019740704) (lf 1112516660705427468) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129856913457) (lf 7969759129850410778638) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5570256915) (lf 878288798956634136) (lf 5570256915) (lf 5570256915)) (node (lf 59926403964941) (lf 138553766936676) (lf 59926403964941) (lf 59926403964941)) (node (lf 1098999269854716052) (lf 1062970470351863900) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 113643491687329514818043960) (lf 9445705824631253565460) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 119307817394313) (lf 1135014319756378152) (lf 119307817394313) (lf 119307817394313)) (node (lf 62125695672361) (lf 6420223628153316507676) (lf 62125695672361) (lf 62125695672361)) (node (lf 1827033) (lf 8117360100739585015816) (lf 1827033) (lf 1827033)) (node (lf 70927023808625) (lf 7969732118148251156512) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 8191210140627843072142) (lf 1144019867797536832) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12416622761) (lf 9298185926231953539112) (lf 12416622761) (lf 12416622761)) (node (lf 66527500754985) (lf 7969759128750899150860) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457321) (lf 8707863092075386617892) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764852231) (lf 3539321) (lf 8707854103567829532742) (lf 4764852231)) (node (lf 57727649128457) (lf 138549740404776) (lf 57727649128457) (lf 57727649128457)) (node (lf 1859779) (lf 2023450) (lf 1859779) (lf 1859779)) (node (lf 2056437) (lf 8117540248023215046670) (lf 2056437) (lf 2056437))) (node (node (lf 99516339626131) (lf 756690508633669660) (lf 99516339626131) (lf 99516339626131)) (node (lf 130303739125901) (lf 8412417942723020161048) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564384981) (lf 5903597689503081414664) (lf 14564384981) (lf 14564384981)) (node (lf 16980599003) (lf 1062937480237678618) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888236557) (lf 878304193596047406) (lf 18143888236557) (lf 18143888236557)) (node (lf 105564995961000) (lf 9371720694350722990108) (lf 105564995961000) (lf 105564995961000)) (node (lf 1859683) (lf 8707836055084459556872) (lf 1859683) (lf 1859683)) (node (lf 17249018049) (lf 108862389141536) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805829785) (lf 125357412712548) (lf 10805829785) (lf 10805829785)) (node (lf 137451504287914) (lf 9150548925446248644652) (lf 137451504287914) (lf 137451504287914)) (node (lf 15638241449) (lf 8781541968785162420236) (lf 15638241449) (lf 15638241449)) (node (lf 3359031) (lf 8117540263416377835562) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188972293469052934) (lf 10604339230) (lf 8781695132953935151192) (lf 1188972293469052934)) (node (lf 6789194545579406164104) (lf 11677859886) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1777801) (lf 16577282090) (lf 1777801) (lf 1777801)) (node (lf 8121131109) (lf 6493974571253223391252) (lf 8121131109) (lf 8121131109))) (node (node (lf 5838725143) (lf 1026927927893983260) (lf 5838725143) (lf 5838725143)) (node (lf 61026049810447) (lf 7822194189957278826520) (lf 61026049810447) (lf 61026049810447)) (node (lf 14967070931) (lf 8559955857719852957704) (lf 14967070931) (lf 14967070931)) (node (lf 8389501021) (lf 999895880608120858) (lf 8389501021) (lf 8389501021))) (node (node (lf 51129237020685) (lf 954870335466537012) (lf 51129237020685) (lf 51129237020685)) (node (lf 1098979476296319124) (lf 9298023790048298139676) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 128108474425509) (lf 5903624713299868942348) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244301) (lf 9445705831228323332128) (lf 3244301) (lf 3244301))) (node (node (lf 29140078370853) (lf 85772107743256) (lf 29140078370853) (lf 29140078370853)) (node (lf 3557138461) (lf 9298023806540972556346) (lf 3557138461) (lf 3557138461)) (node (lf 68727060930605) (lf 6051198666989325418510) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227975) (lf 120958090969136) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 130855172161606) (lf 1335431)) (node (lf 6641602578041397330052) (lf 105563585773596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114341567) (lf 1117019159479058534) (lf 17114341567) (lf 17114341567)) (node (lf 131407411994799) (lf 87970459942926) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 148437156880390) (lf 15436177510) (lf 148437156880390) (lf 148437156880390)) (node (lf 8633913990596238000266) (lf 126456722931776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043744303020015894674) (lf 15973376110) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1040503) (lf 120956211920916) (lf 1040503) (lf 1040503))) (node (node (lf 84628054252200188107210760) (lf 878297596123529256) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7010555477762724118670) (lf 9150620972045170425880) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 17114587355) (lf 90169080578056) (lf 17114587355) (lf 17114587355)) (node (lf 141304358887615) (lf 1044956066809085978) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 52228882915351) (lf 1144021520219095098) (lf 52228882915351) (lf 52228882915351)) (node (lf 2023575) (lf 1116979577060458526) (lf 2023575) (lf 2023575)) (node (lf 131407143297191) (lf 87970325725196) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293467) (lf 127554355527716) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 140752387571806) (lf 9463472261)) (node (lf 11745419399) (lf 136350046027806) (lf 11745419399) (lf 11745419399)) (node (lf 106115288670369) (lf 16577052686) (lf 106115288670369) (lf 106115288670369)) (node (lf 70926084186161) (lf 7969786151448175050766) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1220629) (lf 810731505138958360) (lf 1220629) (lf 1220629)) (node (lf 3288702989) (lf 16643981424) (lf 3288702989) (lf 3288702989)) (node (lf 9076798002144061571270) (lf 1112519965414375528) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 8560289130689348747284) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7969822190145161576596) (lf 878300894926897196) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 91882494649641645491191848) (lf 8486258964412544385052) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1826977) (lf 118756383326216) (lf 1826977) (lf 1826977)) (node (lf 70926889590849) (lf 7305676353091263610912) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 35736342749213) (lf 116561319690324) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953526425) (lf 1144006672785473576) (lf 12953526425) (lf 12953526425)) (node (lf 66528037642281) (lf 108861046964236) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260715) (lf 8707655929791062081578) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 9445732873716808532038) (lf 13355786375)) (node (lf 97318121824421) (lf 102266124582956) (lf 97318121824421) (lf 97318121824421)) (node (lf 179227241013254) (lf 10737836064) (lf 179227241013254) (lf 179227241013254)) (node (lf 2056439) (lf 8707854072781503954958) (lf 2056439) (lf 2056439))) (node (node (lf 99516071190661) (lf 783712106397941788) (lf 99516071190661) (lf 99516071190661)) (node (lf 130303739076749) (lf 6198817661073102192664) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564384921) (lf 78074452492296) (lf 14564384921) (lf 14564384921)) (node (lf 17114816699) (lf 891802890870751258) (lf 17114816699) (lf 17114816699))) (node (node (lf 1946378261) (lf 954870335063883822) (lf 1946378261) (lf 1946378261)) (node (lf 417811) (lf 9297942725255005323292) (lf 417811) (lf 417811)) (node (lf 15369789603) (lf 8707854069482969071624) (lf 15369789603) (lf 15369789603)) (node (lf 3318163) (lf 127554087092256) (lf 3318163) (lf 3318163))) (node (node (lf 12953329821) (lf 126456924340326) (lf 12953329821) (lf 12953329821)) (node (lf 4362559517) (lf 9371900848231422787630) (lf 4362559517) (lf 4362559517)) (node (lf 15906726115) (lf 8707836057283482812428) (lf 15906726115) (lf 15906726115)) (node (lf 3359035) (lf 9445705836725881471018) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11342520453) (lf 11543863340) (lf 8560289170271767347292) (lf 11342520453)) (node (lf 8560118009301034123400) (lf 116560312827956) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1794243) (lf 12013928496) (lf 1794243) (lf 1794243)) (node (lf 8389566549) (lf 8191075026037589147668) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429659287) (lf 1116978478823964700) (lf 14429659287) (lf 14429659287)) (node (lf 97318524510375) (lf 7822230218754297856024) (lf 97318524510375) (lf 97318524510375)) (node (lf 1567320846287667228) (lf 792708304429334536) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 139105067180253) (lf 14764703770) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682637) (lf 107214464221236) (lf 121506840682637) (lf 121506840682637)) (node (lf 516135) (lf 9150539909450900865052) (lf 516135) (lf 516135)) (node (lf 134706081079461) (lf 8191020978444014092300) (lf 134706081079461) (lf 134706081079461)) (node (lf 3211535) (lf 8781641058972081029152) (lf 3211535) (lf 3211535))) (node (node (lf 88255274414894044227608610) (lf 98966247473176) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11658630516849915559964) (lf 954868681635692608) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 130307900350637) (lf 7969660050658608447502) (lf 130307900350637) (lf 130307900350637)) (node (lf 3391829) (lf 130853695766576) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155655) (lf 3178845) (lf 8707836077074692112432) (lf 155655)) (node (lf 99517145063587) (lf 125354526933016) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592303) (lf 9298276011418640646208) (lf 4362592303) (lf 4362592303)) (node (lf 138554371817644) (lf 738668406630465550) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1400971) (lf 13087703092) (lf 8707908159957497610334) (lf 1400971)) (node (lf 1342097980676988962) (lf 139650057355316) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 128657491771530) (lf 16577511494) (lf 128657491771530) (lf 128657491771530)) (node (lf 16712114405) (lf 90169885884436) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642887) (lf 810734803673841694) (lf 14429642887) (lf 14429642887)) (node (lf 131403519221927) (lf 9371756720948718764056) (lf 131403519221927) (lf 131403519221927)) (node (lf 16980353237) (lf 1044909887320178696) (lf 16980353237) (lf 16980353237)) (node (lf 1153060609606975724) (lf 17180917786) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 120957017759884) (lf 864793392365174842) (lf 120957017759884) (lf 120957017759884)) (node (lf 1515687) (lf 9371972895929856196636) (lf 1515687) (lf 1515687)) (node (lf 1099008066820260004) (lf 792710503452590092) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178773) (lf 93469494558756) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3424615) (lf 129756868477016) (lf 1335443)) (node (lf 8412526040113757855876) (lf 10469900316) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325167) (lf 12013600776) (lf 17114325167) (lf 17114325167)) (node (lf 139654017663150) (lf 6272631653468280750094) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 86871016292486) (lf 16644595832) (lf 86871016292486) (lf 86871016292486)) (node (lf 26941055131661) (lf 136353669906516) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308436063486623764) (lf 1112518863621029958) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023655) (lf 140747421515796) (lf 2023655) (lf 2023655))) (node (node (lf 119307817394327) (lf 878307491728326696) (lf 119307817394327) (lf 119307817394327)) (node (lf 8781505959233624260750) (lf 6862900449926877265948) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 140202699612375) (lf 93467615510536) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099733975230) (lf 1071978764487606298) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122608365609119) (lf 1026926277485690944) (lf 122608365609119) (lf 122608365609119)) (node (lf 8120639541) (lf 7896071247040891846696) (lf 8120639541) (lf 8120639541)) (node (lf 9076870067985174806694) (lf 8707583855704349605900) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277089) (lf 8117459195324550135844) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 140753327095916) (lf 11074183301)) (node (lf 22542605918217) (lf 98967321215016) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231119024) (lf 12013699092) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13577380161132323209264) (lf 120955809267726) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 83417800140907063963435012) (lf 1035935126880305176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 59926403915789) (lf 139654889193596) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777753) (lf 5460866824533992112136) (lf 1777753) (lf 1777753)) (node (lf 9445854497302006923448) (lf 9445795896623801139220) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10404224882845128286226) (lf 1035935128222482476) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 97318524526761) (lf 6862963500321660567580) (lf 97318524526761) (lf 97318524526761)) (node (lf 2105565) (lf 130851011411976) (lf 2105565) (lf 2105565)) (node (lf 17249067261) (lf 8707628902695739670560) (lf 17249067261) (lf 17249067261))) (node (node (lf 10625612834976808796184) (lf 1035945575126450262) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1531963) (lf 7822230229749414133804) (lf 1531963) (lf 1531963)) (node (lf 15638257893) (lf 129751768203276) (lf 15638257893) (lf 15638257893)) (node (lf 3211569) (lf 127554758180906) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 8191345279398627213400) (lf 13356032135)) (node (lf 97318121808009) (lf 136350985551916) (lf 97318121808009) (lf 97318121808009)) (node (lf 1035945575395639430) (lf 972875936540852256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056371) (lf 792714901499101204) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957885309074) (lf 878304192388087836) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1062944631225090188) (lf 7084306412609045069848) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2040025) (lf 666607513386516488) (lf 2040025) (lf 2040025)) (node (lf 8658067579) (lf 972870983906312218) (lf 8658067579) (lf 8658067579))) (node (node (lf 18143888187405) (lf 1116999921649516590) (lf 18143888187405) (lf 18143888187405)) (node (lf 1482805) (lf 7822257242551085383708) (lf 1482805) (lf 1482805)) (node (lf 1876069) (lf 78074720927756) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 8117459193125526880288) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 138551552344176) (lf 11208532131) (lf 11208532131)) (node (lf 3959791645) (lf 7822284277342989189172) (lf 3959791645) (lf 3959791645)) (node (lf 16040943787) (lf 9445723834631716569100) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 8707863095373921501226) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 8707854091473201627184) (lf 1106053)) (node (lf 99517413531813) (lf 138548666662936) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 9372081013107238862932) (lf 8523341883) (lf 8523341883)) (node (lf 62129856897071) (lf 972855590743392270) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 774704907278172292) (lf 13087801408) (lf 9445804950002544263272) (lf 774704907278172292)) (node (lf 96218878664867) (lf 12483166266) (lf 96218878664867) (lf 96218878664867)) (node (lf 1728595) (lf 16577691740) (lf 1728595) (lf 1728595)) (node (lf 16980549845) (lf 6494019607249497178132) (lf 16980549845) (lf 16980549845))) (node (node (lf 18143619751945) (lf 963877533244899358) (lf 18143619751945) (lf 18143619751945)) (node (lf 96218744414351) (lf 864774698855563288) (lf 96218744414351) (lf 96218744414351)) (node (lf 1826911) (lf 7969714090555602108424) (lf 1826911) (lf 1826911)) (node (lf 1153060609204256988) (lf 1062958370958917658) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 18144022454295) (lf 102263910432826) (lf 18144022454295) (lf 18144022454295)) (node (lf 1466535) (lf 1134992876326748188) (lf 1466535) (lf 1466535)) (node (lf 61029808365639) (lf 999876089398640652) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293461) (lf 7969786163542802956324) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3211631) (lf 127558113624156) (lf 1089541)) (node (lf 6912598055) (lf 92369580261406) (lf 6912598055) (lf 6912598055)) (node (lf 8657575985) (lf 12013633548) (lf 8657575985) (lf 8657575985)) (node (lf 70926084202605) (lf 8191093037137563779086) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1204243) (lf 17047249022) (lf 1204243) (lf 1204243)) (node (lf 59926403964965) (lf 126459138850916) (lf 59926403964965) (lf 59926403964965)) (node (lf 990910679573217428) (lf 1112516665805701208) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 113643749955258445950943320) (lf 8560262109091584475156) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 101715094446217) (lf 92368305782824) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737416622121) (lf 8412426952121298173980) (lf 35737416622121) (lf 35737416622121)) (node (lf 1827037) (lf 8781415865796572561416) (lf 1827037) (lf 1827037)) (node (lf 70927023841401) (lf 1071986461069115418) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 999887088878010510) (lf 1116998270033264704) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8120639529) (lf 8486529186987256873000) (lf 8120639529) (lf 8120639529)) (node (lf 57731273498665) (lf 8707601870102859120652) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260709) (lf 8781623046772594769956) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 8707836089169320017990) (lf 1543577607)) (node (lf 57727649128485) (lf 126455112319016) (lf 57727649128485) (lf 57727649128485)) (node (lf 1153027619828400288) (lf 1153019920830693396) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1007715) (lf 130851414065166) (lf 1007715) (lf 1007715))) (node (node (lf 83418980840616371656237060) (lf 1116999920173121560) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 130304007577771) (lf 6862891440528599253016) (lf 130304007577771) (lf 130304007577771)) (node (lf 66526426865689) (lf 7305541231908302716936) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523833403) (lf 972865486348091418) (lf 8523833403) (lf 8523833403))) (node (node (lf 1270046982769172498) (lf 1135014320024813612) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 864788446912544936) (lf 774704905331245084) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1777825) (lf 8117540244724680163336) (lf 1777825) (lf 1777825)) (node (lf 17249050873) (lf 7969786161343779700768) (lf 17249050873) (lf 17249050873))) (node (node (lf 88521357631641) (lf 1144031966183538774) (lf 88521357631641) (lf 88521357631641)) (node (lf 104466155454634) (lf 9298023798844391161900) (lf 104466155454634) (lf 104466155454634)) (node (lf 15638257833) (lf 8117459182130410602508) (lf 15638257833) (lf 15638257833)) (node (lf 3391797) (lf 7969885246033140170794) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1188963496369373188) (lf 13087473688) (lf 8707863120662688940120) (lf 1188963496369373188)) (node (lf 101716705222793) (lf 105564793733166) (lf 101716705222793) (lf 101716705222793)) (node (lf 14564253833) (lf 972875936809287716) (lf 14564253833) (lf 14564253833)) (node (lf 9224480056518695862450) (lf 999880487445151764) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237015) (lf 954870333855924252) (lf 1237015) (lf 1237015)) (node (lf 61026184060971) (lf 9150341748868272947224) (lf 61026184060971) (lf 61026184060971)) (node (lf 14967087323) (lf 6493920521460625080328) (lf 14967087323) (lf 14967087323)) (node (lf 8658067565) (lf 11811553306) (lf 8658067565) (lf 8658067565))) (node (node (lf 51129505521677) (lf 864790093830291508) (lf 51129505521677) (lf 51129505521677)) (node (lf 134702322458773) (lf 9297996768450533867548) (lf 134702322458773) (lf 134702322458773)) (node (lf 13134568226422340206628) (lf 8190993956846249820172) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3293449) (lf 8560262115688654241824) (lf 3293449) (lf 3293449))) (node (node (lf 15235113123) (lf 1144050654123114616) (lf 15235113123) (lf 15235113123)) (node (lf 4362510365) (lf 9298113875234985246772) (lf 4362510365) (lf 4362510365)) (node (lf 1941613) (lf 9445777877827245113356) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 9445795908718429044778) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 122059079008326) (lf 1597573)) (node (lf 125906229502117) (lf 94568469331996) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575611) (lf 9150621013826612281444) (lf 12953575611) (lf 12953575611)) (node (lf 1648379043718676526) (lf 6051252710184853962766) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 774704907278172292) (lf 14362894422) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 6862972516324592599178) (lf 116561118134336) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698602707) (lf 16577790056) (lf 14698602707) (lf 14698602707)) (node (lf 16443416757) (lf 8117360107336654782484) (lf 16443416757) (lf 16443416757))) (node (node (lf 48930482233353) (lf 1116999920575774750) (lf 48930482233353) (lf 48930482233353)) (node (lf 131403384971407) (lf 9298122867041077215256) (lf 131403384971407) (lf 131403384971407)) (node (lf 192422991355934) (lf 8707583853505326350344) (lf 192422991355934) (lf 192422991355934)) (node (lf 115457138711704186634616894) (lf 1062968266563715098) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 18144022421519) (lf 1135009370007896122) (lf 18144022421519) (lf 18144022421519)) (node (lf 2023615) (lf 8412471989217083588638) (lf 2023615) (lf 2023615)) (node (lf 131407277777095) (lf 1152998479010938892) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195163) (lf 118758262374436) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 127558247841886) (lf 1409392645)) (node (lf 15503532199) (lf 117658348077086) (lf 15503532199) (lf 15503532199)) (node (lf 106115691323553) (lf 1062947927746248716) (lf 106115691323553) (lf 106115691323553)) (node (lf 70926084202545) (lf 8117333082440355627022) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10134659219) (lf 756688309610414104) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 15435956326) (lf 3288703013) (lf 3288703013)) (node (lf 52232775721031) (lf 1062970466325332060) (lf 52232775721031) (lf 52232775721031)) (node (lf 113643749955258445145505848) (lf 8191345242015231868948) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 119309428072601) (lf 1144006673658003496) (lf 119309428072601) (lf 119309428072601)) (node (lf 62126769446957) (lf 6862945485923151052828) (lf 62126769446957) (lf 62126769446957)) (node (lf 17248805081) (lf 8707655911099364409352) (lf 17248805081) (lf 17248805081)) (node (lf 70927023808577) (lf 8117306070738196004896) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 999903581552427150) (lf 1144021520621748288) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12416622745) (lf 1035920280788975656) (lf 12416622745) (lf 12416622745)) (node (lf 66528037642341) (lf 96766418878476) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162411) (lf 9445795905419894161444) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9445723866517553774662) (lf 9597689991)) (node (lf 89464347826477860678582308) (lf 139649252048936) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1630279) (lf 135804182265882) (lf 1630279) (lf 1630279)) (node (lf 2007267) (lf 8191327224318187470862) (lf 2007267) (lf 2007267))) (node (node (lf 86321931657349) (lf 878294296783290396) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318390243469) (lf 8486204919017992585240) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441764505) (lf 6051171642093026263048) (lf 119311441764505) (lf 119311441764505)) (node (lf 16980598971) (lf 1071944679626637338) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214830107) (lf 864786795295408174) (lf 2214830107) (lf 2214830107)) (node (lf 105564995944616) (lf 6862972507520915324956) (lf 105564995944616) (lf 105564995944616)) (node (lf 6913040483) (lf 8781623031379431981064) (lf 6913040483) (lf 6913040483)) (node (lf 1157564759124410560) (lf 118757993938976) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 12953329823) (lf 1117018065000661092) (lf 12953329823) (lf 12953329823)) (node (lf 1126004372998078634) (lf 1026915280557473836) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16712016041) (lf 9445624755439914237964) (lf 16712016041) (lf 16712016041)) (node (lf 3408183) (lf 8560262121186212380714) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1188972293469052932) (lf 13087522846) (lf 8781713147352444665944) (lf 1188972293469052932)) (node (lf 8560118009301034123428) (lf 138550143057966) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1908873) (lf 972870983906385962) (lf 1908873) (lf 1908873)) (node (lf 8121131093) (lf 87970862596116) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893331) (lf 1035935127148740636) (lf 10268893331) (lf 10268893331)) (node (lf 61026049777679) (lf 7895981166252251250712) (lf 61026049777679) (lf 61026049777679)) (node (lf 16846151899) (lf 8707529810309797806088) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658419804) (lf 1062946276330831898) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6241361941) (lf 1026927929504596020) (lf 6241361941) (lf 6241361941)) (node (lf 9002839869819446395028) (lf 7896161312436369653788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 130307497681061) (lf 81373255860236) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260685) (lf 8191345248612301635616) (lf 3260685) (lf 3260685))) (node (node (lf 55528357437477) (lf 86871619387416) (lf 55528357437477) (lf 55528357437477)) (node (lf 8389042221) (lf 9150539925943575281722) (lf 8389042221) (lf 8389042221)) (node (lf 68726792429613) (lf 6272559595874242691086) (lf 68726792429613) (lf 68726792429613)) (node (lf 3260743) (lf 122057602613296) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 140750776959046) (lf 1597575)) (node (lf 8412526040113757855906) (lf 116558702215196) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819325103) (lf 1144040757645934694) (lf 12819325103) (lf 12819325103)) (node (lf 140203773485231) (lf 7969714093854136991758) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 148437157003279) (lf 15436636262) (lf 148437157003279) (lf 148437157003279)) (node (lf 8633913991695749628042) (lf 12885819456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1744981) (lf 16577839214) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 122055723565076) (lf 974951) (lf 974951))) (node (node (lf 84628054252200188107194376) (lf 810740301231980584) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8781505959783715651750) (lf 1116976278525575192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967070879) (lf 7969732104954111623176) (lf 14967070879) (lf 14967070879)) (node (lf 140204578824415) (lf 1071977664975962138) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 52228882915343) (lf 954868683447631936) (lf 52228882915343) (lf 52228882915343)) (node (lf 9076653869361316282518) (lf 6420241649148895789096) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9076870068535266394310) (lf 7969714092754625363980) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326235) (lf 129753378816036) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 129757942218856) (lf 10000343173)) (node (lf 15503581351) (lf 138549069316126) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695665) (lf 972855590743597070) (lf 141300197695665) (lf 141300197695665)) (node (lf 70926084153393) (lf 8117360104038119899150) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 29139004497941) (lf 864774700667502616) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315267629) (lf 16912449648) (lf 7315267629) (lf 7315267629)) (node (lf 9076798002144061571222) (lf 1153049059969204328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812360920) (lf 8707863083279293595668) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7969822186296669536392) (lf 837764098019508268) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11216124826914795126824) (lf 756690506821730332) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 17248805025) (lf 120955406614536) (lf 17248805025) (lf 17248805025)) (node (lf 70926889525313) (lf 7969759139746015428640) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 35736342749209) (lf 1117009265149542484) (lf 35736342749209) (lf 35736342749209)) (node (lf 16711688377) (lf 6862972516317008347180) (lf 16711688377) (lf 16711688377)) (node (lf 13282160193960349040680) (lf 118756651761676) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309867) (lf 108863060230186) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134610055) (lf 3359103) (lf 8707908146763358076998) (lf 10134610055)) (node (lf 92919941079177) (lf 105564659515436) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468229559387742214) (lf 12013797408) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 2023651) (lf 8707863079980758712334) (lf 2023651) (lf 2023651))) (node (node (lf 117110136316053) (lf 878297595318222876) (lf 117110136316053) (lf 117110136316053)) (node (lf 792728653582860428) (lf 6641539518842936737816) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1777877) (lf 7305550239107557474312) (lf 1777877) (lf 1777877)) (node (lf 16846250171) (lf 999889283538255898) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237069845) (lf 1026927929101942830) (lf 51129237069845) (lf 51129237069845)) (node (lf 1482931) (lf 6862999529118679597084) (lf 1482931) (lf 1482931)) (node (lf 15772475619) (lf 8781641045777941495816) (lf 15772475619) (lf 15772475619)) (node (lf 3416479) (lf 129753110380576) (lf 3416479) (lf 3416479))) (node (node (lf 12953329817) (lf 1117019164512288870) (lf 12953329817) (lf 12953329817)) (node (lf 8389140539) (lf 9150620984139798331438) (lf 8389140539) (lf 8389140539)) (node (lf 16846266603) (lf 8781623033578455236620) (lf 16846266603) (lf 16846266603)) (node (lf 3178813) (lf 8191345254109859774506) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11342651529) (lf 13087637548) (lf 8707863122861712195676) (lf 11342651529)) (node (lf 8560118009301034107016) (lf 125356405981236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1925315) (lf 16577331248) (lf 1925315) (lf 1925315)) (node (lf 8389566517) (lf 8560009907512451268628) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546515) (lf 1116999920441557020) (lf 10671546515) (lf 10671546515)) (node (lf 105015240155307) (lf 8412526029114077249560) (lf 105015240155307) (lf 105015240155307)) (node (lf 14832853205) (lf 9127018504) (lf 14832853205) (lf 14832853205)) (node (lf 141304224719085) (lf 14898937882) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572181645) (lf 1116991672963498036) (lf 121506572181645) (lf 121506572181645)) (node (lf 319511) (lf 9298113862040845713436) (lf 319511) (lf 319511)) (node (lf 1099008067021611234) (lf 8781316788803793485836) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3244303) (lf 9445723845626832846880) (lf 3244303) (lf 3244303))) (node (node (lf 88255274378863047984037892) (lf 102264782405656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11658900736126495326236) (lf 9298113881832055013440) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 139104127639725) (lf 8117234003248553295886) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359063) (lf 140749300564016) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p33735 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46c1d984d50892106c486411d923e131c88f83b1094a047c4c780852292047408d80ef01e21e440d988d28f23021488c852d035e1364486411d923e131c88f83b1094a047c4c7811d225e1d8620d84488377059c0a9816b1b1904761d884c710e202fc48380f10376047208fc1b903ba075c08f811d017a03c48a488d3017e241a252d11f0762247c3ea869b0032004426387910f261d7c3b087fd10a625cc24f86770d6a24dc25281dd0102331a252c49f004200444c780e52292129249bc7350b7a24da252c677098e26ec4bd84fb0186136425284911391274e0dd8df29377127c4ab915311f1263e28589878106061a4b9c7d5223e137c4e187351375258e39a88ac924b020c060818911d1247e44687d5223e244639b88ac9193020c0108011030e039245ec0210022039404281af11d2267c45f88b712111f5688f802100221a948a886d10faa1514296850b0a0e455c88280e5122222f4474899f117e22de0dd88b6917b008400880e50e82232447c89bb037e22de0608df28fab447c8a88083098e1f5429c892f117a22dc492841d229a11240c383b311aa454c48f48bda23e454426387d50a7214942878521125e228445e8911117e4534461c083030623a40dd8e7b223122f62de86d1117a24344b148bd8da21074041914d0892061c38483b311621a3c45e9119018a230a4b1d14f075e131c20e86d10d36020c8a68449030e1c241d986710d6a21243b287ff12ae454c47684b911e1255e4b9915911c124be3a088a08fab1b4435291050e4e100c2118429084e244449787d5117e1d04464492f924a1d0449747d581e20ec48a5869b12c61d042de898712ae269c1ad822b0fa9258e34d898f12c6274c1ad822b0b761f5633a87d4922324243a089109be702146f98e7d033e39923eac3810d6a1f548aec8611091451e1d7869b228d456e454873d11191ed642087b4a2b3030488c5157810a14940d75155810e0f5e1b086dd07ad454e05f9118a2a3454488f490d81e603c4486515191521cec450514f8d1e1c223f5c7eb109b213c426514d8042004436887090d1e1a44074514b8d1a1c228a4c6912285445e88b885286f30d7c1bc5139810e0d8489c514784b21ad48a2c7b5108221428a1c35f07660dd28a0c7cf109506ce20d81ac835f06bc1ca81b29cf739ec0ba913d82be360a88cc083223244f288dc083030623f4062911b227927ae47e897f010e0fe41f189eaa27f1a4438447ed8ec61fb289ec0832279446e04184e9119a030488cd119223544f688c8e6c9cf7020c6d08e7b02b63b4289dc5590afd44e620b83cea26f141c38451358d461a2c1dc86c0a267030c74351318ab2168a3e7c85d0f9d44be1c48385010a06b429c81b68f9b1b74393424b874a0d64129824b0f9a0daa896c7650faa0e02411c861104544ae36b83d6a2531a14360483f908220fa891c16f1cc9331e448886d0042004443880e5198e030429c81d7224621d2893c667073d449634883d912fd448e0428cd119e6067c67351218d1a447288fc4e7114944763688708998f0304663511b9cca05bc6b9511999d235d40ac8d7a99d3058c0aa8e7a998f020c6738ce902aa331a88bc7610f2527ae4f590ef132544561b086a50dba19ba889c35f06e50dde1af8376a2233fec3768ff4a21f12346a243238da21c92190c32107260c8a886c5e12217021c0f48298a213079c121478d906a1e32883c49309611c3e1b083d10cba0e7a1b8c35f06e11c2e38786550e1543be1b086d707a92eae35480fd092612fa5d3c6a30d0e43ca2c0c68d0e1a198c2c04ba586c20f3a3f4c6a3220d101e2038435070242ec3f445898d4643ba2c1c6a7047615842d0444f97562e9c2648ba48287160c32b85888277050c1c4813a8897113c1c2844aa20f0f0c34486c498430e141c9827a980b30146108733184544163a6841d0e4d440e1e0827ca203011487450ff828204fc415c17b087f020c0218090834f05040d3839e887310fc21c839e8ebb1d74415409381060b740228092a1fb0e4c22350fb808605fc04850f9877e1b1a17dc2fb07021f0c42787d8a1ef1a8c25ac3c30d8d12be2578659096943d632a8665095909fe11b85a484f309e41c3827ea1e70f0c36250f1878a1b1a877c3c50d8943b604280a8a1d71a1c35f50e98106024a873c8570f6d43961818624a1c70ecc22450e185ae024a86fc19121bb015404d50db806a094c03850d98eba1efa86bc5db090d1ec640b87b0a1ab13d433750d38bb61812868d0ab050d1ee642c87b8a19f013404e50cd80aa432e178809ca1930274855d0ab0f71431e0118015059a024a862c05300e1430e1778286a1831a1436150bf8046005416a8092908b217442247f190ae1fc285ec7ab10b21da23e6c3810f9a42ee43087d4a173106419350b780aa0272854c4290da242a285ac2d90c0942ce42b877aa16304941cf50af90ae1e52856c797215721643be47ad908e1eb225cc491097142a635285250e8e1c9a06bc0d101ae00b2853c6a7046e0e7a852c4230dba0f4a851c3bd03b204f2850c6a50c42427e11f85a685f3183c11782f89773427c60e85b91771427e2d585af1775427611b85a0a13708dc2e784610b4542662d585570ad9425e07e84bea12b09c4131839ea12701942334b038aae164a357c69b0d5d0e8e1d183a91605) (ReplayFast.packedGroup 6 0x24fa26ac2df05ca085c30144a5863a08fc3114119926e22a4252811903721d4c4618874894b04640dc8961094a21c443085310895129608c8937094a22a208cc937115214dc26d81b9010a06bc29188bf12fe135424281190a5a3ffc3a78627114a21b444a8881099a264a296c72d0a5a233635190c08a6f06e404284db035e24dc45488cd023314dc08c8ffe919b135426d81b9010a03e40d6893711520e5c0d7897f027a24547ff853110c2233443849158e5a266c29648bf810e021445f44db89aa258c4468fff126e120c48a89610a5622b439b86a90ffe229445484db1335245648d89190e6e046448a86a313361ffa4b1c1b90106258c0de8531030d13564cf81b922ae24dc26a87470a76258448c44d5926e22a47ff86a50232266c26a88a4933f06e48ab87ff1119266e1e290c09327021c0428fbb1c7a0bd48044963837202140d789629307106c2224937930624dc4464983930606e42254983926e260c4464861810621846c3816f1de5260e4c181b9010621d44b08531030e44e443883eb1111260e49b81b9090a021c0429157035e148c4c18537115a2254446841b0eaa06b445088a5073203e418e886d1102189c26686112011260e0dc8937118622324bfc08512df0e241c281ac91870214461493792de24dc0dc808310ea25fc43681c1030e21c24bfc1b9010a03e40d6842107be2222430c15502b236e242fc86110bd25be49b842b0372020c0c68187037924de49b85311ffe1cfc4504937926e258e43a8961810a258477a81911c81258604281950336382a49bc1b9010a455c0d785311ffe1ccc4564925833e0522488c3950899241e0ee844a8f7f205c3df8288919b021407c80d9035a2214210841b11120f6444648c3883611341c481ac896b175c25a48bf884a0c741cc81ac917b1fd4423877e916f026c003814890a7455c43a47ff90ea06fc43647dd90c21f723fec425063906f643881bd10e91d9604280831b46360c0cf8d648ebf021c8774539833e3b32296c88d12222292248c2370b45123e10986048233228408c84e10d1e141c88e876486e710644e1411f8d1e12ca08cc119091e0eec08f86a50da2107488285390891047e08c848f094a0084008837312ae047c8a484e901c9047e2528491010a008400880eb023e151429681af0ebe1cd4429824b12351d7e04281af137e25fc48a80c50495047e0108011094a03ac248811f13d6077c25287350ebd1d964b188a4892323f439a890486e7046424783bb094a008400884910e6a24143af81df0eca03ac1af869106e609a42254765810645244298e771aee0554734475f920a021c010801101ca45244c183e321de266a248c4a5090a021c042875f0ffa188c27484910bae008400880e5010a27bc4df88fd119a274c3b280c11ce2380c0cf8ec08ffb00442528085004217344df88fd0ffa039446689d301823a7c734819f1bf11ff64f7818d0906020c26d81df139a14ac2888eff1b8605547ad475f89d21d7a3b2c6110c1a25823afc08509ce24544e981d7035d128e0aa8e7089230d2c190448f916e0464248848f121242a44da87350945123e24888b70232123c251c5d7135d123e24888b702321cd44da86d1091e1a3c89b448f8da216a4263899f091e268c07a84a30a1e14b448f83a7227e25ba253c5730cdd128e2e78936891f19dc36886a50d3616a426384db0a4222fc3938415126e0ec41ca85970d6a1314425848f0ebe1ff425184a709f602f44924491916e04640108011098e255c4d7869b0e6a26d435286d12152242445e86570ce21a3c348868d133e25bc4d383a70b6e1ad442487650ffe230c39389370726168c22b84911346136c45f84bb81d2030c750449181ea124425d48c38a1e148448389a2917b42a448484df09d222fc45e852d0a72232446148bd89be13a488e85450a1622f24abc6a3198d22de08c874113921a94368879112ae331c4c984df09d2274c3938429122a449445b49d3810614b429c88c913a522de3528cc7119a26fc0108011223a151428588fd01ca22da663c3c32251274e08f8cc692af1b4404184e709be13a42e789bf119a24dc296853913a623240c186912236255a49bc6d10d4a121449b4cc7830623f24e9c52d0e11272639c8741023227bc35183c30d0a175c36049c384660d2c18e49bb8d46174c360498f8d4644a24c3c47504f925ee119832692e7199438449378e4e1054497c4270c49247e34d867709721ad48ae87fe921b095c1c090bb0f650dde3488376920f03d425c4853930603144e147d582ee36323e9c41d0f270ef4224411f823e44623c8c42322a91d8e3b187d289ab24bc44644158d4a1b4439141bd837a2232125c0831be6092c6be81551cdd092e042819b032a37c208cc4e9023106ee474874111f1047e05e80831cf6020c0dd411d82be3b3208cc7d5023222b208dd1170235046688f81190e5e22a208cc86d123e12943ea911f0d36131c1d8811d023e452426a81b903ae221433c887910e222b443a80bf082a03c41258119222e1ad226ac91f023e4524252808510e2135429681af110a02fc4e9887489ab247c2528871023e452426f915312ad129628581dd130d047e48f8021002212940ee811e894b0084008898f023f137c072411da23e0ec448f80210022131c252811f131e047405e80e301ca)) (q (ReplayFast.packedGroup 6 0x15c0e781a30342217404051f18e02180a870c2d921c1472617691e30efa1dcc3dc91c9011547be3b8808aa3db1e7486c8286a3d70ed41ba51e98da21caa8f3c4230dba1caa253c579094d47962ac85a0a3c70bb485b51e18e8a1c228efc2f5219d477603191db860243b28ecc0a700be0e7a8ebc493097d4386020826706a246141ab830721c242c609990b0a3ab15ec30251d383d20a728e8c41f22bd473e28a91cd90261fda8e5c7f10ecd0b5e02282d7011d47260028286a38f02c40af8148a38b1b841e951c381fe040c01651c1a166026a8dfc79b0f02026a8dec0b1029146ee2868545096146e686880a0a36f079414351b5859a21128d9c24d03fd46c607580e50d2a085c8d7c3b7222546b63b387f108b546ae00780a6a353460c04051a7809a432a2bac1eb0ae9469617a8286a347079c01651a1816205328cfc58d08b9467622e8617233720dc3fc51998082099c0405187886e461a8b4c12922d1465e18690eca26342541aa512b809a026a870d187010133a6090812b073d15d62ba85950ac92c0e18680aa935f018c056491f8bce270c4d7829a921b067c4928007013521ae143800901412176130826f073d216e03180a690b301343b890b30139215e018890c834f03e40d3484f8992247a423c087132521060ad8ce8906b020c870481f8d3e2c0a2c9c69f0b250f361ad83cc89731a8425c46b38d361aca35bc69b0d6d1ac634d86b08d6b1a6c35a47178d3a1c5a38ac69d0e290dae1ac836a8fcf0d848954381909e0e023f2c7e70fc91f063f387c08f3f1f9c3cf47858fce1e12006c85900191eae42c87aa903b210440f481790ba216a406c85d1039201640b886a8fc7205c3f147f5906a20123adc8470eb51f6642387f48eb3215c40643818fb20e02006c75900191d6e3ad800c93371a8c4cd44b58d4612d249bc413126d1246353849092c312644b043238d4a0c8a4ddc3c3137543e63539130a1e31a8c87850eb8d4643aa879c6a321f1427e35190f284ff1a9c13f429d810e0a7214bc087052d119e2288466815b0214056509388a2424a391c6a50e450e8e1d583a287ab0d841ea472b8d4a1caa392c6a50e490f461b083d08537021c14d429f810e0a7a14cc08705311276229849c812b020c04a408f8106023a362c6a30d891b0635186c08d7f1a8c35f47298d4a1ca205dc36501751b0e35186c286eb0d7c1ba45a38d4e168a84ec6a7213d169e35385a68b3f1a9c2cf509b8d4e42722d0c6a70b41169635385a48acb11542b241f186c607c284bc6a9213502ae04280aa814f02140534091810602425d5c6a9212d12f635484bc898b1aa426244bf8d5212fa261c6a9098517a604385e889af135c5d5510d85a644325d3c5d3174d43ee04190faa32b186428b88339066204e41a8812a3270b2c8855191843a1a548a1518f8e26308a892c4f322490296094916b04de09844bf80a503c14636182839e906f205c41b518b8e2618628c4c30d0c4902964bf8085086e0d2c1cf805f0149461e21e918380b2460a8c2c43706160d528c1c05b073d270e04389c2937f020c4df490d936a01bc1d6890ca30300cc089806ea2ff020c0be803d012145f63468706908b021c2f3830305311f5e08b81cc8ca3014c8b242278702194442287d6843f089c00a821e815302140308319015145ee24a84f8a24b13c433747efa1b21e723edc3810fde1f6a3cbc8590f2d1e9e89287a69ccb0eec22245e98bd2399203ac25500e945e63b4877390b21dca8bbc21104f145d62198a9ea2e7114c2435171a2e205940bb8df0a2e337fc0ae8e10a14b0d84852516f8db61c9a189c313073d45b61de9119028145ae02b9169807e02028b3c3bd223204e28b0c42d22c10f4e1b0842107a5459608b806e9b07360c0b6815702e236326c1d16502f205946c151659b42058476851638dea2a8a8b0c3cb1511457e1b083d2a2bb0f2c7a344c18d5213028adc6ef0dea3dfa8acc24f0679455e4f581c2a2ab10b41a05151810645428a9c42f07fd454616881e90539209e4278826a29b09ac0978080a26f179c313512f803a0882894d0af0fbd449641a876ca23f045c03a511b822e07123c4c7690ed721643c44077908e1dac03ac077000201d288cc3950889445e1a291058ed6211c3e4478b908e1e2a860c5eb0bd219ba85dc1c30f2b1e5442b87a09deb015c8764ec18bca178c3374e7d885a072273dc0b1018d39960f7829e9c831c6c31340978106011416880969c7b11543374df38bce37ca701c5e7090d37ce168910a9b7307a410e4da387960ffa6bec3bd088935961b680e8998f0b4488047e1906a1f824f7c01d21d927ae41a87a68f6f1edc42b87c49013216440449d38d1e1c1a4e4c0831391273604289c980ae029a4e1c5e7053d26fe0be8090936b00c4038479b906a1e6a4d7c1e905d1269e2b48f96934707a4110443b887611041cf499f86ca0d8c01647cb902e1f2a4c9c5e1090d25fe0d081a3073d258e1e0814092c3040425f47cd8d4a108c3e647278d4a1c9a49fc6d70e0d24de365869d0e62184438a491b86be03641db83749233021c1e7c361079d0bce1798406922b026c46cc06f0ef71dec42b8766918702141c48385036d21868ad88a4879f10841e746c78d46139c25a4537908e1daa296c6a30d8d136e26d88e507d2236226dc3eb07f6) (ReplayFast.packedGroup 6 0x4e1e3ce90d905154e161e58165029949de0c8927703914e0e1da8370a70305c473e537f84be079c10e537d816e048c074537b84ce0d5a9bcc57d0aee19ba8cac0a721da06341759194a6ef074442d5375874e0daa206c35b081a1f6a9b9c03d24fd474e16991d2a6e315ec16e90d2a42f015485987f1242e02729b7c30121d2003c8765293a5ea015494987faa6db014c22dc4b7239e116a9b5c15902914da60b6808aa55b42bc873814b050a0634956536780a611729b2c43303994d8e0f48296834b069442d5361822e27ea9afc26506ad4d762778846804f009c00a80e8a683095c5f3d1450d691f4612b87d106d52bee20d81b107121122060d34115f6030405f8be695f72bec568535b88a2121a586c10f159b0da45664afb95f60314586535982d23a8a9abc0fd09814d561ca838502814d4e0299212a6a313a409d534f901a212a9a6ca29143e13245105259801e49629a5c04701d24d260138222a68f496404053458222280a9a1c3db14f5286e4fa8a1b0186287a9a0cad116c2030c5b8533f8162249299ec19f22554cee0be8094a67313ac4cd53378a4a10a439453359c5639342b48e4aa647079c23e84830082016c01651c185b24b325e7c04d238201c25e6c2b1057a0b247de4bcb85920acc6d84bc9a64636ea5e2cbc5179e2f241ec8bcc978b4cd45e583e517894cd61ef83f117854cce749815d1ddd236602688d901394cc652685bd15610c56852862686230c4418a839e921b42bc859890ca65f3fdc0cf8e3aa65b093c1b48202a6570da46fc4cf5849e093467a51258ae64492984d22b26121df400187730115333e0268055199d4ca6080802c83df0d8c0f79124a64f166c233532585924c8e15e82c31f2536be15b8daea64303fc0164407865e08ac203531f80aa0282945c67925154c76426883ca63716d45c4531989024c5e35386a50c454c560268070a62712346bb531188fa120c1c88069133d4c3e2b48c6aa61b0d0495290b6a617067c74f5309a4564c1e8568924a60b171c87c5303891a3262950c04701ce03941af92a0a603165489252ff891a40fa97ec05508b9380e0438e02a5f700f494052f98e26145a3dfc7bf0f394bde1e0827aa5eb12dc979c05508b54bc62f0829ca5df12dc93552ed80a6116a975c10f02a602c40648787216649e2974c24513694b9e3948723070a195436152e58cea1aba971c23f0b414b86016899f04720e7a96fc6d30daa121a209c4130e290c6e18d92dd834602aa96dc2ef0511464e2f39192a5b319e435a52d7882e457a96ac1dd08914b4e03190eca5a31b2c38a52cf8d221b5c8af90ef070a107c8869112a59b176c30352cb8da21c9a964c4ef090d4b1e38d8628938747144e152c58dae0a72961c2ff22bd4b06214872aa57f127491252bd8a16025241ac04510691f463da87d0a577120430252b980be10e295bc04302fe023a920c033248104de0be9234824f04dc093839ea38347043b352b58d461762912c6090c0a1b4c91252b384d20b641ab52b18902180a957c6690bd94ab617580aa801b079400652ab88860d5a954c1e503fd4a9e19f809f254b42cc3e2528d85da42cc87390cb00124a32951c5db0c4d4a4634a9290a54302dc1cf529fa4de0d1c07c916aa53b463494dc1a9014d4a662ac866ea52f13dc2f58486a52b1f6c42a52938f0a491a948c217222549d608b9274939306ac4e4528f85e2027a946c2a9050d4a2e1d386b0a5130bd485b525b83220154058925aa50f1df43cb8148a50b02c4211528388560d52864c2f521924692940c2db21d146e617a91b8a4ff0b3487450d185ea079415790d1216d49f60298033233e472c920527b806601349208767216649228fbc79723ed49e60c8912aa4ef493404f5275809a4942939c7d90f3149be02b918d10ba49ba938c39f24df04bc8b5526d820a130a935c155032a145440788110f2e1f640a4800708b54636053918d21d949a61db837486330c6418d839ea4cf07a41698220a4cb015c8cc4313861e0c4a931c1a903560e7a8c6c4252319126624c84c0a35b194402984b723594986106802c9acb0e140d84423832a0522098c1311ac90f5e21183d6a4bf06440a48795038949760c8925ba37e052292cc01d0445495e17a921524ab42ac04f525388a2435a928c19b248e493e0e2924d93d61e02925c13b13e949260c8809aa48f066c04d524583d20b2c1105243822e01340375241821e01ba91fc233063d48f614c829d0466107c192523b85da027291cc03d012148de16e8045011d48d616d8094a4671e2c3cc52318d160ee4361522f896e1162916c2fd053148ae0cf809ea45306944e65227876a444a22cc58d08b148962ee866ea4471ab48c7522181c6039434b9112a43f1a541bc521d8162056c492521b83de161290cc21d044215f41ba521788ba0bac2c58624a42b0ab48d2480b8fb2202a909c4b708b546960f291a4a4230084072520fa24a19bc2ef84868aeb02142ed857b0ae948368d3920b8ef601b2904c45d01db22f485b40e781da004c07345758aea47fa903c4f322bd48162f082cf0531480e2fd8486a4032c0c18680a9034606844bf9095087a0d52412c825101a15b28ffc60322e71c0c37e912522e619ba8fec15b237942d62ed90b4a3f7067c04d51f9a1b21e3a8fbc80f0a2947d6004845ca3e7))) (q (q (ReplayFast.packedGroup 6 0x4f4e15293d2a72305649c848ad8e7622b29b4c03126d14bae01992eaa6230e3c98852d587664b528eac2d923a909b6169826c83a7106c0e9481f8b56207a9bec03f26f94dfe020937e88bf103c22f53758cf24dd296cc3a725b14fce0af91a0a3a717848e953398e9e4ce24b0c6a912c126ee34389baa7e32b14552873d158d4fbe393862686bb0d741ad814c925f24bc31148598082216294bc087252d426e2ac85c921354fb608780c6a7d7001c3d1876b01914fa625b8514a33304a48cc53e7939a3bd49f2c425063d09b6020826d03d24f8e2bd8220a7c3163460a53df822207129eac2d5011d4a563d687baa50b034c01652698a02121a92ac5e10c0946e60269246a347121c71ec4531c79464e025818d014d44e60a99284a1cb485c3b34f138bce439273cc6250c5210a42f28e6b8a4a1c9a72cc24d009a00d40388767216648ea72ac057232d387e15c808a9c0b07948dc4db581624f520e9c1d30f2535ae148841f0fcd32c68d58090995b114403391a28c3f187c2434c798606464a34bc0831b05037e34b80df24d131de06c93de903f08bc307881e98cb19d42dd8c43875e1ac261fc0f1252912962428087010a12941904919883e0c72456c6730b7a1ac244ac3b311b922463a883bf1199220606c818090db38641e58e0490b3099c11048178d0a1afa400c4270e511c5e36587168fff107c31347c382b249da3afd0e705111b1613483568a7f205c42544d5a4aa4692059c083016636fa25cc4272595123e1cc832688bf1b3c38b440783363c4a1e4c48b20410e06345838087530ee41ba438187721b1217cc3b90d16444a179c2d90c0d06ee0f281fa82df06ec47e415b8e4e188a059cefb02b6021c04280b3187e38d462182b1079621f4444853f080e21e2059c2f31ad621c40ad886d1df60d9c242808300220064043848f085644e40b7888911220f241d482a10a7e020443c8d29075a00c4026808b0ef21dc43f190af0fe2243420080b30dca13540438c7718f20ca41a48881114208ac1c087db0f86200417c84b9113a117c44a84611f9d0ea6242808710fa0b0c15e82c91f163eec7ec91d507523f5a247c88d091e21f41f983db11521d7c444448f911a0bcc043848f05d614fc43c832f06aa3eea29fc4850106021c1da820f05ce444c34a86910c05123e15082f31ad6056c04180110032021c440848f1a520204107834705bd123e018885901150bce1798efa880f21b41d680870f2244e43af8919174a107c456888d11521ffc43a88810e6603c420342f382b60f2c444879122721d7c48c88ad111a22a43ff88750d3a0bcc399819f18ca32c429f8cac875312148ea8607114218141d4869104260ecc36288790b7a22921d4c485091e0d5a179c86d0752021c1ef88890f2224645d2841f115a1ffc43a88810e6603c417682f282df1a5c070914282c705bc76781631ed505be0aa816f1e21367e0b0816d1d9d35ae0b08efa91bb1a44889415b82b6036404180851caa23746c58e6b035e3b3c2978f1102de21c246ece550106237470f81d51b3d237672a808501f206e40d6815b01b2109421481af0a5e23740aa887091bb12140418087010a36d46b58dd902b2237417a86271bbd39560ad80d90106021473c93e71caa35ac0c8815711a539569f38e6b1cf2056c06c808527ca05549f188d31cae14bc29d8e551cb24f849f453e79cd639e40418d9f02c239ac73c815b01b202144698e570a5e14ec7b58f7527ce4fa63788900a7cf021c79f93e182b603643af83cb11c939e60418d8b1cd63b3c0ad80d902da21c2735c15b01b2020c2a48e6b1b163c440bc88709cd715240418e1f1bb205940ad80d910e1387e0ad80d902c221c26bcc53700d9056e70f8e6b02b64f7c6bc85491e2205d44384e1f9af205849ef887082b74f7c6bc83b7027a03e49f08e1f27c639e40ad88709c3f35e49ef83b7027a0e5407c93e1010a37f470f815b037a234c72b853b08914f9604380851e7e38d49f1c1550322234a9f0ce6b1d9e059c43853df81064f7a72bd3e11c3e065472b53e1833e06447b64d798106362c0438db51af20edc1ba8655079605741ea88e527bf076c0c051c9854e47229eec45108a64d5a9edc44b14dd4f668668055117a467a9ebc78510314f560cf8925215a4c7a9e9c3cb270a1fbc96d53d1813e4a941a053cf885e1bc43a153cd857a371a9e5c2b722a94f268d28fc8a78f079486140b3816603c40a453c5891640c29e1c1e505154f068d382f127754efe02289bea77305740c8842d021e4ee29dec2ed24764eee952833ea73b1c4c9ce53b98386493489552ad87964e1400592ac8c5711fc31553b7808a02421ffc42f07fd43fe1e090ff073209d28dec15323794ed61db8370a7670794156861710720a1a9ced39d01394ec61e5828aa75f01548cf53ad80ae48e40e780aca757010c87453a9894229c29d3c47f00594e9618692d2a6df0b349b753a389d643c29d0cfc90562371a9cfc1911e0544be007912ea73b1e0c41b86188c2b1fe441b8614a737010492245e98b3e169433185e90726457a9ccc61710731f0441c53978ab2167a9cac48b1b8d1e260398789018d4e4e8e58072a72306440a5538f807a43a29c6d2470e264e2e0cd93898f02204c28b50c580a643148e5919e84c3015c137826112fe02b21ffc6f107fd) (ReplayFast.packedGroup 6 0x53ce2a3902aa7c353cc8db87bb0f161f648cf922f000e4f8474f54f388b23f12a77cfc7204a0ab48db87bd1026122c817852f27d240daa76c5150f3e20629f0c11129d54e66175939929cd47369cc91b697af16e40fd4459896e4fa48e68458858f46dc2c69398856b2f5c77a8301058e36b415a8f86858f0b1c1578db297af17bc23b814327c23bd41a394ed29de18b42b48bd6a7c311d4236847729da17bc0a194f529e6395477a83050b4a53bc2b4862d182a4f8458c858d02223d52a7ac48d1b7d53ce4e693f5078a11dc77a94ed1caa0c142d285ef028653bca78c5690c5a2ec460a85b5183153be2468dc4a7c33a8474c856927c153b62468daca75b42c418293aca9d700ec0b48369018d53a607e84c2a9cf0bac18091b71b6553960ae83cb03ca0aac9c391a0a9c70b0c1588f8684030da410054e19dea27349c78309253d52fe2c6862d0c2d052625b81950a2a055c40788110f2e1f64a5f814884c300f41c8839d04c20d1c87454878566521a626c7ef028d073e01e8057271e48e477a89cd068e073c0404c4b989a312c1cf5205830a304e29781b098230c049024bad975a30442de8c12a807115423f9402a9bf0104a4a54dd8c66462aa6dc797101e145aa6cc78d0f5d4fee23a93fb1399535e3f791b69b4b055c6d254d58c0e18242ee8584a443273477a83090a5e51eca68803f22d609bc1a3922129a6142407453fba4ca099c16c80f9298e0d5a8d1c6fd0e0617fc8d149738cb225ca736c16102f239b2938d3fb24e1534ea0488dd0c11534607c81b0a99f161434a8693004d533629184bea24f197489354cb8e0e532632b85eca98f0ef409e54c58d2612b43348584a32305840b68ed484cb099c02081e923223aea12ec26504ba0e7aa61c7d90f7553061cc8387027952fe0039212a97b4b8411e839ea9670e1ca5952c5a58a5032a5dc19128a546be010801101d646bc07254b9a6b611eaa5bc6090c0a434c1ab83510bba2244a5ad09d0bb152ce1c28326a9631a1438454af829a002c14553b183ca4ec2a56c3470bb152ae240850ca953105c1aa54a785d646da95fd2bb257d529609191a8a947198425654a1833e4be2a4fc2cb04ce010475d81e9043a1a542bf86630ab65032a4ec3c509d604f2a4dd49506a20d5c20c84390f2552661cf949306aa525e20e8626a9270c1ca49549586be0d8c10e549386160e7aa48c2cb06a1523e85b860f25f94aa612992a8a91b150423d548b919a1b0c344850ca8df0d7ca375489822e245289bc303226d521e1e5828b0016051aa42c6ef08621002a41d435252a4aa2976c7f125d952061b08363053d51fe27c8486a737153c23d5341875e4d029bec6650e093aee133939a922b013448a48578d4a18a217bc17302f23aea037c04d0ee21dd485985370136027403780f108220bdc42b461b8b16186a652d4191949124ea1c84bd0cb2124c889937c9d83120424e8ec08ebf0f2c3af547d883e0a4418f547b816e06c2098c047026151e622a81eb005951de21981caa8eb08fc2d2547382aa108aa38c5eb053151be1d9839ea8db4b4c11f93e4a8d7044c0af80c8a8d302e425652db87964b6a99dc2e126750db61b680e6968f0f2c5a3546783d20a7aa07c96108cd04ce0208133281d50de20c84469cf7055c08783691cf51e560ab94130f2a50daa32c797084542ee0ca90bb2271518e3dc87a2a8c32a7c5608729883a1ca2956c1652559517e36f83d4a8bb065428b545b8b3a119aa2cc15728270f2ca09545782ba4682a2ac6f51ed5514e1e5814aa89b10b4a26545185de4532a27c3cb02ae2d924d1c04505a2268aa26c2ef054a0d0235dc6bb0bb120962ab88250b250a261e58288a8970e541cc831e8f7f1efc0a35449841e4e0a8a0d14126e9511e01e944585c243a2a14c58d2851510e1af83630cb619ac2bf8222a88309ac12f839ea8570c5c87641a9835250aaa1fc4b70a2950f607c839ea2ab0afc8aa543b805a02dc1895439824602dc0845437832a20b2a1ac2af236d50ce18b92d2a8574fec0d8514d854a50aa0d4c04100ae06a48a6542f808209aca17514da29a0e7a416c1571cf91f963f2882ca86310cc0e4542f86da0872a16c2a502ae0f2c96d87ef282514560ca8514a85710b41e583410ebe1f129f2c85b27ca4b4aa14c2ef0c2d509e0b681c8a84b10c40e45261810a015c020899ea247015c031847a90832104891816702ea3b42891c841224639b210dc21b24c1508e84e846b0b4150865578ab10b622aca94dc05f2535507e030918ca83b0c24055541b80c6216c0d0918ca8331a9c354806308cd068e18481a30159505e21e827106ad5056094916aa7ff1784167860484e709cc9698309060a216c2288057010a00fc9fd916b133e04bc93794050d4e119a139c07d04de09cc9698309060a216c2288e5500ae02144cf940508ce1a9c2c193fea53b015c94e5413832a052aa08c1e92819503e1358080a81b0a748e88298a817005c015821ca8131a5488954078caa198c2c251d992fe4762a02c6a9020a0e7a95ac6a72569500e30285850d1a181aa00c5e1053a474c90d4c1f8b1a18cc3898c1ea7ff015c042885d00fa4c829fec7ad04014fee091916aa7f31c4c53453f78c661c4c56053f581f204f28edc05723b54cb601d932ca4bb056492e525f82b2497a26ac2f509a9)) (q (ReplayFast.packedGroup 6 0x12848135495809a064492e80031229446e0ca911aa8731a2436147c194a2292c1998a448f3f1e7c3e094aea82b107420b86e285f703cc17d54138cb619b41af836501c603ac09684aca187176c9644bc387962f0a527c5b10b7a293a3dbd0c305de1edc19f53fd821e27e29fdc42d111d4f8626f84aca787093463553b3879631429c9c5e127254eb653d8a8907ca2a8a9ccd2a522a94e4e1b1836105aa0a72978c1e5040300ec10052ef8282038a94fc2d9253d4abe1b18361059e4bc294fc26729bd4a761e589fe96eb0c342ed862496cb2dd41f28b64a50713a409e527187060e44937c4e902814996058925ca45f03941db80eaa41f15e49075229870e0e4c22441c58f420712910c4bf0cca4aba902c105097d47f62af85a08e871bc42188742a24b15e4892427f84fe4e5c2c182208c2b16348cf86330e2618528fac245250547ce134857b296d39560f28e54a33f014c8cf51ed832a536c89c45f982d20da416286ef0bf1476e0ca936ca31b12dc9a987130a271fdc40985129cab02c41e5875b0f764f0a64dc2ab2761324e52d93b513f52eb601a825321892e262448f58851b002c14647e580a6094c9c9919e8bf352143f285f8970312345a6c4891b812c5e1d7825690bb1bbc25b8b1690631224810461789123a722e0c4891f8514662508a0289b31a441bc41a9879633fa092c4891a7d029605281a91caa327a052c4d9024a06a40528e55193a411477a851927f513660d480a51caa20d42468dc888b3185c41788310f721f648fa8286835306a422c8c9b03524bec6189419190e1a8c35386a9014a099c23a84771916325c2c68bad096e324c29784938916323a22cc1a9014a20d42468c30835306a4092c459014a499409280570266463222cc0a504ce010423b84d8835306a40528459106a367222cc1a908b2124c052883527f6371a22cc1a9014a124c22c846d106a36f2249c0a51dea20d4617851888b306a405284771dea273441a82eb031a37146bb858d0c5a185c4178d89039f1e5c8de41a9839e02941338ef5139a11b41828309190a06a49fd848d2035073e24681cf014a099c02084930b52136477a851927f6116228cc0a504ce2d3226cd49505b2510a22cd4f72071073e246849308ea143c22b80a504ce4994a748ef5139a073c1828309191211648134493814a099c77a89cd08ee0c141848c95207e11660d493fa839f115c72a85a91dea0c142d280a524ca273407c858d04ce010402b8085096e271c4cf918d078a2eb2052ce55014a073c64f426f8eba17020e7c0a52832321c77a830118ea11dc1758c6d0d46197c32986a7192e16140e78c3125f64e3c64d834729e1073e2c682ad276646dc31987bb19461f6429d854d192648bc64540a59caa073c64e80a5039e3954236901c84c353b489c40a5839e39541308ea5014a09bc6e490fb25f640cc139c489208909be72a8f61170240ec782847525de40a2130ce55039e3e841308dc91caa4dbc7e581e525f64114157803b1dea11dc1759041286a15a43dd836927f9098672a81cf1f423bd44e682eb060206347e582ad1e0a535c8fe41cf84c2073c2368c84839f021402b866b071e395422b85a7039e00fc4cf91db1dea31cc1378c2f21f64bec6468489193109be635866b0cb60d7c1568477192a16142c6894712f227441a381f91259073e635838f0cd6395422b85a70cb60e4402b8ef504de30bc97d803d039e4e3c64c858708ee0d1c64a8081293a53c2137cef5060231cc4e6818d05d60ab48db87bd1026122c64685470a823284644826f0a5e3242137c713096e1462130c26129c209840528459170209cc80b8261014a11641398dbd04c2029422c8261014a09cc7aa8f951df2055477a82eb06023efc15691b70f7a1e6ca0940a5970200fc139805703465054052885d04de47cc24984d928712e0694d929d070a49ba5a6c305061249c222cc261169a3bd44e68477061206349378dc508ea4a6c6df84591b852d3613082731caa3bd44e6847706020c14184818d24de4a7c2d28475253612342458b81169a40e4910902c970340947ae8f0125de40da5a6c58d14c62d3415684591f2d2d3622c8fc0856b204c9f4426180ae0ad40d18b4d007a09849d6808084c3015c0d1826110b92d3677a89cd05d60c040c6846d169a3e5474c8dbd1df23efc0f282ad23da47f25a6c2b51dea0c144e68475245211b49368e5508ee16940c6830105d62d346e28dbf1b86163425b8aaa969b122c5c0858d171248149d98b4d1d2148162a48f98971318cc2a4855120692e062a4902e969b3f047e28ee3245e49cc8fe42b5856a00f402b8ef5139a4e3c91c8309068e020407c9204856b11dc77a8301056a36cc6d68dc5055611b46de858d08ea36fc77a94e727321eec31987d91b9648bc29d8dc2856b27340c68477056a3e7423a846d1f2e3e542458f990a5e11647cd42b59dea0c041758477056a2d342368fbf055a46dc3dc882f091640542a3852f203e537480b4b4d88da406215ac4751dea0c041758477056a3d7479d858d055a47343198f630916151c7ac42b59dea0c1472a847708ae16944e6818d06120c0417582b5010a53bc9f0929b10ba538c2c694f70a5e147c420818311ee2d3459e8b89090e17f42dc8b80a9ef14bc9e253e1a9de538c2c693e11f82473424586332042) (q (ReplayFast.packedGroup 6 0xd6c20583890456074c51f82fb08e6154a081c3ab075e2a8c1a68a5481df06b455f846b0b521d84561869b00860244874927f065220ac632884910a220fc323860b02062a8c1a4834d14ee29541238ab50c2208ac5498abb158e0d6c205841d225a03bc0e98a3f05f603d439584c51559040e19481ad0b522afc02180910ec22b0c6328851107e191c42a87ed0f6a212434d90e924fe040c55d860f0c1a29dc563834707ae2954549822d06b60f64202912d04b22a1421a810d2641040e19481ad0b522afc02180910ec22b0c6328851107e191c30588550fda11ac874927f106a098c53b8347213a091c32b8a9307b21014542843501b2444c5078385037e040a131c42b0c162afc175861106aa2b1c131827107ae169ca908a92835b1d845618043012243a494088350652020c55f81ad14aa0d1c1a68a7715460eac3a08ed90b6e1a7276ccabf11562ad455d823718ca214441f86470c1618442d285a123fa2b1c2368663090e308428e872a98cb1ac49458677150a03845544ab5845e183c63241ad957e1d845618043012243a493f9281106a0ca44158083075e16f47ce81ad157608b455a834914ee183c632872d0e6a2b1c20e92d51db13196323883d104e21342c9864d0d612ad6021927f048a091c5498083105620d494090e901221d8456181ad15762afc2de90fb15460d543a08ab5187e14ec6328f451fca3bac0ca8103820628fa632c3cb1e3a12247954c3f9e5a0f2c7f64ab5957e2b0c5518741084e0c2c56387570c1a423a123cba5083e52a20d6c2470ac20ebc122869b11560ca455f85bd1f3a2ad46328399070e0e4c120823f174a035c0168a7706aa43b45498a0f01aa102c22481ad06b62a143968a3f187e53b2632cc650b452ad64558463028600b455a80d503f22a12632c5bd1f3a22ac32b8559156a07e454280d5222600b41d9846315461d046324561847615840f84247865208a41158a7706922afc55185bd0e823e741238c6508da350a632c5bd21f2169455a860b2a2e319284fc60f20811f460fc8f9c8ec320d417c8a85065202f43b085d10fa21a0c55a4761906a010c8749281065220ac3b08a55068e0d3455f8a771546427c55d860f02862ad42d5881f104620ec32384311eb9427e1e1823704f611b423a84910cae427a3b0c76102862ad42dc8abe8ec30be454287611f391f462d485d70ba2172c52a8ab515760e940fc822d0fa14c8606c8a0e9db32a143b0c1f90d3b050c55a42fb808649fc5d28a93012243a441a882b157e14ec34e82fb15451a761a4834d25aa1e4c2248a7714aa2a1450783a1077e08ac0788ac30d3619e42de840d10aa53b435a8735099a2b1c2908aac85f70f6454280d905f2283c56181bf0e823b62081c04324fe2e9454988ab012220d4415808305f62a8c1ec8a8501aa040c0d881ad0d3a01840518355076a544c32991128d3b49fc41a8083005a43b411c81f10ac6147c243410386be0e241cc839d0206444c32b932085f70d6c874927f106a0ca40418349069a29dc52a822b0816074c081952321da14ec0d741d3957e06c40d680990a761494291876103a62b1c55683a1141e1a7430882faaa4722ac1c4839107320e74081844926422a8ca90c65707b2444c542551f87260e1413a551d8c4e188c11f85a2aa374d54a68521d806246b28fbc4b723ed42b690e90ad267947de8fb91c6819302c40ae80c8a8231784a085519904e20f2a8bd31d0c8d13163318665098a0e642d35515876a237276ccf4b07963b62a89c35f076a0e7a8f4c42723d154462e391e497cb083c17c4be38dde1bc483443f787ee0fa45f147f987b60fcc1f68be484df09bc3fc550f849a508e12a8f9c980b1c44602541b847e508a9e3d419283522b615193c683d715dc0f54499875e22b2080c10109311e260198788a66f1b642434801a66e2004055475d8eba1dbaa86c77f04aa01da3f2c0350fc9542e0879502a413189c31182eb0b164822553c6ad154d536e01a824d00e1483e2b9920e83d707ac2cd94daa573465c05492b8a9130b7430241ff857607fa3dbc6350f6d45e6311892f22dd455e87a914ea17b45e48b24c0f80e642f495449c3810a50ac2f38317003a007c24389c30155302e0f492c4981309545e74c01806252220e7c1cf0ef92ffe8ab878097fb2ff45ff8c010e7e303a5ffc7310e722ffa5fecc0917fa1ccc605497f86be0ed44bf54dd8672290aa5fd4bf207e411c31f8ffaa97f52fc7fc86391ffd52fe31e863b2085466e9d7919b297d4cbe0cf91ce984b4cbc7774c079b8212846bb4c05980e301461294dc980f1cd439c8731180d30963a087370e7a3092a84c34b077650daa83c2bf1b6d4eee9dd809caa0b05ac9285503833624528e5c05326a6472c8c055018c3a08fc8fe54ff885a4f42a7ec43103990d063e5834080df1dc485991a700dd53ee31893d0a9f318c48aa5299a1d20054a06471b89ea13dc240871b259a181431186ff253153c6018808aa9df08ec2b085a2a87702140f4943aa39f12dc8e792f2a9db16f494544dd89d648c207ec4dd01fa11840a084990b4601e403d823b0059539e3aa86c2a9c30af41618f8ca947194ca5154df8cda196c25640fb81f203ec05354dd8e5e2a8aa6dc5dd0ac94c860f89321073d535e8768425014d52de28e8486a95f1c04966549d9d46) (ReplayFast.packedGroup 6 0x34c06e889505f2502406f8cb50462381422f4b4b970a2da41f48b4a9c0b08ec7024cb588fa143421f81df1b0621ca60cc5bb0b6e24c260bc93313ca16e44eb4bb9887e0b9c1a8470f876e1c3c65a911288bf0bec5dc8c1908be305a702c2410469358603090ec9ab7122c6e246af962e19cc8a286ae9a6b23cc46b88ef120623fc33e84c9228d1c3e20b8ba51a6a0edc20b81df088a1c3c16582fd28e24b5a69ac3b7082e449c96b4897896e225a690c061014d330e36b92d6998312346e04cb788c2130265ac65525ad32ce2468dc298cb0afc9e64c15876e0dd409c869510b11c3e0f381e90e1d086e10d9408846b03749424231846a08c25fdc033094251aa5dbd2e308cd2ece0cf91f6838b064448681c4975f42bc3d093de958f066c92893eb27bd2aee16e8220956b066c7024aad925e4b2a54ac5e105a607a4546d2c50c0d2a1e2ed80a9061a2dd498280ab0c4e42a43014a8380aa4822540c6bf21d61a143014a7783364a3a536c20f2a2908c6118802c94d715642c24a578cea16dc35849a7839a1e8c40484fc8eb71b6439146f386d20012375c23306491b9e04290d68b1f216c053805f0985101e72b8ecf080e383a22ec3bf29150d76285870a8407178414d41fd806a01b2002c203000a07f2182c6e12819089e1138f9128463482113c227201a09346ad4227849e094c69a418f8ad240ba070c55b0afe19542f640b59056010c940927f21f643a404882a102a203844d380b50dde1bd40c783051f8643a41508193044d0c1641a8f98844f291c81641938a7640d20c7c0e1016a1bd487d8efc816b010c9408f0300864a0493f90fb01220544070882b21d20a844d38fc9079629ac53681e514ee0d746598cb9196a32dc83f858f1cba029494d8d5d006a014c379818d031e064c0558b0305d60c241829083050a14ec1cf87bb210a0e843ec875b08ba1bac37380b5044d1bce15081e50b1e39741e580a51aba079429d90850a6a10c48348117038e518c145458f8796163a374d31f0b2342ac142458f8322295a1aec1e507960a8437886f30dd2295c1e582a1031a06440c781931506029405580a716060bac184830500be0a143dd87bd0fb21e6c9c2835d016a2a046618cc519823584848839f26ce0e84113c58f0b22089a540c53b207129de7e482a114ee06340c88a810de22a0c42d90630a76416a541ce5f0a76398a540d05510b6397253bca6d03ca0f2c52b4a6d906a3ecc7da86f10a763eda535c043250249fc87d809102a2038441590e90542269c41a8fc91f3e291ea2c879d21b24ec24d3c835134e3ce476a8f470ac63dec3788f850a763e040f2854d1ee2291c52bd3870295291e0c6819f1c4a0294055885b1a2e0bac7b4828529864d4a4d3c8350dea456c7a08f371da214ec0f283cb1eee0a2c3dd87bd0fb21e6c0a5818d033e3884052885b1a223d9c2a6935328a920ee17a919a8fdb0654a1f845b101e001ca3247d187963c0a3e7c45108f51d867e383cb1e011d4676d83cb1f0d1b564d3902481df03bc7ae46d38b721f4234ec6690cc613e2325c0352551160676683cb1e75158e8ae8ed4898b0f2c5fd43a58caa0e92232c02b03e219a4331856328fd117e2d98bb2881f066c0c88f2285f70bec2078bb10b5a2eda207c5bb0b6a3052205d5170d610bee2de85b10b6e2eba0e9c347296906b698e86b081df3d7c2b48f3281c3010c87d927f2502020c07790ef01c206b438581d305f61c343a788a725bd0bee34286911505074e0e9870d0d0a0f6454841d387b2222c96f410d8c1a04320d6c0e1085643ec02192810e161cb493f90ef012220d419480bd010606b41aa81d305f60f6452494ed10961f3c9ba81f9151a1a3438683a58cc6161a17dd0ef03a60eac17d8405081229e454a86910da21c3217dc70b0e5a0bec52388870b7a0e9438686590ce2195c3588851107e191c30585ed090e14ec27c43a5910e4b7a17dc6ab0e161cb406c86910e1a198c36486d50da61b442438451003e22bc43d854d0102161c2de94b90bb20434131c60b2139074e54788a307b22a0434892df0e1906b6070804324fe43bc41a9515035a2a3c1ec8a80835b20d4a8a80e121f6010c940927f21de06b42d485b70b022a341ec8a7e835b20d4a8a804321d20d1c07090fb25021c2c396927f21de0ca43a383ab035a074c1ec8a950c2229b20e9ca6b0c222a1a0d6c647107a20ec426885f0d624a2c3258a6b08262a1a070d0fb00864a04385872d21d220d419480e1068e0d34a8a8a6f153e29ec0e98aa1035a4a2c428883f0c8e18443a38aa4835b16a42db85811535038687d804325021c2c93f90ef21d220d40d680e107420ebc1d288dd15061d4453d41ad8e161cb41948a4b14a229243a483490ea2295c5228a53081e1b3c308810d0b5216dc2c08a4c81c343ec02192810e161cb493f90ef012220d4194882b010606b454f8a8906aa074c55085bd01c2212442f8747153e223c3968aa5081e1b3c29d854d021a183454e856108be091c54c8511146a06bc21280a328f600b2123c961005a119408384c281c316f4a7686b114f619dc0708a9683a71d3c38541ada1f6010c94087530e15043638a8647020720fc43340ef808643a487d927f065220ac3b08ac3035a2afc08180ef0e5a1cd43a08ac715460f5c20e8349069a2a4c2248a7714aa))))) (q (q (q (ReplayFast.packedGroup 6 0xb5a14dc07b0536077c225429b86be08ec1cb843b08720a6c21f4443944628a42dd8a1488730d7c11d839708760a6c16bd3b727690a6e06c8184846b0edc06f870f00f61a5c11481df08961d4c11a823b04b605442a1923926a908d60a88d832956189c16b8d93046a0a6ca3382e885af47c4159d2910c0d08d62f782e5046a0acc0ab81611b310ace6c2816d1d9108d615982d7087208d46c3816d1d9510e66ca816d1dad0b5e159815702c2366c6d482358c620bbc5e040d386de034c06e835f046a51e423e847f27ba127212dc2431eb2055c77e424382e20594766423b80f60edc103422980f60edc20c820783be11120f8c0a7063906ce1db93b5222608d432b81f0826b106c0d84127883208f4a3740b3876e034c63b407b876e02cc88986590ca601ec06f9409112a0be406980dd1d82306c23783290e1e0d7c0938443087208a4274814100d6029403f80790366081c09a84710bb24d5c5fc823b1a6a2ee411a84850c05081e04382fd03da4e9c14f4135814a2cf2033c06728b5049e27480b3112a0be47608c1b08de049c1038135027210dc9aa84772085081e20e813983be1e4a09acb8b0e761cbc5c8412781660be442c40b38166131c09a9231076e037c60d8ec100f60dbc09381df182a246c03f8871040e08d209ac3b701be306c760807b06de02cc09384c703e6034c06e846f0652110c0a0806b00fe01e409c81350ea6081c01688d511f224041d78499228a096a103c0dd01be08240f3949b0d524d3209ac4c7076e037c60d8ec106de049c09a413986be1a8c1c085d10872172c0f382431b4d04d61db8443028201e47608c1b0e1e1d543a988fd16da2e4c11a820907d22d42093c4c711de4f7447984c929ce23fa059c4e9186607cc03d80d301ba3b0460d846f0652037c1db80b3024e08341098135123600b209ac8d711de237c33b8bf9268208b447b4127816630cc35581f300f6037476082d7183611bc194870f01be0edc1af8139026a081c093841916cd049e6d3924528de049c62b8b4718f5081e134807f040e1f3c11a413580f244bc0a08437026904e605986ab03e6034c06e8329076e0d341a482090272237c016807902822d2421b946e9693034c06e8cad1c0a176423d48df91be235c5a488ee986701ec1b780dd076e0d7c27488590d460e042e885d70d86172c22184390282079c6d3807904870d2412148599d82306c5144139a56a32ba09ac269195e0972093d2451b4e51bc61982b118f501ee7608c1b08de0ca438780df076e0d7c9da8375229207cc32986710d1601ec09c813f086e131c093825d045239b409a8b9316a20fa45b64135a682395a03dc3b706ea196405d86950d16194c7609149276a306c23783290e1e037c1af806b00fe01ec03c8ebb1da210dc09a885921620d241048229221232dc69a802d11da23f447884c901653b46052813d036611e459e4ec183b203640c08835276939b60f9832906922d9a65ac16d196939760ef92829b4f079c1104d93a322364a60dc1df1835369624581611df90b5e16b843f2769306e0a8846f076e305491c847718352f9e115934096cf285450f8a1914522d261158b17075e19dc5f346f796922d9c1f48b7e8a7f14fc37b4d919ab640ba0bad02f1b8a05d47504cb582c23b3259ecf011eba392c3b08b3c9837306c6d28d90983705840b68ed29833306c1f48b6d16ae306459b4c1b96662d145a88c1984561aba5c6c6f10dde40c25c5cb8f17261cd45ca42c985620b247e44b419d82189a4cbc9971da605947bc4b3d83222c9a4cbc17102ae3c72237c5a908de13b41c0494d8b3a176c34b862689b7136c4a68b3d0b622cfa4a6c5bd2635136e5a08b8d0b662e2a1f3c4db129a265c1f38900923701e460a449d893a1b8c33746978d4a1074a37446f983232d434b835108de085c998891a9833246c34b8bf9149e16f455bc5b5156d293e5278a5097f31064353823f28dd2a462d98ab892371c3c548891b17f2299c48d83e7145130560ef926e97f31a5c2378cb50b520edc1af8209042e22644eb8b8308be1a9c5fc8e05046a118c2d185a50bc652625fcc46f0e1e2fe48a483eb1835246e237891b0d2a2aca34bccb504ce1a5c65a821308de0edc1af8437214e5082237c1df08de32d41338697876e49ba237c6970ace32d460a82090692117c3538c1708de08d4702807908c651bc034841b0155305e2b38c19182d11be0ef83b706ea195c2d48567182a117c09e813908de168c1c986971cb930560ef8cb51b4e00540238c149b4f32d42b3822103ce077c7368793072e526a6c9cd9302ae369a767c2b31b6539b62b3835f08721a9c22f4e639cbe1f563ea8d7302ca35ea3eac15d0fa9397e0b98e6c9cbb32d41db8209042a117c353946f0482381463b802c90b30edc1af8375027e194c85881e710b1395e59b8b4307d22cca63bc3750cb202ea34bc567196a037c0088023090631dc712822105b2117c34b91490a1a395a34bc6a718ee12142418cb50b52037c1db835f06de077c34b850d0ea61e4c38383930cc652642d04cb581be225465a93b501b2120c28681df0d2e21c272bc1df0d2d389647e85bb11a932d61db91130ca632d4a3783b70b52389403f827a9c4b4ed420e83b72226195c17c94090b52117c2d185a108a244dc2318561046932d61db93b501b2) (ReplayFast.packedGroup 6 0x40ba5f8c48b19992fbe2458d7697cf13dc9bc4be19ffa2f7e5a58e4e97b353745324bcd94ca290c1988a5897970e4c2d1892e8fd30e043f480e88483161416c857e80bb017412085a297870b548744bc185be1784301468987821a221d3c3a714ad2ee62428c5e972b10ac19c87c0972725a439e89669723171c9cb4b8f8d2613fc5c5c49509592e1e20d841901552e1620c834b08992e0e08294cc83b307646be4b7f876611123f5c117021e450435a4435875610d43f58a568c8f183c40f95190c8d0f3e14883ce922f00cc604490f8042004407148b5921e245c26688b491eb122482548d791ae238c0fc88f496db1a7c11780f096d30ecc2234b67824201e24c1c96f13052d76311823f0c4d2d5ea7785a308aa00b25aac5db0c452d4e818818f1f311936029811300e515c637c86028adf15bc326857096a33bd411993e6969f12247fa4b4b85da0bc47e54b4989123bf25a3c4830dcd2d1623e8b448d1308cc3444b458906180a512c2b9144506d61c483850369120e2788483241d268e16881e9144a268a5a1c4570b1a4e5c60e4b4187660eec1114b3d8d2a03aa37fc6f90dfe38f259bc58d13552ccea8f8e64942b0a8c50a4b2f849a00d447b4b178ef6469a4e9d2df13a52bf61c9838504f92ae62949204956f08ac1988b16955703649da4a938bb62a02543c0b117f5218e235886291bf0aec12688de950b4c1c99e4a4fa67a067c0589286929b253498a4a2d8efa28ae3cb814a945313d42434a27a9ae0c7a512d1eb0449288e31a825527812886a6b81b09433163450ac2ef23991166177845894130b7495b494d8ef6027248dc2d5271d23de02693150ef6432a46fc6312781235686391b4913306c42148629112b189c2af85a291030c349698a8690cf014c872807090c70b648f94859942a289c19c8a1c8fbb011ca1d47458e8a4b2a38bc3bf0eaa1c32344c4252879139634483c509ca1b0a1d4c68b0751041e08393288e1b1a2427086c28d9b1d6c20a86068cdb178416a92bd0c0d12163668c9918fa19ac333865b0cda0d7c38b8c2f016a20d46238c6b0b0e0da42a48c8d09661c3437a8bef17e21284242847319111c5e98186cd8d9a152464646cd8d9a1c3e2458c2e8d9b31f49578c73016a20d416d8c4718d61b3462846f786d22bf2371c60305b21612367c50709591b361b0835f05560da45e146a98162497a34dc6a90d3614bc2448c8c8d531a6c63e8c9925f614bc34bc697185d1a6e648846d18fa11d40528c3b190a32249978c508d2f122c64646818e8e180a33ec67d0336065461c467d988a064462c461182aa064450945a195722aac2668a088aab1c4c8f645278b62228a1b1c38f070609f4a2141038cd60e3c1b1839106ca168c03481030c49136e5ec8be10e6e2f7a24ed2152156477a242d30f192911be45690d90f06433221dc2f1277510e62b48a4c88232a141ec8a9281e31044078912c8827149c8b743cd949e294a196cab715790b5e7518dc702ce3d7a160cbcb05370aa41608db2852f1b8c71e423ba9aa050a11ac477028508a634a8586840f189439241ed883a1c9a0d9c841036636346bd81531b41037e02080de823b07b408e8e7683db05640b58e68836706cc89e8d74836705ac0ac8d72833b06740f6823d052d06760f6829d020712149d340fd8906143206fc25f1b4d03761cd941e80f7370477e81551eb101e61db807b00f20e4c10340d39146220c198887a80f301e42d480d30eaa44d2069c07900f6034c2d4807f2205034e03c829b05ae08d411483b701a61a540ce940881a708d414d82d700f2136c2d4822900f61c3c1db80dd01a6444c32b891b0b42168c228894d123e06ca069c23505360b5c03c80dd09b60edc72e810300f216a4059823b072e08a434b870f01be0edc0ef84e91236034a06ece251131034e1b780dd076e0d7c06994790056160c07e8b40820701ec081419d8b52084c26d90f90ab216844a6913a83331844209407980f601e4081c1df0ea6112a03cc07905360b5c11a823b083608a434b807b0e1e077c225872d0eaa28641db80df08064a44081819d16d22cbc5c38b79170610ec0cc8b3b041e01fca8f419d865a289a0ccc6cd06b61a6c11583af188621243ee885f225a1c5c9688199033a3b2c17783cc865b0edc06f84032522040c06f8a2d0be219ec308893710c62194433880d104e213441f881f0c860cc45148a1f25ca13242b585551442285484b8a2482072dbc5ca8b5d16fe2e145c78b930d9e1a04308871510ca21349728c43098e2d0c03f814080f30a6c16b823504521a5c03d870f00f2159c237832d03be112c304872d02062dbc5a98b8f050617cc7de93631791040e08185f71b762f249b18bcc82072d545a78611126e17c40818642865b1c3c114823505360b5c2378439065a2e3c1f48b6a887308d414d82d7142d0dd65158a2d0e5e28a203cc29b05ae08d43878b4b03be0edca04869506ea084c106807b08961d5403c43e78ba20e0203cc07b089607cc06f870f046a0a6c16b86f707ce08ec1cb82290d2e0edc21d8439098e050403c80d2887311bc24e8b93168610e45a9449d8e5a306424e8b3306622d3a24ec3e906562cda237cb5716ba0fa45a2443b8cee19f45c942d783b2220214dc07b05360b5c0ec80d90896150c851443986562f9a16bc29b21f6)) (q (ReplayFast.packedGroup 6 0x11444d984910b46305c1c3839316ba24ac4eb8c2993320bcc479940703da26de29e8448936711fc98b86231b0a4b344cc90d29257070c39d85bd125624d44ccc47f08aa00948b9912085f3070c89f82f90da214aa4b5c47f08a6181421086d1094d23fe23f847d077e505422448f39366279c4f2873d135923ae00f834921d9235e48188fb0e7623fa3a8cd9b11f5136e29589e90e6e27920e9c3290386005c94084db03a60d841c1838d090a2ee49578449086231cc9d9898889b7005c940801f08ee11fc8ea86a30d4a30c46148c6d262e0b0c64f8421059e235c63a8601093a4ad461e834721d910864a889490e6a252a0e9c47708fe47540e18451084236f46d68ccd006a074c30388d7059e0f5c26d8dc108e636fc2a4852f1b3a46b46e144db88fe181c1678db303861bc4475899883a7108423f81c308aa00948b984db0ea236cc47981d311d62642479c4210386136c3a88db308aa11fc01291731b82005c01486d1227e453c6c481650796239c0c3818903b603a23a8c47f00560b3c14e41d388fe47546d68db30556074c475894083a711fc8ea8dad0556007c0e1860103a60be43598dc90ea243b46b382f512aa23ae1e58d888ea3070c30081d30d663724342801708ee333423f91d51b5a11446de845300520bac8db84730f7636fc4cd84ad0fb24d9c074860d180e2712359c5cb16a9074e0e992a3069214ae4db87390e8227c20e9c45508a237240e9801f21da359c17a89670e6a25aa26dc47f08aa114c00f84510dae38f425386850c0a4ffc6b58db307ae1f9c87692a30726105c6b38dc90b4e0bd426d89650c1a25aa210c47f23aa070c23e8453004a114435982cf0ea20f5c46b91a30fce0e542108473098214ac2a981b911e6228a46bc47f0c06235c4f489e70e5e17444f248d788fe180c46b873b0e6217444f848d788fe180c4f987350ba227b23a8c8a308fe475435981c308fa00946d081b91cae468c6d28e5d0ea21d040c388fe8ea31804167847f23aa399488e8691030e239c4758751069a235a732c1c308aa11444db8349069a4a8c2ec92290b4d26de4db8735136139766d281b9002e11fc8ea81c308a600a417c8685223a39742398891095a266c47580e90315397639c88ae936739744d9873b136139763a0873f13d9395e23f86030ba238960e18da7914e1cec4554da188fe475435982cf038623cc3018da10b02266439d85d11329368623f86030af2005c229802908e6152425685d11b3605448d88e5e9b37366c39d873f11fe07744d84d9b920627b40ee8741136523ce23f81c308fa00948d18c510a7a11cc6d288f3082a366696591850b9e24ba4e7c48b1f8523ce2298451097a122c8109015205a12dc4e788f30e7207744d24c5189163d62359c1c308fe00ac22986050c0e129c36b86d1053a538c4a489510e6a17444a541c388fe115401281c30d6631446508ca31b96411c30391731811361ea0186d126f135ce3cb87b9290d2e161dd8b849a6b16d44534c7b803e43b262cc8bd21bd31460e18c508d670a84359845508a234d44518c5918f6366c6b98347213a35d47b1904308ee11cc6a4902b0062014c85e93689ae7366c62c8d350d66366423b8d871ae5366600f90ed1b3631ec4518d3505421acc7b18d491ca241249b4877121661fc4a474d758b5211546cc892d0b7216f44e88d7513bd366e62c88a30d6611fc22a84511b3636846d38e050c4a12442d18387072611241aa4e0588aa005c00f8451068e0c1c2d18d852746139c6ddc0810f9d369e8218da19b3631ec69a82a10d66007c23b8da121da394497e8f631a921fcc3b993689b43316423b8d9b1a6a0bac1868e5125fa352445e90ce9b3731ec62c86b308fe162c8c4862505d60d1c6cd847708e639448158f631a92045c46cc03111b1366e62c88a32086366622a85b10b6616ac4998d75125536362d885b31265361e22a8017003e114424885a301020e4c11f879306a9361623f862513be0d1c6bdc5bd125935d6343824098b331647ff4d73913e410c2c690489a6b114480f4cb7846e169a657c89f0c1a22ba648c691044531ee0e18dca98af15ec16f450992e20f944c440db8a12036c27184ae8387005c00f81c324724e3c62c8fff016a20d494084771d4e3e8c0a1904720860da42b489771556512404041c38386394400f80a721da352465186b31ec6114480f8ca118ae3a9c0878c7b10de410c344927d10f6412412a91971ffd31ee05e810f10de11cc09d41c388a2407c6a486b31ec6315c7538033021e3c1c0a990df032202c43be87810ed61e5c4f593ed028e0f640e14c77802e024262bc6b31ec602d462b8ffe918b1284462493d927a250c1f08970927b0f6c1ec893c98b31acc7b183290d66315e22593fa9577221c1ec888a8f67223c45583f1110d095e01580170af62aea078c22b01e21ecc12b4c4588fa19546224c51891a372a359c54f0a7a114c22884bd203e40ac44b903c842b1a342bf420991d626241f589b28237082410a802c81e703cc1d884cd02361aca488c38912212d965b28b6f87b20fc45b748039866501a268c4d125da200a622c6650dfa46ea04dc0550336026c621d24d1cf930e6073946901c530ce2bd8dc4983b122c8164c1b891640ca60cc48b1a7d302624590348927124c6184bfb96ba43e43114bf98916) (q (ReplayFast.packedGroup 6 0x52c225dc28308fe115401580250976520414f85c90d46174c30791ff0dae52c22e4c4bb08fe00ac14f86c10386172485287e78a5626b22e4c6c10976070c26d847f0056429414f44bb8d820a0c08181c309761724307880318f61732307c47f0ba6180a2e6cbe10b9a2d2c17a8fb88b9b38cc1778e3a897743bc25d81c302060a0c36087e70b9a040c0e1888f1332005c0e880908b9b007c056847f111e10bc4608fb91dde17341e58625131a25544c8860f17c123062178fb91dde0f2c4ca874113211f9e16f88fb0ec223044a1894b2a2a1cdc4a883d7127a250225dc283125a15ec23f860307ae0d840e187e70dae0e5c71e8685097524b614186c1125a15ec23f860514da263a4ddcfb91c763ff477782f5079625524dbc6372781266621784311e99263e55d888e92d30f64443492d8af623ae23f86028b9311fc31285c90c05230623f86068d8321ec1dd81030d82111a3b0c47f0ba61812360c10308fe1154015801f08a20e4c20c841d0836105c056829f2546169c4518caf17c2220a2d7c1c30977228c4538735115d0a0e0e1828309761b0421583bf077616bc4cc89348d83070c47989690c2724c4493873f126912ee14188eb040e040c7fc8c95192e070c23f8455002e00940149173085e16bc31b90410c461b4489f914f0c26249c4b889a1078212ec4604613802e00a41dd83bd124224a425d88b88b5f24c41dd89ac850723ac14181c3040e040c7fc8c95192e10bc22a847f004a45cc4c785af135a26c431b852b20821b444b38727229e14d429089a1204a13244d245af840e040c7fc81c308fe00aca1b84470c4a105c820829f0c6e1d844c8428391d6081c0818ff9038611fc36086070c0623cc2d783930506184a315d2a50685184e496847f0056007c20c841d0836105c48e89390c5602b414f861317bd266639d893291d7162c10381031ff2070c4cc842f11d5266622a84510b46261e1c390fc91d7115422889ab0922249a35ecdb70d57122c7fa4207840e16a408181c308fe115422888eb114618fc3198c7d1ffa1aac54086c1070e0efc35e85a31c7a188c4d586d10e7e2782355c1030386228c31f8c7d0b5223ac103845508a2261c479852b133226cc2488c170d5626a24d9c9df0b6e27424c3c5a90206070c451863f0c663ff44b3820708aa11442d783870776168c6bd89de92cf11fc22a8451179516be0818446840f26cc4db8967038626cc4db84ed0b16040c23f82070c7e16c42d789b1125e0eec2234283842209da103c1c30b5223ac4d989b709da162c08189d513ca26b435683bb040e0a0c1c789871911081e0e1847f0c0e279c108872f280e09dc4f483930466081a475c47f262e23aa141c6011292500c346847f08a238f44cc9509152a1b5c5fd89e912ca0a0c4c849b78b521b044b483bf135a16cc49349b38b5211fc4d984e7150126ce35589678b5a16ac4f246ab8856040c0e186ab12cd25a61e186c092cf16a422989e511e6275c31f852b0c0231f463f8d868d5710ac2d481c308a61aac3a086ad0e6e23cc4ea89e90c021a94368940326f20e3464485350e4d256635289578da238f2495d0e911f753846db82b71b59200e5c989588b5f11447fe858d1fe113b669a887a86e71a1c2c241d389da0202081c32903a6040c401845108aa167c0e1847f004a23ac1b9860523fe180c16d88fb1b2224ac4ea85ad0b5e27944ab8930925716ac6ba85b112ae275a47dc47f0652074c081880306e6181416d8603038623ac012845523fe11442cf89dd13a236446ba85b712ae277a401c45108aa167c0e18383071a12145dc8c85192a32742248431166d0dce23f81c303a6040c1b98607280623ac229937913322a5440148eb88a211542cf8c87192e327c2c6863313b9200e0e981c302060dcca0188eb08fe181c37e880291d700ac00b913513760872401c47f0386074c08183730c0e1b5c22884550b3e1084401852b11f623ac4f8899d0b621d82475c73511d626541a5828312cd23ee4ef873513c523ae39a860d126616cc82048038386074c0818373084211fc30386d72806114422a859f002e27944ee89e913221cdc4d6828312ca10641a5940b126243a496a85b51006369447d42838506184c7e5437388a211542cf82cf0482180434388f312560d3447583730dc635d44f289dd0b6a24c2371d0411f8e0bd4725437392ca259c39d89688207074c0e1847f08a24c5c1b98103192a30a44d98bfb13321b8c479865503da10744db49b383a60dcc0818c9508fe4c5c22a80250c0a47fc4d94c2983a60dcc0818c9508fe4c5c0e18455004a11441c385a30c4a188c495899922e618144d9d02f05b6356a495c47f0c0e0d2447946e388fe115471e86d10dc6181a1b9c47f262e1154228913515020dcc360838707861af42d18e3d1256188c36886e292571154229940b0b0a4892360c47f131e1b04343860286e70e0c32d86c0820711fc081858b0c4a4624789862307ae24ac2d985b1126626541a3837312960f6c4d8492b8206162c789847f0c460f5c8c4862513ca26442da8931068e0dcc4a483db1359040e23f931703a6070c22a84510206277424885a3182e0e3c1c3839316ba30a44ea41039102074c1948455002e1144495835f06c20e0c1c6838f090a1a6c08185a30892381449e898c925711fc98b81c308aa) (ReplayFast.packedGroup 6 0x18f447780c31d450b0616082a79ff63f241538dc6840f228c225812d01ea11fc01582c9040e1c2c2398367069a0d24297835d19860a7c63b80f5038611fc173837f0e0e1b4431383070c5e364c439437f8056005c3468c9086cf03d4385812d08fe1154015845106fe0d9c14c829d108a0d2c84e86d722fa17621bfc1c30842107429792ca840f081c164c2c91c4a0dae273923086cf005c15090e9023d0c8e23f82f98832525a164c1c31b4e0b241df812d08e61b0c32a852f03da0be42e58caf060f1144814901d1ec240ec0a48f0485f311fc2e58622859304b416483bf08fe172c497844885930b241df86a3025a03d40e188ff05f21ae471e8c990c5e327217cc0f50386005c014943901d20be47af90311d46409c08888c485f318bc81990291d4a3d84376811111a10b261df812d09d6112423b9354850717c44a242579e9a3bbc0a98e92844312247fd41f7802e00a407184e301d505ee08f887e825b03d423f84550056005c00f845103ee228c09684912a120d3436390ed0c4a43a414c811f1276252c4a385b10dc504b60e180f5114607dc00b801f08a2088481f862f2082259c0bd812d0f260d2404090e9291a2e02110c1c301ea228c0fb845508a218e4319904512ce05ec0968449060e0efc2d18d8d113d07de07a94bf114504b623f845508a2259c31281f70891047e9d082c91d9d040e4ea85f713cd03d608f812d01ea0914081817b089507de1c385a282f7005c00f854f03be36ea08fc47f023e180c2e8847f023e180c2bc857b025a040c22981f7044205ec2538397088d05ee225911303be05ea110c12d01ea09140818017003e0e34191844d03be02020fbc12d02060e2c1c183bd076638f40bdc1c3002e00a4225890701c602446228e630ea1047e07a82450206070c00b811f03ee095c0bd838b070624ac4b5417b825a05ec07a81030506088212bc11f01ea05ec12b8283866a21fa12bc12d077e05ec07a810304432524195943712c9047e096811f040f139c448411f820604b44c380f5048a180495a82070bde070c23f84550056005c01284510bb208842d392a3083250dc5b4838307420ef45a0917305f2047c4ed89d50e6a275a08fc45303f21a0c2b78f99104220343b1884b06d602f412b811f05050be64be89810e6a2612141c9c1137a1cd44e242578186128435a88ce844303d41228601256a04b40bd810308fe115400b80250052114420e86d121422da4223828307060ef48b9914f01d2095c19889d512fa232c11089bc84af005c01480e912be254c45d895d044307e489941f78056005c9f1412d825a223a0bdc47f02f6180c0bd810318fe31f41038ff9025a03d412281c308fe11540158017004a1b948b98ff506fe26a40fb82a1135a08847c6822304ae0d9c89f8db70da205e43f3840124621f8c23c877929e234c2110c1f303f20be44b841f79352091401580170442250c0fb8f8c86ff040c63e8c7f0896115423f802522e605ec1038ff90836111c20e841706fd106e015801707662d047c6847309c10dfe23f802b003e111ca1b841b053e189c05689ba82f7040c63f8c7d040e3fe40e1847f0056114c2bd84a71f1a05ec30086d7053a3ee415585d112d505ee0e1820702063fe425d8103040e3fe42298579038611542e88e2513ca279c39789e9083a44545b4899107ca25f2096c2070206070c215812d02f63fe41bf84bb8ba223ca1bfc12d11d505ee1bf80f4825b081c08181c3025a10bc7fc412d8206070c295812d06be1a440bd8e3d0da210ac26d417b885e31fa096c103038612ec07a8245050614ac08181c308fe11540128999085e31fc7c691731fea13840968e9306d226043a0897c825b005c014812d01c605ec1bd44e188a613842b5868f095915ae00b802901d2076c07544e19fe63fd425784e11d2514ae07a82450206070c23f8455002e114c01280290d461a1427388cd2462266c1c1828322e612b4074842f1fea3fcc7498f8d09c312841b4897486ff0ce4451437b891636da191cc7d2786309a141c02b002e15ec11140f58206070c141860f064603d41bd84e10a560dfc2eb89288a571a14351835f1c7a1b4429589390e7224c2295cbe50ec10dfe2eb837e897710bc63e437f802e00a44909339117203a4061842f1d250dee30780f5064623349188383078624842e483d9124503d6191860f09760a0c10381c308fe1154229845106f60dfc85084270c0a17649658d6b14da143c29583ab0e8242a42908913139603d442789bd0d1e141c9f0452b932a0f644c0437f86461b0426d81c286f70c8c36081c309b6183c14183230976040c0e184530d4a109c36892cb094e31f4219853d18bd0c8e30786c10506040c0e1847f08a6249c191876112861f9c35286d10c0a15ec2538c6b056e31f2191c6c1124e0a0c0e189ad0646175c29543238d82183c4938a6d12e218044d4868309760a0c10385ef08aa1144850842713560c8c96585570c1615ac40d880d1046212c2c9837b06fe184c4d883c308e62332309c50f08a64b642638521134a213c4d0868f0d9d183e36082830386184c30788f28c271b0430981c289771b040e184bb124e200c0e181030d8212ec49388c10d46247434289310e720ccc49c8c7d12ad230649389310e8224ca401c9350e7e24c22e4c6a308fe115401286d722e6)))) (q (q (ReplayFast.packedGroup 6 0xd342f884908187228c056854d08a201fc23d85d7114e08dc119810d00fe09d41d088ab015a1534228847b0bae11fc2ea860308fa0ec43ab84270b52151c29d872d0d62214441f80c321ea1cac305840b0c81030e11b8233021a01fc13a83b5115602b42a6845108f6175c2ea83b10eae11542298699222a136c284407f8762114422988ab015a14ec2a684bd046e08cc07985470e5a0434035847700fe062c13b838507420f0c1da875709c6084411a9407298a17bc395860b0696229c06181ad0c81030e2d889c712f226e406188c6869727944e588cb12fa030c4de4211846e08cc0868477031609dc1e180f3115602b42a6853b08fe180c10882078696081c4f242118422139644d85f1114508462288453097a417c843889720e5081e1a589dd0b5a27520c5c237046603cc056810d08fe062c10886230e96081a108d3e70641081e23b83b1046e08cc07988ab015a11fc3ab8207041e084430184e4840f062c1eb88ab015a151c2a8801721d2061c103418b80fe11dc1d888ab015a153411b823301e6151c2a8810d08fe00ac663818b0eae109c286829d0dba457a286c20f04220b4c272c4e5069b0d344d644e5869612442f8903e869726cc2d585b113ad062e056823308fe00ac00b802906960e043a587e9044a188c0d9818b28fa2d9447143b1815a08dc2a8810d07761392079c45508a203ca11bc47f046e189c275810d115622bc44188a3113e02b4398893710ca209c426881f11360d2c3ab88a70ce616c4358928b0762221c437835f0d2a077c07a8b7e8697174c1a54237815a1d3411b44eb88aa114465b42379156223c286847f08aa11442758625046e03ca286c53b015913ae8f384da81e7173c2d140c3818603ca272c4190889138e33f86731301138611990ec89bb0c8420f91d289771a542c244b3802e0244471820f05d112464ec89a907e225da1b9c0ad0e5a22ac44f88a71136223c43f8673075617dc2ab86b1269e15b21a5c47f08aa0dcc34382110c0e15fa141c45108b9040e081894f05062522081c1030bea17cc4ec410d821a22ac24885a9015a228c39683290baa175c2e7889b114e227c2f886470c92220c41e834b109a223c1d58a56892302b4228845d08a211540868491113e228c13384b30b6216ac4538373113512ce086845108aa124445588a308fe12cc1a3887f0c0e17d481f44b3913e228c23f88830c4a427a205c5f111350436194887b115612ec086837d914e228c12cc451093216f4424885f04560964035840b08f508ae056872d08aa11441be822b045a12cc441889f115e427430592d088171264428883f0b7a19cc1d780ad0e5a102c324853b0c1617c444d85c7195e1d348f3888f09b70f7c445410d815a1cb419484db0b52228c3aa874b0b96223c457810d113d136e1c0888710f600ac00b801f08a2228c23d80810b121a1c44d82230da5074e00b801f03a512ee2a680ac89671154228822b045a220c850889e88fb1154338867b0ce6161c4eb4259875e096223cc399070e050212cc259228a1262086c6cb0812043222ec54d08f50dce22a837281eb107407a442187de2dba20dc5df0ae10fee0528b5087ef0a9496d43f588a628a21f9c5bd156d0fa60418992861f0c3c6b043e3877a30521eec3f307ed03de26f8b8e816703dc05943ad892e2ae2037c03100dd0ea61558e5486ff42bc956436b8aba533a132c2cb04c90d9e01a8e7a86bb054c85d430782e25092164c2b726590a5e94f90e0845f103442a4207840e236c1f58940840f0fec1f488e683ef08bc44141c383ba21ca0a2c1951dd903d623f847d072e105c14b40f1885239aa056c0ad028a054400b8091018b03140b9815d1b11031673481611aed02b606280ad028a054400b802901d6139407140c5815a0ee40a28151002e00a426e870d01ca0ea2056c8a7015a031416481c2818b03c40e188f301e226c4056c0ad01ea081c0a280f10386223c1af869112b21cdc1ee899c815b05140a88017005202b40758507028a054400b802901d61a3c22981f7095902b607880f5060e25c438580f1028a141c4d080c507ea0f8c4a189891ad61b5c00f8e6907a6055c48580ad1cee37e4299930a860f070c2298737060e1a3c28384b2860f03d4385814503860c1c21883ef07ba39dc4c2896d0a661f32183c307214a0f744b680c513150c1e4e280c51309081e348893e828b0514439850b060e0514439850b040e070c1b588ab0e7e0d361f8897c860f229c0e1820705931cf4455420781e2223a0bdc5d7044505160e180f5171a22ac07a870a825b185c75140f1838611f410381dd060e1074078812d0a8a14cc22e92cb11ad04b6078820703ba03d40e1870b171a240a078c20703ba00a418388a3083a005c04881df01ea070c07884470766038c1648e630a664b2a078c20703ba075c18390a5002e02440ef812d0b5203d423f802b065205ec14f811f10fe222c441887710de0d34173835b028a21ec0f98c53075a03c20bdc20703ba0c1c8528017012203d423f802b06920a740bd4307840e077407a847d060e1c2c2a2845d0b5d0c1e10381dd0052005c04881df01ea070c1838b8d13ce240c4f98e630e6a039438b89ec860f077423e850d0e2e369c4f289e90e5e279a164c47d03be0b2428687171b4d0b26731890311ae238c45991110e2e) (ReplayFast.packedGroup 6 0xbbc45684e59072462a100c00b0401138e2f6834a89b74334268c2f1273112ce241902c89233a74243d27b1df9120e01a91ac81970da42508111019511fe2f082d50c0911f686f819108b349341834455a62e43541a54401856e0da4378840088a7055c6d14451859e181a191c055064510860ae8ecc882f122c7bd411b86fa13e200bc0170235102e00b92028813005c4e943f9802e49a21f9c01723850fa600b94bc820f005c08343e7802e0fa2118c0170461086e00b821a87b7005c3734247802e091a1e9c017296d0f3e00b90c2876b005c3ee43b1802e483a1d5c01724c10e9e00b861e874b005c9ae43a3802e380a1d0c017133d0df600b92de86e7005c9644359802e4b821a6c017252d0d2e00b848681af005c06b402d802e00b2191c2f523390c161528458858f048c8d440df84ce029416c826d0af64acc1a880df21710ace1fb8ecc83eb0aac8d241ef802e176c37381f509064aec32b85950aca07bc16f429f97ae4bc214ec2f5058d0a6698391fa85170bb413ac3cb033e48ac3be87970f7209d40a7428985123b32141c4f5094d09d6005828484d30c1414e4263a37e052a11bc3cb046d0966626828a846f02c43df42338dc20f52115c0931ebd08a62f08a8c844b005c2ed86e70106430c0fa84830b2a180c8f88aad16a9084e35388568423176c5ba93170b2a07d2104c15d149d081e0898e7683f30aac97841f7883a1d2496541f5802e176c0428b4723fd076632c84f88247048c03c41d3896e128408984d08387178414f41ad802e211a0cccd3d014a39120c5d003016a3762067cff31fea128474940cb819e000c065410d802e45bc99b872682072ac42dd8abc81e70a64885921a81b740cc2458dc881a700c443340ad891a36f203fc489204d00ae1c49118804b3dc40878eb0803f399c0b28e96802f02b400f801708fe1154229872d0e9e1d1c06980250b16188c07983ab02060d7c34880db021a228c4578caf0812062c37f866f0d921b5c38a888b10ca0f6c426887f00fe00aa0c5c38b190632f446e82690d8a085c2ec410d8b1611542d484ed040e084c2c240db8206034c00b801f01b5040e00b8747115e03cc012872d0206221c0868865109a149c945410d81a6102407980250b16005c3a3872d114632bc44585b10e2a4a2c327884907da208c43f85931ad607da081c96901a503ce00b874f114d009600b874f114e228c012889f0d4e03cc08180d3002e1cb422a8453110e21ec945885107da2aec3da887f06c21b5c6b5866f11061a340d683f2820703cc06980170e8e11fc27586270206221c1f6887e8207034c00b8d6b1575036e0c58a6d01b503ce00b874701a61a9c348845508a60d7c33786d701e61b2439684510206212442f88af03321c5413188828207005c353869108aa114c1af866f0df6034c1d5872d0d621adc33b84c721ea224a012c0170e8e16a4012889e81eb1b4434291e0805700ac44d40f3881210144ce40db90fe0cdc45140d3803e223a03fc6750b5a1ac2014c7490fa5009622a8451004a167a00fc0170ea602b200bc01700fe007c2f780290057085c079401f8056043405685511e9a1144086802b015a15442a6853b01ea114c25e801701b6034c1c48385076e06c47f9801f014e309445a40f5815a14ec2a685510056005c086847f08a20f9c30180291ea6036e80090072022052477b407f81b602b42a6802b002e043423f860700fe1d5c1f381031ff501fe056854d005601fc3a588ab06fa21ea06dc0db0aa202b206dc01707660d7c03f810d08aa11442258445072a0e4c07a832300f21a5434585a70bb207e2069c47f0566180a015c07f10f622ac00b807f0316043445180d3066a106443f8b7f0056222c1f581c280570a445d24017802e01fc43d88a3066a21fc0c580d30832221c455810d08fe007c1f2888b01b60a441e780a703e22d741904017802e074c03f810d005608440f9887b1156228c453888703ea089443782090f660f940ec84171115089603f887b115612644248851107e21fc1d7873b0b8e227c4438359115616a4086845508a60f9444582250bde15e43219115195d08961d282e107a60a4443b8b6d1105084600b85a903a601fc43d88ab1146229c4438da729da096442484c710be08ac3574017815a084403f818b002e007c1418081077a154408684450832034a108c10d1ff2228c10881d3114d084603f85bd10f50826455888707f221ca0fcc07f002e007c040828283a701fc0fc82090d0e005c00f808103a617442c4420983f2139c2e887ce83f307e4015c07f0056005c111847f0c06043410480291f25082603f81ac83f301fc0c58755015906b643d888703f2226a014c4e51155009623f8017004a007c014845116ba2d5c311418b90f6228c19c888e81e7115411440db85220f5a061d3251b5e2f2203fc0ad046e08cc086847f08aa00ac00b8453003e11442a8854d0a8e0ec403f847b0baa175c30187570d4a109c06183c124e204ec0a082750d1203ec0f886eb198e1c64337836f0d32089406d8291041210846c184b28187228c4558237046603cc1d880ad0a9a114403f847b0b5217542eb80c3031607cc1b9820f092219ec056872d035a26ac4d8897121324d3c1d341ad874606b41f88980835b19ec056872d0d620fc44288979103a42620c5c103041e)) (q (ReplayFast.packedGroup 6 0x114223cc6df112d00960128117109d069e072922f08f2069a453cc2112f5228e21e935e913f0b6c94080950086061244dc2af2191183e3078e2a912f1b841a5488f82e2223a26dc63109b5224e02b80851236272477a92390b3e0c7c91f916b0472035a447c19b188629da358c39b0d61222e12785690076520a443c0b125ea49cc49240cd81620332442c041288202020a7c19f029d0a9e71c82ef1cc102ce1b48173018d004e059801285370a6c153488380ce258465647418caa198c2bf874086630cc4915487fa1e248c487b90eb268d1f062e687c085930bb41788fe2819b18ec2b482c9049e03343d487ab0fe220a497984c90b850c562f38315123d21ee05893d28dd71bac9334261896e09823a6c74d0c4d21de08b88739e9e34cc0878e9490df043c08b8e9a90cf32d46ce48659c3a055c706485f99aa065466943458c760d12416c1570df620b242bc399097e019a42ac391071e01a41d0485199ee35540888d16909f044c740484d80c64f94a36940f1959212e1c3832483ff093c2b481fe8b1f49b42c746778cee2a1a26bc96109ae03aa3bdc77b230121269a983cb0f3f1e7c3fd484782d22b3226bc4d701c506d60da93f4908b40dc2b48f9a84030804a75483f9782182241cc19b23724934a1247238eb61c8c36d834a87fb44a41fe47c1864229d2272c2f509ca07d236bc6d72295186617a921510721862198d3d7294107660ec834a865f1f041978b9506610cbe54f832f14e920f62f082d30c0d1bae88686c189ba1baa1ebd45f07ad17de15f85f6844b056436041ef844a07ba413c635285119e60aa81c4822b19e408a48238546208a40dc3611035087e875821e84d3120413440dd871e03723f5c60b1685119601184648bd351d42f44115822a1faa411c63514311d0602289a28c9b00cc32644358e8210d206ec39901b920861578a4686630cc453741b787e606da40fc6570cc61c2222ac1890f9d097e2ed808308a901e60208399070e097c9bf807923512076245901490371b84406c49b0cdd189e17c8626843f44d487b821e9007200c7248f5b03223bfa401c5391c3a0654706473d8e7a200c39f87411585200e550873b154513d627a8be68fff16e47fc432b8f822f34195833514e91fe655e8ac10e5e2afa3f4c8fd11da133c45847e7953e2a3c1ef8abe866f223443e833711411f76444888507ca22a2284ca9f0a122afa39cc217082119c633887dd0e821ce456247dd957a1cdc560473d957e2af439e8a9e8faf16e40ba433386662dcc59f832f16b50cce3eb833306622ce23ebcb3506722d621ebc3d70ffe2e9238fc42902190fb61e58bf287c31c7c1f683e126850fb653c83ed151119c654f8aa10e6a2a922dcc6710207040c2de85b91565189e5ae831d0c4d10469d6841107be0fc453c47d3916223f426688f08f7f05e43e7442588521094313417982f21efc6f3417982f2058479047cf96ca2d845b183df16bd1efe0b28d96883b2b2459584cf16610bde17b8d8102ee379a1eec41d178a0f745f483e117e91ed660293f0869f0c2c1a7441d88561fe45e2434fa54610741a747b38ea61d345fd92b08ec701344a6428b854a0a2a3b0c3cb17451d7e087804d2a091d5e2ed859722f11d561eb87ff07a11d4616a92988e9710bc1a0474988524b2a38fca5b14ba0f6452f4717833605b4a12414f829e001c05047159442029a386c2df25991bfe1558a468dcf05640c886e68df71e8c3d08797216622da376c19103363b7a373c90d0f4220b236ec09f0a2e0bac38892a28d8b1b141cf46d38ac2119a354c1110d511b3e216942686070c0c16783528d8f0f2c36346c9861610dc1a946c7854a05941ff875f0fbd0a7e0f282ab06d200ec14f40cd80760da416494d9019908c611882768d8b00fca52435d88620d72360c191145a437a14cc299121a000c8f746b986ca0d7c1c8838325dd15d62258a348a73066c29c42b583360ad43c041ef8aea07ba35bc16d2391041e08384c288ab15ac22a46b5802a4f521a0c34124751abea0386ae8d630e641c3805b01760d62357c69d09f21a6632c85848d1f1c7c38c8552817302e427c468b8da21d1c384468990f2228419c888c8cff1894497831c83b30df40ec87088cf702440e881848cef48cc8e3432d865a16f4548467597f6501c30987268ce3294452685b714a5193e347864786fa1c22321c49b017519066038dbe8c3f0c743124613872643e4497460f98f238ca2fbc6ef22a517d651390ec8be70b4c92a401380264d222b6c5df0ad91796608830113dd174e186821324011726058829886831e0c17683408b77016c19243058b1a0c122d7d3d505aa005411441cfa1be06440e743238b1a0c8a1d4c03b00aa0ea22d6d281002a0b6c11445ab83ca00ec05883cb270a0da43ce87b121b207ec1988284801b00ec006459f807a16560c280908533015414c459382ae064486f83cb145916260c883cb02ae052a2c3c17f00864f54693457185aa178485f8a8c8adf094c5e7436d86da4a822b6c4f70695049e5c6903480b3007402c8127043915ae27b85e5069508460b8842d0fad07be2ed8211262e07ba2b2d3ff224a06b22aed43f1b11155e9cf8914844b176c98b82248a6710b41ae452b8ed653aa293cea524f63c12286c42d08623ffa284c733158113b601d83a889d7) (q (ReplayFast.packedGroup 6 0x29fa295cdf90222281a21dc43b016a050c2958f970aae41cc37186d5058a24e22abc1b9016a04ec81385691a7a21bc503452b837202d409d8941028602d44a78557207e06e44ac82a10a5601344608fc709da3c022abc90b1a8a045c01a8556921718b42b4890b19e2044458c494f82860b3493f802f129e40fc4accd43022e255e16289fa929f253c6a281170aad253e2b482c514c1250605a8d1d1db649ec74346e39aa63abc7eb88b31e2914ae68388eb1a5910ee9b9843b08da3f04812902720260a747cb443b807a43a415090fb26e611b421d852b1f3a3f1c80c90d1207d14ae29586e311d63c0a371d19b1f2a253c74c452b9f92466c7df443b85ea182c3718f871d223b8c7df93af022202c429587f280f3370400a843b1ace36fc29780791b8621dc6c4407980f233323f5c52f0e5336f49498dc287030e045d38db880f311dc03c45e9a73229da03cc0791acd02860cd894080f311b44ac80410c16099c23684770bd20b64297835706a209fc2a390f30e520bac03c87eb014235a46b78c1f1ae11fae6e68ddb183e378203cc2d904ce0d441ab841906521a6c61a8c3300f24ffc19340a188be02846e888a71bad028602a93af0ff61e14050819b1bda18cc35687ea8bd3359c23b949f08da37144ab8dbc8877005421d85e891d7055c47549418322363a2f4cd671b7e33346d68035022e250448a443b8bd211dc4a98d6683ff093c31a82bb03fe000421d495992b236f24a9c95912a507fe12782f10c6a0aec0ff49599b6e4f646e245e98bd2359a4aac2cf27fe178422894070e0603cc96194008bd311dc4a985e912aa0b3c9ff85e108a21c0c07982eb216e1dfc3ec93af1b8917a64ac8dc5028636b46e3858d08ae182c2b485e9155d0a7631682af053925666e289579b6620ec6e34955802a254c02a8dad0a5e36cc6e182ab1569254e2368dbc8d8b01348d38117006a093490542fd83d20b2ca17949105fe0bf43624201858a08020a3c02b2145027e1e58147013d25468d381172a1901de03b877e917b4ebc45e9288802b24947ac8015124a254481084771a7e20ac74e846b0a7a40548e5902c92a33704492c0150a9211ac6ce892512a23872443c8871ea9254623b8f5721f63d3473b877b1a1924966ce852f08ee2492443ce77110e3d6a492cf551eae02d473b8f5b23963432336c2f105ea36c21d4cff71d263bbc99988871fe105766de91cb1b850326058815d019248cc49240158cda3d6433683a91b8240bc415847b002a391c69f8ff51446240c59782a122023a2a1d4c66d205e2544236866d07524054336895327b2391a4a9c66d1fe90ea6415846d106a4dcc97d83a91d52394c7d38fd1129e41521d4c82b075125466e0866d8a9236744a889551c4634544a98e231a2a01347b78e7f0cda460458b8f5092ab25446ce8955256e02d470e82a11e9a288c68649558cda38747a68d0d120639da4a9d2b7016a3d448d38b2f0efa3e743dc82d105663d124a8cf5d1b3a11b44a88f4d1eaa4f6470e4951a1f620d49b992fb116303bc4a8477b809a1dec8d341ff88760cfc00481ff0f8d229e3199222802b11b47ac8551002a40ba2e1c835246a0b6c2b881dd00e70d5c4538352802b20d474e8f991c8e408469f90350076094c089804d0c661ab403985c30ed240c43dc928105b60054458494f8ad224aa336c835129e0b6c33680950a1618242b389519cee3874799892b1e75253e2a388351ec639dc6868f571eba38747998f5f0c661ab402680330226170a425c0410ebb44340f482d310950ea641a93731d3a391c77e8f9907523f0a2e1c2530ad201cc3ae85c2929b3d5c8bf8dbe92973e24a288edc929338cca288e0c868310cc1a049479f7e453477c494585d644342e649439f823fcc8a68efa928306446c4493f874a3f0249ecf9f20623a8c257949d06e20da45f5493ba2223ffa0ffc7ab03fd0806088820092730b3453049379fa6513494687c4926b407402a8e4e92674cac715448f872a123a14fc29f29b2032a498c191254d24ae49581f4925b3e9c3db8fd092574a540fc49299c1e1ab470a47b7849e1eda493c6fb2701160e2c1922d23c91ede0f282a30f6d248ea2587149207095448142a7854e0bc41768fea9243248408b81131d052486759810f1ee5247e723891d9f8640b41458efc92270f2c5df490b822e282a483d4d903f5212e36084dd10964862481c03311ed23fe15b8f3291f70ca4a87827914a123ce15b93c091df0e8c0f482d104d123ae1e58259832228ac3be825924910a36215835284b300240038258828f1df43cb87b9051a051a36fc6df1a2634140c88ce28487090c68881571a05239e0b08cfe91c71c042284657869613c425886570d2647fa46dc10f140d235e18492dc91a308247b646d3a9ca3ae21f3c06310b61c5408286d307e50a0e041856d08fe0a0c1f348cf82fe025a465cd2729ca33fa463c369022227f2462cb01161e0f6458448c19cee3a4445b8e6891770de434a85d89173043c08b8e88916f055c0c892491ae61df245acefd09da3a72459c36723f2326a458cefd0452326c7e148af874a200a455c191249e49e244bc03500663a1a43bc15724e91e26129878890e73e5c24e8fc0801b00343f9485f8a7244aa3c4c0b102ba0da43c4484f90ee21cc0898e748dbf14e442f44518bc2) (ReplayFast.packedGroup 6 0x3761c380dc8497092c0b987650106054c6c780850336358a02cc00f00b110060bb84008b570a942d54969917a3f0a4b3d02f27b240524b2d03f27b2406a4afcb811b8d25766e28dbd1b6618d41914959806223de12a88f692970df4382494985d61d8a402c19f0ced160e2f093ff059e160a2b2c26f0aca314435ec26f1b39139604393ff0bc20d341fa84a684df1594272826f12921af42458f99057211dc69f8551049a26dc81a46bd84de36b423b894a8c33205440293ce84df1af430c86bd04de122c4a8d02f27b2253e236901484df36b42368dc50c6a15441374619929e122c30c8d3e929f36b44a5cb2f199909be6e28dbd1b96093c9d7858d04dd252627285650d79186601888c689cb1594272848b0a7a18644a3d02d08d640549978efc8c3314f430c49418d9a4fda49cc48b0ff1186624587f90aa23e64263860b205e40b481a86330d5a1c4c30c89391f851fe624690308c8f228439186470ff124e69ff82cf21d61b3461149319d6e3564494c11311b113966d688c10a7a24c4494846b0aa2370c66684c70c16372c6e286330d5a1c4c12984e50d9a308c87b8bbc89cb0b3c2728db2925324c44944937a31a372a498c53d08ee11b46e28dc30aa2372c3898dbd275e12dc289426f8d5a09ba495c46b1b8924a649285511b9633348c68dbc924b14f46e144d389a61ab46e548c1898e01e4455c4891b8d159645585490aca230446fcf33165e3d32460c8c1115515962a484c709f624941948bb91182318c799849d1e7612342b28f5e918311dc46048ab898e13ec492854911563d7446f8031118e3d3246fc8471e66233c7a688afa7b211b47aa48ab9eba131c27d89251156237c0188f33093a094c79d88af179d237e7ae88df121711b468648df898e13ec49288ab1e663d549d787f30f7248544aa8f3a919f34c46a182b905e2093c31a87b71a4e4a9c1d28d41033e33fa463d50f11ed23062a48d0c816700e405948ab898e13ec4928847891a3d7a41dcf8710763e522c3c01500f21b8c2c345c9885a0adc19d4587887200142e48f970dfe0bc495b82a10b0e09348d387830f9610b419d46ff816a3fca2e4c1b9027611ac2978407035e27dc74d810f02d234046a585c91aa11b8e00a807908721b8c37f8847006a045c41488ab016a3bba455c11703222452423c4390dc61bfc423858785e24adc1508cff032210b426a93d10b0e18c46a24847816a34c237fc0b51a3a045c37f46e3837204ec3714829806a0134126920c8dff3e340cc8eda8dc706e429781af0dc6045c376c80313ed1b8e678811113ee066c0c88d048c5716fc37689f68b7f045c0888cea8b130444423443988ee001203bc1b9032228cc4c18a6e800b001403b8e4b00ee20d471d8cc70c6a252203bc439106a01dc2df8d53200a469c3be87971e2a4ee42c48eaf119e3f5a2dfcd431ff2045c7808199885a06440ab819880ef20d421c80771a7a3fcc8d3825505e218d4216862a80ef20d403b923702a205fc2df895119fe33c40c8842d0222066203bc83500ee4adc15082d10c161734362863512a233fc8a68d268d8b3bbc4758fb880ef20d403b85bf8b7e3a4a03bc2f10c6a254467f80771a8916fe698852ba4f63bba21cc8350126331c23684391ff240fc31884db126d10e621c863505e24f644a3443984023fec8cd8ff08403182c2e6419997fe4a3a03bc2bf032253fa002c19900ee392c722800504f238ac71d824f21f606e409d89f9022e044466840059c9600f49c790fb08da0a847158e3b1c86208c0029335178638ca002c58d049e18d42df88290f5624cc00240778332080403b8f9d0872354c802804d049a237c01a91a720e61df43bf87b90a6e22b40368fd7021e0b5495b8eae88733fe43628d4280ef01dc21c8f971fe6093c3db8d3d1f82013401a91a705aa1dfc95b853710de01b221ccf971fe607fc813407784f210e429586e3049e01dc3db81b91a4e161c1d2813b19e23504088819b035e2b72371cd31022e00d448a81911ddd10e6295843903fe01dc6a244398a56050c13c8d311ff6094c21c452b9f1a347403bc1172a1e01dc8d34201833200f4100938f08da2f0c150852b1f3a3fe4371877d219a4a3c0c88f0c8dc71ee44568fc68a5714ac37182f10c6a4f6412787b7254e064477246e39fe24ebc3f987b903ea3ee2295cf8d0c6a4f644a5420183324e3c23690fb054208042959073200a136c826452b9f2e3fcc17881ff0c6a413c216930c840308047fc903f09b64062100c6e304020bc40ff8635049e4f6429542018dc608043f993af1fe108067fd87ab0ed615a41008e928dc73e349ec8f948adf31649d7452b92623c3a21dc19b14ee49349ef41998c16066497d82db256e10ec29780950a8e15c4366850b0c12487c8758e2b1c8a06e409d852b1c9615bc7098e15125218cc8c7456f9bf222cc719443ba5f606e416d92b70276182c297809521d2151c0d7857102a200bc366850b0c12159c90f90eb08761bfc20386e30ade34f237fc6ff022e540c5088a0f141a22ac3978f288dff1bfc673892b19f51bfe0c8855719da1bfc679455782220da456f443b9f2e347408b950311563b7a0ccc43b1c8a392c0cc8e2b02864cd40dc80b50276337408b825315d24e0c4998afe8a57231c668419980d648e487d8199266a050c499852b1556)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99c1a883572966123c20c8c63027a46a21d4c02f121600bc7aa809d011202642b282c7221a0bac076c0ed275d0cc62978f5a858f02740178846851b343423b8f5c81bf123404ec3a9106a0b1c1d482db01be0cc405a8095112e054408b804d24861d9c3b690b313d60274175828d03990ea606f833106f3045c04c84c700f252546c44331858e037c0178099098e00541988835016a13ec26384af00d604ec16d8f331cee044c2508af506f20aac79d43799cee3ccc9ff84510d1a0de437b4331805e3672163c0df00d600bc26382c7106a02d409d8331004a0ea427d84d3a93a12bc50143a98132131c37190308663122406f88fb022e00bc263806b058e02d409d8835009a02643718f9911363f0c16689568647044c56942c78132230214ec32707360b1c9bf426588320994a59896a81bf026430584c7053a20d403c8323199a037c4554323853a20d4198802f199a30bc6ce8c311b8a11b46de92931b860bf46d983230c66134a17ec26705f90a7619880b5053a11dc666429d81320cc405a8565053a33346e283a91b6611b46de8323252618cc6e184d38a76372a1d4c0b51b8a02642b283a908da0b3c9ff84511b7a1a349d794010fe60f1c3cb93911b110ea605a88aa8663131c1d484d3106a333423b802f106a13ec6ce8d77022211b4603833089a7026441a8078875300bc263829d09f60ea421bc13b095e343467884a126890ea6017809907524bec23693732472054423b88b1086e134c7518e9105ea25c2269c4d30912406a269c4891f9240fc14f8322886f3e7c41d8f9c875313ec04c8565180e35dc088846d08ee0cc66de8dc5275e4a4c3fb8dc30fea14ec269429d8132131c03c86e31a7e4bec2369373202a3f0c7cc9031053a031623b902e805f0314245802e829f350c6a488a71a8100be4ba80990c160cc40a783a9012610dc017841f1b6e469c6d9877f0fb24d4c6de82a5144624aa20fc047010e178416991d3221a07a4375841f0d8215dc2be8325043a0e6c1c3823d0436206c1a5402f818a02644ba83a901260cc427d860b098e301c257802f064219b4538402f875225d416985e10132024c0a783310c161d740178db711ee30cc302443792ea0ea4049892487531b5c3058331013225d40dc86bd0ae20c84415814f00d616ec21b846b04f20ea22ddc0c50dae06e404c86bd105613ec26384af0c160cc44ba85710642053c29e80cf0b760bd42a88fff0e261bc45ee841517b51b5e0dc80990d7a20ac06284fb098e12bc305833112ea15c4190853d1fee0bc49d48e9e8b773a3c4028ee087530bc44b6414f92ea053c0498ccd029e25d404983a901320cc4305846d08ee16ec4ae8db68753053c29e8dc3199a031427d84c7013212bc6038975066214f4305884b064219b44ad85510e46372c3898bdc829f1b5c1d48331013225d40dc86bd0ae220ac4658d27029e3472465cd1b19de3494a728cfc87530cc404c897503721af42b8882b08da0ea421bc0c5086e232c0a7c8ad21b21e0c3de879b05e203144a08e690796053a4a0c8ad0f7a1f84a7284010aa23c1a465cf951db62ecc74343a98a7a0ea236bc9750372026435e853d0dae182c198809903721af429e882b018a13ec26384af06423a7c2e693a88daf0b549c78d40866325d429e860b098e0cc441a82d910c6154410f86cd1b8637144538dca866325d419880c50a7a06e404c860b0d7a20ac16d85c30ae211aca0b94d309f6131c257804d04de10dc36b8e99265e39a236bc4a1100a3b6c1b482ab178d10de7df8e9117663b8a137ce9f1f363f142768efe80b70b64133937b25560d4421e843712d609bc193805b2331170e97d85c2866325d429e8099066220d466689791b850cc64ba81b901321af441592fb0ae233c44658d1c84df474c9ff86d7107903160dc8099098e0054044826f12ea14f430580c512ee25044a283310a9234fc867877f0fb24d4c23590148663131c29e89750372026400a808904de03144bb8941066225647fa43318c1602644ba81b9011209bc4a289830062261447b854b20860cc478049858c1602644ba81b904de25142a58fff06623bba4c1c60b013225d40dc808904de25142a58d49066233fa4a0c2d90a92218c3058551205e250481a49599a7e256481740c5837202642638015011209bc4ba853d0c1625dc4bc80c50b7602644c18549123d16ee2f082d323a644340f4923d083e16ec8b449838a923fd2062c477098e026429e897503720054044826f12ee25e42368981057a0bc404480c526123be49ec8f00930311b41d449798c1611b402082d9253e099c23b92ab04fe4dec1a886cd087a10dc4b59199230e321c64b8c1f194525ae13382d9008209944b5921892ef14f42a4902c92eb14f40dc8099098e25e44ba8089105600544bb897d9a8a40e475188051e0525ee15f8a2291f7026426388fa92f325dc4ba8099098e06e40448015105614f423690391d463c0c5d9901a92eb25d49ca8977891225d64ba8549206125d60dc8099098e123400a49719d32466c750496daa1e29123a8c5e10ea125ae11c832691f7122400a434d869a25aa1f3c08507cd224e03588fa89cb4bec4494177a55e1392065c17701952146012885090ff010443f484f80d6213a217c16128a51006217840092d70b4ca08429b86520a6a3b2c48122f1) (ReplayFast.packedGroup 6 0x11bc748412d80f2131c04c812d000a11dc037809704ca0a34088819919fd0a366788ea308da136c74c412d84ca0bc404b806f00b200bc3058099025a04440ffc28d08da07fc23b8966851b044430581ff1a7d09fe69f80011a8104b604b812c84cb01e40378059098e02646988ffb087201645a74079851a14bc04c84c704fe01e413282b50222059c21d81991dfd0ad61468097056a14bc74f42b584ca0264263827f091e01e2146c26504fe01bc69f847712a1099613f80591fea099404c84c704fe01e402c80971d26044433c8eee84ff025c02c802f0c16026417f82f104fe04440ff427f812e2fba0ffc4c709f612842578a7103fe280a000c4a102d60444a82800102222b1a0ffd4c1064a0e541c2813c812f01bc2638099056609fc0ff8097000a254469f4097812e09fc14682b305e201bc02c802f0c16026427d825b056a4e3c16a83210a7610b49ed42b599fe10b493b428d8566025c13f806f00b200bc146837883ff09fc044809700de131c04c82b508ee07fc69f437981320de49c7923905aa05fc48f4379a1f634fa15ac2b305e201bc23b842d0f8633fa146c2f10c160264146938f05aa0c8440181af14650a364478d4084ff0acc13f828d06f2259c29782b3051a107c9ec90cd056a40da20fc2b304fe0de404c84c700f2123c80b437988da0acc04b827f051a0264263807900de01643058d3f1a86233c31a8d1d083e1f02146c099098e09fc03c8097056601bc02c860b051a107c23b8378891f066c53b878113d61b3a1bccd2708d61adc69d428d88ee025c04c84c704fe01e4159806f1a7e11ac14683a51a7635040b6809a84ff016413f83790916254a1bcc47704fd0b4604385e126b509fe0378bf083ff28243714097856601bc1bc80971a8a48e40a8817f1e0640c40c88926812f0de415982f100de18c424481ff012e4e3c91c82d102fe3f0c8a68efc812f18c41788d3f02fe455404b87c5251a349a0ffc48906f20224159806f04fe3e6469f81ff01890de6159806f098e0de42478d4508ee11b44b2448f8132123403c437989124e52193c17f24710ace02c806f1a6211dc7fc82b31ddd0bfe02c837a856715bc2368ff080df016401784c7013201bc17f80151e9a469c3be876b056639dc5438ecc85670c9c01782ff00b23d348d3877d0f72182c04c83790566107c79d4379805e0bfc02c88de864f00bc17f806f0132131c04e801485ff045c1bc82ff234e1dec3c089eb064e123c91b82110b760664734448f8aca0bfa193c2ff234e1e0c3e58117091d0bfe1bc806f00b2131c04c82ff1fea1b8c19380590a563a4a1bcc06f06f116ee0bf81991df915968d3878113d6045c414806f04fe08447cc448f85e20664a7c8f02879b53e4818438193d60842193c17f256e025c15086c485ff016408b94951ddd0b2e2358dbc84ff131c04c84fb0dc502762448f5e80df01640178099011200c404e856503e63d3462e8c61057a23dc037886729e1027604e80590062045ca8188d905e209962978ff682ef3e542358f9c81bf1dcc15e9368813b00bc6288059022e122c46c82f11fe90166132817701be027402c827f1a4e0ac414ec8eb19fd09fe54a910e82ef027402c811702ee0bd446c417782ee016404e827f022e00c4a81852f1f8909fe0bb89cf013905de04e8177091a0a720bbc059022e027406f88d905d6443449c40ed8af617ca06fc09d00b2037c07694e3006209fa06fc0ed02ee037c14ec059022e0274018802f013224540c88803074a3c0a13fd3690eea14dc921417782ee027406f93c504cf178416793ff0c0e08a4346921a82ef0164076809d053a099c06f8c1d02ee09fa14ec117191e525462a427f822e40c4a4a8f0284cf05b493a426580d603b404c860b08da037c13284770082099c1658db908da09fc14e903f0bc2474c96782f284cb048c17f8477207d048e194869b04ce0b64091835104ca0d5a17fd01b117a3f2214ec4c705963aec020838104ce0cb41e640ed853a03b404e8c19013a122c062429d813a016414e82ff08ee0a3217fc29d01da3e7404e80590a5e3f1c1939036858f4a248559214853b0a74163809d05fe182c1d288e3059e1b3423b8d491a820ea638982c314d10bfe04e8477221d0b1e4aa809d01da4bfa14ec0ed1f3a11dc68e414f82ce496a076c14f01da02742368c18829f03b404e8059029e11b4146cd1d1a4e495c0c88cfe829f0a3407685a90c16131c2f082cf11c60e942368a810d9a053a076c28d053a0b1c04e85a90bc20b3c9ff84510d1a03cc17580ed10390b1e163896920290b1e245809c853b0a3414e85a90a5e0b1c04e805905fe405c7df83278336495a17fc059252622f47e2429d851a16a414e82c78bc20b3c9ff84510d1a500407982ff240e06b214ecf87117a3e52146c09d221e11b404e828d01be4f12146c52f00b2037c144d01b252640e202cc09d00b2022404c8565005e0b1c54a8f3b23be0bd43be87b905620a2202cc28d013a022404c8565005e182c16382d900b1048e023826706a20d5ca598419053901661948bb918c6343413382fd06a20d5c247841900b20c9c442812326fd0a3604e828d058e022404c8565005e16ec79d802f05ea0ea22ddd10d05d60ea64948e76851b00bc14682c70752027404480990aca0b64017860b098e34341948bb90082)) (q (ReplayFast.packedGroup 6 0x60404c81af037908762ed81ed22864a8c3118b850b3608742c243eb8bb60fe21d8c0010302176c26392cd0c060ec400c80fd0d26441c9938240876300042ed82f30c0601e490f804908a20f5c2a3834b09e21d942b08463005a02ec1c4839508921042125c1ed0c4d01e629780790002176c98b84c7013206bc0c0846d0a8e112c286824b069613c43b2857507f213fc30183b10b8a0d841c883830cfa04f45cc841d07d62e6a2bac4f30bb615bc28086028adf15bc5fd424b91d2092c484456f8e4e1d941c990f880f30004263832908ee11b42a3869b0a5e0604549856f022201e22b7c5db262e131c03c816913ea21c4a7486572699159660d837681b700bc06d42b5a1661d6436e418fa05a3a740d9811103360ad44a74001805e00040c78273005e40ca2abc09906423c142e680768a630ca404c8321085a342469782ed00ed063e297818f000214ae0178099035e0a7429341c5805e07146bf45278652151c21685748a3305ac0a98f1e89a7131c257848f15a5124650f848f894240ca243c09908df06bc14e89f6838b00bc0df81111b2a07146f5429d8322066c79341bf82ce054c6ca4001831e0ca40df82b3031e000414e81bf0a7611bc29780830ad61c2c216811700d6131c21f8a0101b24d548af841088df063c0df842d028e179c446837305350a760df818f06520a74159c53b08950a76159846f037e00040c7853b085a43ec385829d154511be0df818f065214ec225842d000248e40bf870b098e11b49c78aa30a7611dc041856b153e11bc2f388ef07a608d45528a8315361cc42f8906288df2a7c1ea82e1151221fc550873d187e10442db821715350ace0df818f065214ec297829f885a112c14d41478652051a14ecb8d1a910a6e0c38d83143906fe0c7842d037e063c04c81af100601ac19484c7146a45b415941bf837e0a6c6a0819b037e0a6c0c7882d19fd0a6e0c7809908ee0a6c0a181af08da0a74422880314710a760cd9293147618ec80c41bf837e351414dc18f08da0bfc14f41bf8002063c0df829b11de11bc154829c88df33ec17fc19110590a6e91c817f198e122448e41bf831e0a6c15f81bf05fe2e041d1850305810bfe24682fe837f063c14d8001008e131c0df8d2708de061c28183a288df02640d78ccd0c2233fa0dfc32901320a0417682e514b221f444187fd063a28c49aa841913f606fc52f443989161ca214dc18f08ee02640d7848d01420a6a1a0c569172d0b5e78d92931e150b0604c81af1006284c394815519fe3be490e8efe853f3c949498f0e8537371431d8a3a84ff280454c84cb152d072e51d8a2f067228d20dac36506be537c075414785ca0a6c52f40ad85524ef2000c0011d46185c2978001031e3a7c0cd80ad19e2045c8dc878113d610b40e540ad88da01e2000c0ad0222131c2578001027614642438d3e800302b426384af0002063c19484770a76112ca5f8147094210b454b4147a2ea40d2000c0ad028e40c40009038828f02b40c7814704fe04440da902d02d6128414f41b582d249d20a3c0ad031e0b0408884c7095e48e423681471406128480a92932059051e26384af29d206d481684a1028d06d60888001036a4052160cb81015b14bc0568099098e04ec08881af0dd902b608882c10a5e02b4088903905ae066c15a846d203506d62638099033612dc51b81b5140902b608880ad058348e423681510a5e026440182b5202e071477c40ad815a11c42978438815b063c237846d015a13bc1d183290582015429894bf091a36cc1a08dca88df11b421cc0ad252632ca1bcc2a91115051e194842d028e2a5a14fc42d0dea269a132c02f1ff9063e0c7852f053e09946988ff710ee3bba132c18f0a5e0a7c0c78265247205fc4c04265853e09946db429f831e00bc14f8379087202d421dc5271a8d10e60178099106a4dcc87d846d126a3e84752841f9e0a13b47e54379853e09941bbc02f1b910bfe6678cc9116e332a14fc18f053e43ec0c7829f106a14bc17f937308da0ddc77c90171f7e3e54410901a86ef0154949826e85ff063c14f852f0a8e20d426380990276200c0d7862b056635246788d450dde10c4088855715ca2b841d983768567045c4fb429f831e099414f846d0fd50a7e1328dc7031e0994666804d022e14bc6e19503006a36b463c8db3116e36220c9c569055e192a0c7c18f1fea063c110406f898e01ba0c7c26505660a7c6e08835016a4dcc2369239271e3e6474e8fc3202a0544150903106d211dc0c781f90f521ebc3f887e125ea52140c9902c853f0acc1328489098e371c41a80b526e6527425793591f3e3a8c7e4847706d2044481f829f127a2c541db8bea856b493c86e42b3856640c415984c7056a02d409d885109a50ad615982651b8d0ace13284891a7e370405a849085130f4c3114265891a24e4132846d0a5e0a22132c265032212346008d44851b0ac4a784265891a3c0a03cce9f25263a62037c111109e33ba02cc4c71242044467c402f805e01e403780591a1a11dc4578f5c83ff3b3404980991e763d542c08f3303ca1b1c3748f630a76200a096c48b1b39016603c8059005e3d3204bc42d00ed01e6263809900f20224096809709f6024c3714097805e01bc04b8079025a0acc132811105e20164305809903fd0996678846d271e3a6416e82d51d0e) (q (ReplayFast.packedGroup 6 0x8e405c802c80df176c041834b0d3a01bca8e82dd291215f434592cc84cb11ac2638001003e028487d85530bb6020c1a5804301262f0c35786030e8e1be45ae862301721194231802c8143131c0508553013206bc00085db04ca140c1a5880310e90996132802905810b5e01484c708f509962358099035e000400f84c701420994225850d100628d2132c5530bb6099430190b50e06142c28391af07f109962a98099035e0994281850b0746494c96683d700321f74120c695252209041c48669097e4c9a132c5db04ca06f414dc2f908921e4c1d9890e84cb154c2ed834b07f213cc3b292cd08a21d541a7859b04821a5420840a1813206bc2a380a11b06061c50940298002176c2638029010611dc02e834b012611b4037853b0a3a2fec10dd51d103e180a037c5db01060d2c34e86af0aa61a04a8e4059894a4a8a014c47700020164037853b08da061c6c180290566143414d4029898e2a4c2ed80290c0647045fd94c50a420f4c0dfc8ed11e2132447e41b58bb6147c292834b117e4a8a037c4c70002016404c81af1b06061c2a9801f08ee176c23684c7007e06d498b806f0322234c1a5869d2a3a1c6438e84f90172125491780eb05e6460c10d860280df362424582d680b314bc00085db013206bc02c81bf00de140c28583a3259a315c301406f800202640d7805908da176c03781910a8e15d4225850d12120d2a0e2c3a30cfd06fe04c81af037e06440ab8a12837f11b4037ceff25263be202cc5db08ee151c236821d0dfa142c1fc80790961007e00f806f00b200bc0c78ea5005e123c35492eb1abd063e0178f0480b314bc02c40c18a6234e202cc01f00de00bc02c84c70276121a037c06f030a030400092fb003e0994297801f0a5503060c0806f803e00bc263806f247204ec0c780c10a323a92060c0c11d49063e017801f00de48e402c84c702760264297846e80df131c00f806f0a5e12bc0d9802f09223a92060c11109a501be00f8099035e00bc14e81c5142606fc2514023947628fc39d8a3c803f00042ed802301060d2c0c784ef030a131c00085db0046020c1a5818f09de12bc04c92390276007c29d806f246a176c04183f50ad60d2c27784c7013214749518b5d0c46452c2cb847f0c4e0c742868395098209fa037c4c7246a14ec91c813b246e176c04183f50ad60d2c98b86030af2129c90f82b30a1a0e0c06086c3189e14743da401f898e48e409d9235246e176c041834b09de12bc2b582790a7601bc28e8623048611fc313850d227e007a121c68d14d501be91c9235246e09e4263813b0bb6020c1a584ef0c06487c159850d003f01bc0608243132e007c08b825515cd063e0008023031e092e0c281f18bb6020c281834a831f131c0118001031e092c2a984c701320004011818f08ee04ec12584af035e176c041834b04b607c420d84f9092e0a245648b2d09962caa144c099100507c60008023031e131c23b813b0496096c0f8424b8bb6020c1a585470eca0fe42ed85c70c05063e1258185098e092c2578099035e00042ed802301060d2c91b9239246a1abc09d82790c060df427c897304b61d3c0c7424b8002176c01180830696140c26380010046017409d85db01060fe42ed8547246a143404c85af01060d2c279824b246e1d9430185590b0a15bc34983b080df09e4263813b15a22ce408885bf19ea01ba02ec5db01060d2c28192388047008c0c180010bb6131c04c805d0a76103c1f5841d119a22444b781bd0b960a2220ec5db0ba2180a1f5c0010046060c0d983eb00b900a640f951d0a4a14841e981bd00521f4a207c001098e017429d8a93004606cc0c183eb8bb60fac438834a87d7131c257851b2699017601184c700ba154a08dc11b0695063e20e8443081d0176263818f0276017404c81af004612bc0d981830e9e10e202ec05d0002176c301818f098e04ec01181b3030607c604c81af098e12bc238418f831e017604c81af0046131c25781b3030600042ed805d03e20fac179c5db0d3a11b43a3951c83e302640d781b30306131c09d80a10e9e1072050c191033602842458f1a82b70d4c1ab830b04b9017604c81af0046131c0d981830002176c966860305e613c410c883d0aee082c0ad834b00ba11ec441867f08c600b424d84f901761b6c1ca81f12545056e04c81af0366060c0ad405d869611b45fd86130e3213e424d802d2646017430f42f38bb6180c1798451243e1abc1eb834b09ff239448083e511c111c62e88439900610720c7c02308e210e40c744f1813206bc01181b3030600042ed86af07d70d2c0adc80311a503f62b7860280f32fec30992ca804714bc00085db013206bc0c08547004611ac03c844b037a0d2c1fc87650c06166498240798002176c03c81810a8e008c2358099035e475402480fd0dfa1c0c1f5815b0963434c0de834f83da0d24951415b80021bf430085db0baa171c1a7815a87d74c5c1a5885526021d9207ec0790002176c01191d50092131c0c0854708d602640d786030af20fac07e84b10cca171c0de81ed0c450fae2ed9317069621548924023898e000403c81810a8e02640d7813b0bb6008c225850d291a06f41a5876509fe0ec6230827e804701e4011948c843b176c17986750c05008e000854707621bf438183eb0022008c27881ed25460d2410e90d289e3) (ReplayFast.packedGroup 6 0x8f4549825f12e612bc2ed847b10ae099486982d30cfe11840c48e63269909962ed809922960df43688a950312398c313816f2069097e16c90b50d92452c965837d0312398c48288f911fa1cd481a423d8bb64b3430191c1107a15ec2be85770432085c1058233045e11ea119c18907ae398c27f422f869605ec37086db045b062473186270f9d04ce00185db08ee11b40998197903e54745e592ca8267000c00085db262e0a5c23684c708ee21fc3018bfb0c26043400c81330312398c066844702dd05ee98b834b110619fc231802d07422032038d23102f5000e000853d032e000c000882b00e225f42368f0320724cbc80d419780e2023c81840cda1023c84997905680e312240cb800300021544415822d011e033423b846b1a7e3e6402688971cb209347e180710bce1d9c90b9014819b1c2c1948143019a09e41138b53024e2ed2066c001105648e40a8846d1f323a748179015019a3bf2116c003045a23540478ff4845b000400181970a92020c0d385510a7a251c000882b045e11b4116422f8e1608bc7ef8ee9265e3f42117c143206a1bbc5a984c51df908b67e18d3f009a22d47cc41ff8f6a40d20cbc4890002000c0cb8cc7008a26fc29e891c837b11dc69f41a7a8be08cc1a54197905601144df84c7095e154438588351276033c554418f8cb24df207bcc212309007e2b48253055e303a001c01f00064f14047c549000100a62a88dca803f371c001c0010a922e02000c02f00023d84000800318c6317c07b808f003e3d74141846b0051007e000801f1a1a000c07b808f11de3ccc01a88d51e9a093423f82d5259a1a342f385a902332524079401f803e00047ac800301ee246c09640db813a3d62001c001098e023c0418f3b01ee176c1a581191a1a036c7a680031eba4dc472c8f32800734341768c5f18c6095472c8f33246e52240a884f51d9a3d6c54280030ec5046607b801f00023d6479d808f271e11b497d82a11e9a0bb40ff40f780023d7c00f8b8881b7020c2ed834b06520b6c06d8bb921a64b342bc85730baa171c12f83570ea61d9206dc0830bb60d2c41a82db250211ec86992cd001e090c2338623125e1d1c20940c19a32044c742408f811e0004096408f803e00047ac4023894239da00fc02f00023d84297801f00023d6c7ae846b00463b32034c46b1ea9007e00f90fb011e01a400080b98132200c73b89171e99023e034801f0002026441a80b5011e02860f89234811f131c035813b035e16a40a180ef100639dc0898ae280d30004686801f247205fc0a880011d9a242c443401f8a5e000400f80299d9a00047ad8023a65e3d5200fc46b00023d74014801f0002008c6868f5b00623b3429c885f179e1df4129879710ce3ccc0a58a950b0100a62978001013211b47ad8803239e3d52011c001108d007e6ce80018052000400f818f005e351c81981172929007e00f90fb00450006014800100464bec017938f05aa3ff42168556804700a4011802f0a5e1592011c01f0052008c05a808e8047008c0148099035e0ddc06d8503005e18447824023804600a4235802f053a3c1480e903b21ba4f5ca1f40238046028400f8001005202640d7847f016a0264190802f053a01a2050c029005e0a7404c81af098e036c2a3904910ea28ec05087231481028639a8731147a205c51f408f805e3c1417f8ffc804700a400f8001098e0284011847b005e02d4021808305a24d6c06085fd009a045c047815124a240ea050c02f00520a7404c81af0002008c97d938f05aa0c84034c5cd1465008e0178029053a02640d78001098e036c2a390eb209221d42058022805301a4000853b0a5e00a42ed801f098e026405080b90106010c05a834b0ad60fd41e993110566143428d92a316ba03dc23f8603063a453c9aa827e81ef176c98b84a717f502e600085db00d2007c01480f70c0614bc0c380b90a3a188c28d84f70142131c23d85cb023102e62ed84c701720d2a07bc00100d2176c07b81970a3a171c31141978002069c30085db069603dc2d485ef005e17542e385d110f2188c44e88a1114a214c43e8335075e1e4434f822d0c8a065c444840d1085069e00085db0696000407b841d0bb617542e388790c46227445088a510a622a41d787910d3e08b40cb8499045e222207bc2d7014301a4000853b0a5e00a42ed801f098e02640508083016a0d2c2b583d30566143428d92a316ba188c2cb80f708fe180c18e914f26aa0ec207bc4c715264a8c175850d22964b343da82dd22ee3ffca62844f044e543c3e18d0a814301a4000853b0bb6131c05084f70a3614743118597152603dc301811980d214ec297914f023103de00080690a76131c2ed80a10a3a188c2cb8a930a3614bc07b8119830e360c9a640a180d2000429780290bb6007c263925308d602843018187017314ec29785db262e02e2050c0690a5e061c0009253014201a429d84c70a5e00a42ed9317003e02e68ab80110d72008446480eb034e4d5487181bc81430004034853b0052007c96680a1023245dc2258688814314ec2638011004214bc2ed9317238253140c386b90536069c0de40698002028400f8029098e026487d826500de4dc487d85530bb6020c1a580b500862f0c11e85c70b321584301841b0e8e02e4951802d063a0e54034423d8c46189433f868f047a)))) (q (q (ReplayFast.packedGroup 6 0xb443864065898e000400180cd00b2076c0e881dd003215442a4857d00ca18048a5868b06fa0cdc3388ffe80cb000c0008059152a0f5c0ee8739259900662a88549065203d4242847b00ca501ca6286af2296494c96680210032004412080e880cb176c98b857d0aee0b648e0868b06ae056c3119097016e01940844059800600042a88549019a176c263805905f2077c07880670c062da48ab80e680cf176c17c931700ce501ca6281ed16ba188c2ac815c81e3176c07890d30c060d240fb92a281e303d423d81df0aa215240338175280e07b202cc0030bb6026400080cd00b2180c86984c7031215442a480f103c210943a492a316ba35ac18e91d322ae071407340f18006176c04c8001019a016430184c70312154409480f104f204849658427065e09e43ff4121898e000400180cd031204a407881d50132016400085510ce209e47ff85b903963cb40cf908881e3000c26380cd000204a423d85db0132016430190d3031215442a4804712e6215c5d5816f2206118c009915701d603c41b7868a81e3011c075801700f307fc0df4067808e15f461c8217259a452c87a921106f9016626381890aa215242ed931700f211ec03381e1084a0164a0394c501e22d74311859b02b901662ed84250aa21524023857d1872085c10692cd259601640db4067898e01e423d81890aa215242ed81210256019ca0394c502f21c9c49786af0b36494c2c2802100222cf20bcc5db262e4a8c311859b04861614966865b06220b7a033c4c700f211ec0c485510a92176c98b804703d615f4a0981c30f9a474c34592cd22ee085c10584d700ce33a4390817b10c23ffc0bc88588387152402394130bb64c5c09581210aa2131c9518b5d0c460c4423089190386452c1be81ff21ea06fa0ffc67102f1070e96687b5042e1efa03cc5510a92176c263846d02522fec309807903c203c4086886102f243d43f441898aa215242ed80f508f606240f081c30c0642d40e2890f0c9e039a0e2d13f11ba230c1be41c381ea11ec2a8817501e21d248e0940683130ca424285db262e048409594930c4a0d4c1aa859d05b24bda0bac329090a15442a485db262e4a8c5ae8623061633a42cd815d21ea1a4ca62866f12e647020aec36d0976039a07ac5510a9211b40cb40cd800214f400180f5019a04ce2ed85cb0ba22d5449787450c0503360008003019a08f407a813302ba13ec0c4415d898e176c23584fb095e05740f682f90cca043425e8e63037d0576263815c82df1d940e2415d88ee176c0dc815d02ea05bc3014175a5961d240ba416f8bb6171c3b2892f06964b2c43082f682bb176c23584af02ba166431093050b9e0d541998603019e4b2c5bc8b7116fa2dec201843482bb1f343b2892f06964b2c48088e507be23a2099c00301ea11dc2ed846b019a13ec5aa858b0266180c372816f1cbe35dc0ae8ccc82df122c27d8c071b7a13f440592fc826703d400185c716a903d600185db019a13ec11e80f50266180c0b792cb072624bc40f85a282df000c066823d01ea176c27d821b0267176c33a8bfb0c2601e441e810d259a085c11940f5800608f42638a930bb603d4236813302de180c96581f715fa109c2dc832f1ff105be099800308da03d411e80cd02de4b3496581f715fa109c195837a82df000c07a84c7019a13ec04c816f05be1abc1d1416f8c02176c0f5857d042e082c1698219046608ba099c0cd09f6062411e8133019a13ec4b98003043a4a8c07a84c7152605bc20c9509088e0e2425f87d7038505be001821d21a6176c3118b5d2546000423680f5098e02640ff804904f20b7c043828f048e000c11e84c7152605bc06641ff898e0b4c0ff421d8006176c0998623048608f42638a93019a122c26384fb095e30cc6038aa71b9507fe3fe831d02eb0e541c2813f03c104ce00185db0c464a8c23680f5047a131c54980cd09f612bc04c92cd0c0604cc02482df243e021c148828f048e06240e1817505ee1ab40ff8e5f180d07fe5f68bf707ca30320e1c4c709f612bc9a641338bb6180c9668b5d2546085c1698919045903d6001823d098e2a4c06684fb000211b407a81330da21c9c36482d901ed04ce0008003019a13ec11e84c7152603d42ed92a30c46118409990d3068e06240b7c4c709f612bc2dc8175269904ce23084c7152612bc8a581891cc606fc1be40f588da176c966860323821144a03921f01ee1d541a787270f6a0bdc22a40cd811e000c2ed81c308d6033423b8ff50266405402a92170ece37047cc94db183103360e1823d011e000c2ed8001019a180c6cc823d0006176c0e1846b011e033430190d301ea4a8c1a4825e819b000c2ed846b0b8e17445aa8625125e043496592cd0312398c066834902dd070e11e8133011e000c2638a9303fe070c13c902f044e3fd481a86ad0c7e2eea0e1c1ff047a04cc04780030bb611b433a90d30c06207c16f951d07461f3496584270eca53bc0e141ff800608f42638a930266023c2ed8001032e11b481780f703fe4b2c95186230486434c1a385b883ff176c9668603280e0d3c39381fe832f176c0cb821c847b15440004133811e000c2ed80010aa204cc11e846b23aa15ec86982d31fea40547e182ed23c61dfc3ec92f51262378a12fca830ce2415a07ac0f50d6508f604780990002000c2a88133098e) (ReplayFast.packedGroup 6 0x4094904b1e123f3c0c88159013d04a60338001025204cc0c88159044a1beca1883cb0a763f72099c0670257000477d412980023c442c98fd48173007c05a80670002062c77881590171048603380011eae007c03380c301a643ec000853b11ea00048108efb08fa40aa08ec45921b9030e033800101863d5c03380012046046e0cd882d1df503de00090690dce3c5a037c47700dd030e061806700023fca07ac0011b7d036e07a883081a700040338dbe81870004033801f016a36fa033c4690186019c064c47508e6523440e40c38a9e019c23a80c30bb611cc06d8c1901ee0324069825517f103de03380c308ea306402a85db08e6485c3b8876717f2436c2458f591f324da463c82b11f85036e23a8473291903262398067291a1aaa061c0670a824f1424680668137541c06140678a9e14d4033809b01923d6c6ce8f4d08ea3b34686933d0efa0a2c3d58f3b05aa11fc54a82290ace3ccc47f81e3006a46ca064c067019203d4050c4730141032604d80671b6e370c2a0819b1b820ad43d093808137026c033c5350192019c2a080da80cf02640d788030a9a019a07ad0fb003d03c62a08dc08193150400f80b512bd02e60c8853b0df60c1c7ff40ada6f2522204fc2ed013d028604985db01060d2c3578603023615344b9409b88e615042a68469032d01e6869914b2599007e00f800101363bec74d80790a7a49ec7ab409b8a6a007e03c800101363a6c811801f215a3bea00fc0010136408c74d8079003e36fc00c8f5701421d7c810409b8a9e026c056848b0a823a72056c09b0a82314403c8c1d0062542a04dc079003e026c74f8e771aee46e40cd80ad0f023a4c4f5854127023a7204dc079003e150407880ad01363d6c7ac8f4d0a9a04a408e8a4e813701e400f80ad0bb6020c1a58033009a043c04d875f01ea05ac05c90170a9a1d5c81e903726ca09546bc87a48173073c77f409b8066542c8164079813614f400080b91df63a6c69e8f5700f2053c0644079800202e469e809b00f236fa05cc5350137000405c8d3d013636fc07b81098a920f2207bc0011eae3a6c77d81cf019311b4809409b8002408c00f92fb247211b400c8ff302a2404c04d8f568173153c05c847508d234ea05cc01f0bb6015423a8a831a823434388938b248d02860008099003e101c0d7806b027602842a3844b0172043c2868ae0817300044688ecc814302840008ddb0412362a056c5db05b620d423984690a9a19d486940798a5e167a00fc01f1d46000481380c90a9e3d7c0368535207101b6019950a803f01b400f80010a6a3a6a036c01f0a7a0324000806d1eae49ec77d406d8a6a007e00f9313003e000474d854f003e3a7c0848ea10192013403580991cee46e40cd877f0a6e01b474982550c7602b474881af00f23a84743827902860d02036c83521b63a1a00fc01f0242153c00fc0c90066000407b848d01920424019804d003e02e47fb8f5b206e043c12a806d0ece42cc9248efe81730324084801f01920424019950b01723d72094cecd019a3c1a00fc033009a04a46e18f5b206e20d446a810f1f36007c7e2412980661504a858b888213000408484731d3504260848473024300042a4883082130324019800108e603de7ab950b204503d67a6875f1fed03c66e18d9d0ebe3702066c10f033646e49269476819303246a281250002150469e40c9800203c424680c901ea00040668541129903d600084751fe620c40dc8001013214bc203808e8193000406480f188ea409a064c001019203342a485411ead03260648001019b11d441840c98002151c2a0847720563a6ca7a90250c7220d436a85f91f2d023e0d781b90a4d019e225806680f3179c6f991510e824742033c50d14690196000848d204e15049e24059833650c2017c16908410086000848d204d00462448d44800734f4000c059091600bc001805909f600046e4882b1d4a123c01081130022024c44b853d20760324782402180b2122c000806510560082032c003005e01640328d470916000c0178ea50022000c017809908da008448d8935083e3e82032c0590022024c245802080b3000c017808f2065008600183768023000c0179045011e12248194003800600040088019803215242a8853d0106019200cc5db01060d2c29e85510eca152404986030b8e1aba008c0110006000426385db0a7a15440998a808023000429e801908d6019c0788003000215242a8807900b200840668011098e455c0ed80e9227e1b440ee801908d6176c12f4079898e033400c8059000215242a880f108d6455c00880210002131c07580e50d222d9ca74868b00f103c600c80030bb6180c96682a1000215442a480590022021c01080cd098e171c5aa8625125e0bac39390f501e207744308f071f9a09d481e40f18bb6180c2bd80eb245e5022033c48b1b12370c9978dbc80b3000400180590a921544032c5db03b1016600c80030bb6180c1a580010aa2171c3b24019800214f406680030bb6000426385490aa201640ed81dd0032434c301897322ae046c010801101d2019453685b90d123fe2032c0190006176c000854900b2180c2a889730236434c0ee830301ea42d41eb80f725964a8c1a385b90ce230fc4444019800201640ee81d103b6033400185510a92176c263801900ca501c33a86af2296)) (q (ReplayFast.packedGroup 6 0x53c2398035118d047688691d3107a137437c915e82331beca1840f580163722032c00b00ca007c6e44065801600046df85350016370c010c06501ea46e43c088130a9a008207ac54f00163672032c00b00b711d466640218016066c0104037801603d2010d2f91b95002e005805b0a6a0474032800b00b600041d280211a52340447382b1079614f412c8d0e804300843be87730016016c000853d006e367c146403780ca002c02d83a500023f02010c00b00b601941d2802123be14f40008ee724f23cfa010c01f0016016c245852f2065002e23a80ed00420a04305800b00020264246902708da048c80982c71f2d008623b803700160ca434d800119163f0417e848d04ce409a005c0210016150429a8c1c804303b40008ff30232002c000802120463d5c0ae84772049057600082f10c6a05747cb834d1285057600087b709163f041d290208233002c000853d2045002e00084751fe6122c00084752042002c2a48f56801711d400580ed803e0572005c475004229dc3be87b90f2e0bc423a8001057a03b4143800b28e63bea076c00108ea29dc3be877303360af408c82f101da18d4a7f411982da00e2076cf97204a09b47e040398072387a064ce8d1d7a2eb4755405b80b603b4064848b1dfe3bf42a28ecd196a20e42a18f068207040c862405b81da046402d817509164cf43fc878110261234a508547208d05d60768119267a1df43cb87730916067c064854f0a8236947ac814b01e651641e38f9923a63f0a08cc0c90a9e03b408c877121660a24895411982c200c424680f3011640e47cd82b1152a3f12079c2c302c253c2076c1a50193000c010805b019200040768ff301e6218c7cb40f3800203b47f9849d1f82047416182cf2046182c471902b0d9a4fe2076c001006201348d382f10efa1e0c3b987cb01da3e5c41482b9049a022c9dd833b091618dc0e090212056152c7ab40eda34e1df43dc800101da3f041fb8efa8193000402d80c91f2e013408c8a9501e504660008547079103260009025006212741298fc10bc228947f993ff059e11443468118806f00dc0008e9a80b7016c00f80c920763c1499e877d0ee612340b0904529e2178415082c30c0e302c7d040c980b6007c81d8fcb1e0a4cf40cf877d0f2e10ba02dc01f1a8d00de0cb805b006e05d4a8580c9000505d606480011a7a007c000811d004240a4811893f00b60bd40ba40c988da03220d2c5411831016e02d80011eae065e23480c8829f007c7b040c98192016c000814f1ead06260008f56829f032402d854118a103260648189003e053c78241898192062423a811d00aa00042a081970a5e408a0cbc001271a53ca0c4c0c9029e33fc064818924fa0004245902108e640ba0c4c0c924fa00dc000950b0a5e40dc239902282f70b0c7d140c980020324809405980b2493492341798c5e462a0bac10f11b105bea308ac108561054973873c82b7000481340d3803e41d202dc05b000215242a780d28267007c7fe410382062e44196405b826611cc234805b00d64e6a099c0010266007c81441338c16016c00081330bc2056c81289031fe614f42a8854908a24ffc8158a810d1a18cc323415b8266016c0ad80ed00023fcc5978f9682b7182c000853d10c60b3c22893ff20463e5c2ea8351255647a41d4902a8267016c000813308d6056c431887282b700047e08ff3202605cc8e4413380b6013429e855101e700047e09025204640ac17a86332739016e00080990266056c23a801f02de11dc2369013204a4ebc3f987fb0f721e148668ff301e63f0490a8f970a92016a079c53d000211d400f85e10b064ffc16784510d1a03cc8f48551204640ac8098c1f204905be0ad801f08ea0576000902882b700042a78d3c826700042469027091a11d46a240d3891a034a094c79f26a504861e581a7159d046e16a81850d6a09a2084c063034a4b4c42d869d075a2eda06dc00120ce46e47b540ad8bde2f8c37a906c813f066c9c491b880cf0afc1a2401f8002019c00f809f105636fc1e48549013f019c000811b013e14bc1e4409f80ce000404f80db023611ac8128efb1eae176c6458c89003e36fc0848083016a43ec69e92530ad60fd47f982b304aa01e43aa80ad085a3f0413c87608237019c000811b1b7e0f2403380011eae046c6df902303363bec0aa890d0df61dc406d80670002027c2368d3d025253c208dc0670002408c7ab801f016a046c7f940db8002019c81394f500ce000406d9026821311b404f40c38002354468086e71a9d02e6a878d53049e347a04fc0b9013e019c00081088173027c0008067003e20ac6df409f80ce000404f80c30172404c03380011eae01540338001204e3bec0c8848b249240843be83a50f2e10bc7e040c380ce00047ab80b9013e019c06181210002019c04c840721ba1e044f5902720463bec0aa829902530a84a57871720550486033811d80020f22069c48b20d1030e00090128173123404fc1210186019c00f800101a6020c05a90fb0ad6027c7b88f6518ce31a47a78ecd0bb60d2c1fa8079015a3cfc79a91e305da0f2c15281e50b21027e06180d3010615ac033801f21f6048400080b9013e0e8c0948079023a413a03cc5e727260b5498b8078823b000478b853b0322047483c4129a0d232a465582d500f31c6c03c409f80ce) (q (ReplayFast.packedGroup 6 0x3c407b91b90f061f2c07a807700aa002c00081190315042e08580f101ee015474e812380ee00d4a85411d80aa3fd2085c11d01e203dc8dc8781102603d40328055016a3bcca50810a823b03c407b91b90f061f2c07a807702330bc40a740f781ea03dc03b805508e611a429a907d175a414a07bc0550002408207ac055206503c602a800101e203d400f854f20d503d602a801f1ef903c604c80550016005423980550132002c00a854f08d23d9c29a8f771ef218542a68f7e813f01dc02a809f02b6007c078900f21060bc407a8d5d234e1e0c3e5814f0a9e3dea07ac47502b503c62a0815a813f01dc0f980550016000404c809f20d2007c2c39076813f14d42a7903908ea351403280b51ebe01dc01a950b1d4501de03b80650126027a064c055001602640028014813f019402a80010132032404f9069209e4efc7b8801f20ee11ac002409f80ca20d47fd8065198e007c07880550a8235747f09083009a0a9404f854d210903c6064800108da11d482740c98192019441a801f1ff64f6482240c9a07e11cc0ad40c380aa002c07840af803e03d204fc6370e9501de02a8f99003e01ce2a080550016000404c8fa90b0e3eba02ac065018602d441a80731d0e12240398065018620d403b8055013e1d7c29a8f9a813f20d468e92fb1f3d01ce03b85350912027c0399038813f01cc03280c3016a015404f875f09123a8a04fc0770a9a027c07b8d48813f01540cd8073018602bc03292f9101e1ee42448d45271e4dcc15093c880e7019406180af00ee007c97d853505b611a408c80730c0e18242a6875b272e032404f8d3b1a86307c6a4409f80ca030c05a80af00aa1d7c04f87131d4d032602a81b900ca030c97d82db00e602d49a88609023220d411d868700ee007c29a854d0c0e1d6c23480af023a03240878a0f141a2844397903c80e7046403b8065018620d400f8055037213ec04c807302da4ffa08ec07700ca030c29a92fb1a8101ce16d92fb106a01cc09183510776308408e4123a966106408ec54d0891030e061811988e601da061c0c3015e048c1788055023201dc00f809902ba43343c1877f0f9620dc3ec813302ea11d40c48635233e209c695811d2796348a0c4c133023240da0bac133024602bc02a82f1023205d484484330f863c8a0bac123015e4f640aec0770a6a057408c807708d241620aec0770a9a04cc05781230c6a0bc402a811902ba469c12a87830f960d0c219903c82bb04cc06180af02460bc402a811900ee007c032809908d206e46a6905d123610cc225832114dd030e0618489026602bc09182f100aa046484584330f863c92099c53500ed04ae4a5837d2991048e03b85351fee046602a80af111e048c7dc806502324e3c150807700aa066c05782f50a9a3ffc97c880f10321ee43c2886a82330464698412380aa0194095848902462f0c0218d310ebe3a4a095c06512360882091cd37023301540b880771072042e2a68ffe815f02bc032801f0216351c97d82728217042c05e805500d6007c21d410b803e019405780b51d4902be09980770a9a007c7828055015e007c82440f788ea01da061c54d00ed02e62f78329037213ec385844b0a1a458a057c1590322046203bc07701d9025e000801f201101de27d8065025601540dc8077016a00042cf8d3d10de525203bc055025606440ac860b024606e403280010132122404b8077200e34cc026927924ca4974131877d1d2a02bc1e388090f2e010ca5d8fbb0bc20b54101819d0c0e0c94372838526aa2374074849f09f901de095805503220564091806500024a3c3be8797237a03dc37381992976042c03b8c7118de3a247c58fab05aa08a423f828306d501de02a842d00020194091812b03224a3c07b87830f960bc404b860b09f602642e48077017209341908c2b185a0a0c06140f7812e1224000815d1aa9025e09580550322056437d848909f600040ba9431012e41e407b853b20dd025e02a812b02ea0194178860b0132246c190809682eb01949c782a100aa04ac2448191024600047c7900709aa246c7dd4165a7060dc41d9835682bb469c3c187cb05e20154091800109123eb40a7c24d0b91048e0008efb00ca20d40008ff309120004813814f00aa048c0c8928f0efa1e5c9c883c70002474c7e0414f80aa048c0c8928f0efa1e5c1e593908247019400f883500aa020c000809920123c64373907102460b742b6834d07aa0c847ed82a505da244a091c001003e122483b40d389ee1b641a540558002048c7ab80d300aa12240918001204e01944158001012611ac29e857102563f0417a800102ca053c7448fab1b6a3e920a7c165000207d43de879b1d364cfc81140d3829e048c000902480ab053c091800101a6007c032882b0912048c00090771d66024c23585711f5e41447ed805509da3c620a7c489029e048c076414f824600040a790270c1616a40918065000202640ae80930b8615c47e08ff30b1a000431a8a151f2d05760918188829f053c2d4815d0c6a048c03280012026024c2368f97017223cc69e415d8c1616a40918065000202647f985c31ead053e0ad81238a9e12247af84691eaa05740918f4d08e6053c03284fb106a3ccc7ae919f0fe61ee40fa8f3b27fe11440b6d4070a9a452a0aec4751a19048e091822b00c9048e79984751a1a) (ReplayFast.packedGroup 6 0x66a04cc2dd05aa0a8404c846d0026015423b842d0332030c04f82091f39030e17788ad21ce1f1405d863522b1026616e81750026182c16a832103fa0914127824d0186032423582ef03160cbc225802b0a76153406d84c3013212dc53941fd83fa0b5410041fd8c160b5419082dd148a2ccc537842d00a906ee0fe81ba800b1224002821d8a82007a002c01f01120054002846b0a5e00e401b821b836e052402642198912000a106c0af1056056a105c03504221e9c32841bb855606ea104c6350609080e25484ab218107f608787af0f621e343b794eb000e07f20ffc7ef27e507de0d3944e8003000449941f58002183a0f6c00110c907ae000886c83c700048b841e18002383a0edc0011c21073e0008e3e8397000466d41c5800230ea0e1c0011bfd06fe0008e00837b00046f841b7800238320d2c0011c11067e0008e0a833b0004669419b8002381a0ccc0011c65065e0008e36832300046fd418b8002337a0c4c0011c5105d60008e2a82db0004713415d8002335a0adc0011be905360008e1a826f00046b34133800237e2091c0011bf904760008e2082330004728410b8002393a080c00119b903de0008e3081e3000471c40ed80023862071c0011bed036e0008ce281a3000472d40cd80023342064c00119b103160008e348187000467240bb8002392a057c0011c2d027e0008e2c813300046704097800238ba047c0011881021e1fe814c80ef18dc275407380e62bdc5ea84cf17a101ce0398af5099a2f4a039c4cb09922be2036cbaf2271019600d800f01c5016e054830d258e4e9495c80ab1c82157c1aa926304e2168a02cc001091a393202ac0011c3901360008e488073000472240378002390a010c0011c99004e0008e3a8007000c7fa80011a7e0294723400b896e144c90940039a7e002c001801f00ae021400980410bde0ca43058ef529ae00841fd944b063e02041cd838706b200dc0688091198100de042805729ae3bd41cd838706b21ac433286690936138a010c013198e3302009c5ef0652004c01b9447004100de23b902f00ae004c2f783290c163bd4a6b831f047e11b40a1892d0b1a2d4c557401388ee40bc00985ef02862d4c530401380262e02010c001091a35b2009c0011c8e00f40438057074217bc30589cd1dea3e641478569049e0fcc016847508da08d46479015062604048109475149a16341e083c30b41002e69f8003037a40c4005801f00ae0084194860b1dea0feca6b944b063e08fc2368013006e298c817858d125900de194860b006e0b7a009cef504720e3c1cd805729ae27340428041110a00b45328039069617f40094039910a126c00980bb09ea45a4a3d400b8bc2007c01c91d3010a002a01cc01f004240bc48d8f991dea0bac127833f0f8e1dcc6e08da5007100de91c891b00ae273477a81d12896139438a40218c6a031200fc0011c8d002e4e691c50695000e69f82bd05424e3c6e04001800211cc010800b00aa34fc005801f00aa40cc0018055001640ba001c00312f601da010c4750001000e001800b8a820002001c01f00aa40cc02a800b1b8200040108055006e000c23a8d58806f042c026802100ee0154001900b106a02d47d88eb7058a226c08783691fbe0b3464940038a6a000602a8001204203b401b80c908ee03b402c809900aa002c00a82f100ee18c40019399234d01660008ff30132015400580ed01e200da010c01f000201b481480590042016c95b82a11056026429c806d00ca0154005808f0029016e0368059004220ac02d80650a1e01dc00f8055000241ac7b580db0c621342036c01f00aa1504819806500b6469c3c187cb00ee0bc42a08059004220ac2f78055079a3d62010c021006d0196032806d00430084057406d80ca150402c80b50239019601b80010dfe016202dc05900aa002c000805b00ca062c01b817f016a48e469940658186016c02c80b500ca05fc91c8d3080cb030c02c80b5023a016e02c805b006e01dc00f8055000220ac032923908da05fc825906b09b63daa032c00300b7002c02d8059105614e402a80f700b20194415817f256e48e4150808f1a19019600f805520660c9c6a3405980b2151c036405980ca0164039806500aa002c0008099002a027c7f940738a8201b2032c09700da019400f883500e5025e036854100da07cc02a800b0132161c07640598232019400f8099012e48e423681511ec23ff449a80592091025e08c8097003e3d847fe8d47019a412208cc54900db01b4085c10b00aa153c7ac410b803e0154005800101320054835406d80aa0004036902100aa03de23a8d3e81eb0b14379406d80da025a047c42d011d03c641a8586813f01dc31882f10bd1025e02a8e9d0002150474d408f80ee0bc4a7d407781ea06e4078809f00ca01dc0f980550016000404c90fb003e15042a3852f0b0e3acc838907b02d2066c41c8d5725f6023c04b40f581e2015404c807703e6002c07a80f10a82007c07b809f00ca00042b88fda81ef03c404f8065000203dc00f8f73026e40242978f19051641c207bc54101e103d62a0858681e303c402a8d3f08ea03c404f806500ee015400580010132353c97d891b003e400c19082c91faa41ac456801521b206e4216878314de29dc225853b20cd03c600f80f100aa000407b810b01ea048c75640f58216))))) (q (q (q (ReplayFast.packedGroup 6 0x4044e18d2700ee021469f84891a8a2204698811d0aa20c6c6a4810d25460bac08d411d823a34ec0088d470202270c6938d3f091235144408d31054a01dc6a08d0d02e233fc1bf83cb02921f7c69e83ff02a504760088d470202270c6938d3f09123514440811d1a62343403b8d410f2a33fa08ec10125a60bac0088d47091235144408d310aa2352408dc6c719fd01de03b8d450a5e049203bc0111a8e040404283cf1a7e22046988cff138614f429d81b51a4e352405582eb0d8d00460808085023a34c40ad800302ba33340088cff00ee35142b687511a4e0bbc363853b1a9101de0ad82188023056c00180111a820574666811d1a62024c68e85710236154403b8d2682bb056c245800280ef01dc6a4415b8a92046a08ec11b020204746a2854900062fc40a6d235250207448d5411d8a92086208dcd0d020233fc08d8ccd02aa0474001852f0a8e15046a08d491a7a1c4ca2e880f102a20443cb88370fb2108c00392131a76018c969885b0e2a0bac082861b2125048e0d5941c823b2fc408dccff1a1a046c001814d1a82047469880b519e2048c2aa81538a9a35220a6ccff1a1a046c001853b0a6a35240918043016a34c42448d451786349c17786c6824710dc69e411d99fe343408d800302b204746a4854d1a7a048c678813b095e1284088818515a5048e0218489285a35145e18d26823b065431b87130c324be208dc52f0a8e43ec6a08d490aaa33c207bc043016a511202ec72503560172078c5350a9e11cc07b832901e219ac333865b071e0e341c1854108ea1534234827d09ce1c9c22685a32a3a176c382857f0f6a117c65f40f781e219ac1c78c7d038a0c3496980f708e6168a07bcc7d01e207141868667071a18a42a6872681e315341c686670e5632842a78c5f0a8203c464e8c7d0d363234613870f106a02d46358c4708e611a40878c950fca3212078c54d0a9e0e341c18329089a03b6273867081c712240104005800a008206dc00101a3122c09b40cda77e4cea064c48d1b6d03161c385f4818716cc2de8c02815f176c3d940a3a896028c38a4097884e043200cc5db07b602a43b283f90031023e49190ec810f14f444f40838c6a224a037d2c10e56017621380aa80773d6c7ae8f631eaa307c7b04019a60a180a00ac5f500be06c418f80aa8003005404185db069601bc05e801906e615b429e818502361d5491b923503c6000408e8ecd01da07ac057814d0b562daa000c06f0002005400c853d017a020c2ed8373030a0d2c08d9237246a01740b48369007606740e580c9016210b415b83cb010d00ee0378001002a006429e80bd0106176c1b981850696046c91b923500ba0da401d808f033e069412681ba811f01bc0b48001002a006429e80bd0106176c1b981850696046c91b923500ba0d9c3c3878b215e1e948d083cb01ee065c10885350189017605e808302ba066c0c4816d021e054c216812122ce07da00cc00100de02f400c81b90186017491b9235243e023c0ae819b012e06240878532811f06e40d780bd02d20da4592808f161a1b7a047c1b922ce04ec5b0854d0a19017600c81b9018600542ed800100de02f4869847f29120b6c04f805d0276023c0dc81af02d20da42c484071649030e00a806f017a092a047c16d0336025c3ca818880bb005404185db0c06176c2a683f903b1006600a801900a9000600a938f05ba01bc05e891b25f6176c02e8475011e00642a9809f0e9a01540008a7b085a004a000c0bd0001027e2ed82dd09b2487c301408f80ba01bc05e80798a7a167a037c08f002a020c2ed834b00de0dcc2b6853d038604740ed80b500f2073c216819707ae0f2c1598a8880df023c03781bf21f60342047c06f009a023c29e8054811f005429a809f26e211dc23580c3011e05d4080820b006d023e19480150a7a176c98b81e1011e0a0c1eb82b322c2031204fc09f018704cc05a8012813f005429e80830ada13ec2ed834b065206dc05d807907ae0acc0cc842d07962fcc31f853b0231005600a810a80df0054085850f018606e409981ed00de040406680a109f6027c95b40cd816a004c28781b900de040440181b70bb6020c1a5803921f61e549b68199006e2a5423f846b0d5d030e099882b00a901be02e806e813f06e416a83d70a1e06bc05a809f033e03dc0e78195079607c4593409f85aa027c0bf81970f2a076a04fc1b905aa0f5c16e850f035e02d404f90fb03b5027e216806b037206545948b2716660f2c591824d02d901be23a846d00dd005600a85ad002a48d40a892fb016a20d4305809f0a7a153c2e1846b018605d40db94e50331030e066815b01c606f40df812303220aac424409f802a4bec080809f002a02d441a82db02ca4bec00081750332015408782ab15e604ec2348473006e1f9405d409f802a02d40994015802a4e3c080809f002a4eaa04fc571002a4e3c049809f0b5209e400982550c160c842e68199018605d204fc093002600549c7860b013e15c4239832101b5027e2b8809e81b709e4a8782a701e23e74061c2a3173d027e30583210126004c00a938f026617340cc817500720a8c1268113173e43fc5784099879607fc64d4015802602640dc8089013e153c00a409f813206e416a82dd013e02642a8809905aa20ac0cc88ad0f7a04cc08c87e10801027e0b6820d10f6) (ReplayFast.packedGroup 6 0x17c44c4121800202940088d951b5237548ed8dde81832d34017c02f016a0304085c52f0041041e000941b0abe03ce34e815c8183000405280b526a220d407981850182151c9d28fa31db63ccc7cd8e870aaa3e82079c00100264dbc41a80b5014a004476d8f331f0e3a1c0ab810f0241030641a80b5030a150476d8f331f363e540a48f96805f004c000936f106a02d40529351018203cc2a385410a5e00bc007801d0096018c04881070a1609bc0858e69104239da085c01300024dbc0d380a50022042c087813582263d5a085d29d1df63bfc783885d1df100be0008013018203cc297936f034e151c15780a5016a4d4441a85ef002243b48cb80a705d6056c0c680db15f650d41b887bb0f5a00bc085810f06d207e446285f11609042ea1a87b9105e042c7388e7302f239ba085c8211d3d00be766802f1ced03ce00080c1016a046400790ed014e0bac0c694350f7a1e6c0798ecd1cee471c7ac40f38232003c08580f2823302d42ca410b800202d401090ed014e0bac0c694350f7a1e6c5a491c7227240b2079c0b50c2d038e87683550156017c09a40c180024dbc05a8e91000202d49b780e31e76008406080a500223f1c7718fc51f8611cc0ca86771f81038e00080c126de15042978fc708d63cec7718fc51f8205247df40c181c6000429785410a8e029400882530ad216a441a80b50bde0374a4681430182216c31c80db04f62ec2071c001014a004412985690b5202d49a8936f106a17bc06e802102863cec071810f1d21038e00085a926de029458c8ae90c5a09ec06d8b0315c605147f440db87123592062c85b000102ee80d90450c2a411a04fc00101ba4e9418680ab1cf2168c33185e327dd026e00080a507c6258c1aa408798960e7c65c8cbb03a6329a042c00100c64774910846680ff3d7c81c901b243a371a03cc0a508f501de03b8b1f15da16d458d407780ee2bac2d88aee80ef16cc2de8b1c80eb117c8214059825a3d6202ac4110bfe0f82026cdcb1b7a372460f8dc4806f11cc6df40218a6a0134010803700fd01360098001009a14f429d857100aa0614043844b034e024404a8411001e0162010c021006e11cc8104021809a00dc29e802108da11a4008813b1ed63ab483481430daa236a026c04d276d008603b8011202a40bc010807480ef00dc23a902080eb000403a9033138614ec29e805320623d6474e94bf206a3fd47e1924108660954154911680eb14f40018f5924fa3a72010c0010a7a029401080111eb23a7480a927d2065016604f80c506e10156000853d030a024404a800f0bfe029c28f815c806f00dc03c8038806f00dc29e8011022e081a01bc04d006e14f412d404d8a7a061201bc53d006d00e629e8183036600e426384af180e287a01cc53d18a2122c0008089098e14f442081831d3a04440268039139a4a6c4fa93f5298e0f0442c8ff4809b0004052924a80733a74088853d0112060c4208037898e492a011cf5900463d5a019d32501350086000853d232e02d40078594803f0b9403b800080270214000400587f2180a000c04d0a92013402a852f0002008410d80388003000401b846b01750006002810b006601342a4801f009a000409b80130a8e00dc0db8055023207b423684310022045c0e687a30ee601d407981f4802701342a3801f009a16a40108a930a5e06bc0098119100618fc3568b9c800b01343058005006d00ce0108038803f007c019805901b5007e071801e826711b40084021843a0084244821c81b743ec09b404d809a007a010c0db004100ce0268033003d013606d80e2806700cc2a48054806715040198021000204dc297813302ce013401c806d036d00ce2a0848d026e04cc297804d037200e4088816f002204ec0b48033009a06e40db81af100602c489c8ac90f3242bc285878b0f422b9406383f1038d05be91c846d036e05443f68036821b1ed4430810c800b11ac0858005009a150405d854702320346389863302dd0016002852f003d01d61589368800b034408580010009019e12a8075220a019a0bec655299105ee29d80dd061a02ac73c8525112905d6389885b25a606341758517106605e20b8c47907a105b612e835682bb02141a5415b87f20df4a654153812a142c1ee402f805e08da08dc0dd0235049629e8d9c823b11ec08dc08500c6216c291851f08ce47f4a5c40c180d6002409d80c104a63d8c9fe8ea681830304004811900d616a40f982791102046c08e909b010a154c281847b22460d2c42d84670bba1a645c1411d88f6154c28592d3068e1822060c009016601ac060411b816601ac09d825303e616a408e8acb024a050c08d8ad4824b16a487b8adb03e609e4440812515ae426c56a85b715b104962d88ad8823b3d8c0b48ea6818307cc060811b8ad2411a060c13b018102ce03580b3021e045c75a40c18b52050c50340b381823dd2004d02b04a600d40f98ea70226046c6e58f07016205ec1b4878901660024483411b82323a9c783811b1962063433b85492069046e08c8f07022605f481a8789232619da080ccc7008a20d40428469109901b60ca806c80ef0c5c18a40118022351c08089c31a4e046c2a385491a923434218807700c64e9423594d71a62112c6a18ba50c7e06a45f940778236150469e85491a1a01dc6a08d3b029233fa08dc0111a8e)) (q (ReplayFast.packedGroup 6 0x44297802f0062194440e409b800214bc01782ad037200dc052801102c653c43bc87750eee436429b89eb294e00040528011005e43b4055804b031a26d48fa81c8813300040dc80dd009a220401b80a5010f11ec08d812080ff00bc15681b90ef21dd486c8537236e0bac042404d805e12340008037005e01340319197208a11ac245903f2062151c297904701a240e202dc00722c90136026805b0a7a40e202dc00100b60294008802f011253dc03f405b806e409a026c037204e143c0268001005e02240528011013e01fa026d0452036000401780a5002248748c6804d1f0a151c20b404d80020294008918d0aa2411a01bc54f000211a401b8473014a523201bc54d08d2013429a805b0b5204dc01b90390002029405d8010810b000401780a5002243b4071804b25d1016e239805a809b11a4239854109ce013402dcbf9005d01360008881014a00440178031009a040c0008881183600ba026d0150073122c0174037891a00be01c802f0a6a000401c802f006e027c9d28473026d00e60008037232e003c18680ab013e4e9405280b50232042c2a38145291900be0008039006e0c34055818d232e012c44093a5042600bc06e8ddd186e374c931845b1bd100e60008037232e017c007830d0156220404f8213005e0e0c1c280db00b6055c297913102321e4c6ee80c1007100de0098001010a00bc05a804d0136048c043843d006e02642a887230e164dbc41a8f03029a3ecc3698fe0829b131c257949d17fa411a043c001024604ac1948485013600dc0428099009a02d401780dd014a00449e38087073a4762091c001013600dc0428099009a00bc05280110232003c87680a70e2a0634082810708ce406c9b690388137000401b84c7010a0264026936f106a02d401780a50022151c2a48025029a026c7978ec51f060d74848409b800200bc0428549016a20d49b7804d006e131c04c814d014a04ec00880250a8e026c7638f311f0a3edc4598fee8137004c00081a70e461c4c585815b0ac62c8421883e516262c1c5c390e2813302d40854085805e371c0008085006e131c06e80a501320b2c08e4099813230c40098001185e021429e8037098e14bc04d81230a7615b439285e502e24a6c06e839f212a059440f87092296506c35d41658a7a061c6c184c702ca0dd46e54165830e360c91883bf0f9d02660008457006e131c03c4085800200dc26380dd014a02142a4809902a711ec090c00100c6216c9698715000a0414849409988d636f40008037098e11ac04285470a9202940088dc3024236249a987f7102612dc28a918d1b55021601b808508d602646de8dc30002029400893530fee204c2ae8d9c8133021423585511b7a000401b80a50022370c49b8dc8810b000401b84c7014a11ec0008037098e0374031941910b64b4ca6b8005185e119c082896123ae50145c18715087a19642a893770d7e021416c816c810b004c00081050e2a07542a886690cb2037461794d7280a10f42f280a508ca1614016804901ce25cc4bf810d02d100de01b80851b86021429a8dbe810b000401b802f016a20d49b7804d010a14f42a48ebf1fce3c947da809920fd0216000804d26de20d405a8037005e0534010804d016a00dc0178084829b000405280111d7e3f9c7928fb511663e02042c10b0a8241ba026c01300024dbc41a80b5246a4a0416d810b010900de00980010a1e00dc05a883526de013491a928105b602160a6800f030a069c0b280a70a8e2bec0a9404d800200dc9b78835016a00bc822804d014e003c02580851f5a3f6478b84ed1d6102162a0854f023101360008013006e013441a80b50a1e00bc06e80a5010a153c2a6847309ce036c39185a5028609ec01d845f1d863cac2aa908c810b000405a802f106a4dbc7d68fd91e2e5394758404d805e11a48134037806e01346df4005802654448fe8005020d01362348dbc806f00dc00080a508ae1174009800101ba115c2d2850f0e460132017c02f025602120aec489206904ae46b8000810b00bc2a485ef013e0ca4242853d0a9e059c1c4838b087a021484a812b06aa02d441a810702ba0ee445d415d802600bc2a485510bde153c0b3870b087a05bc0b88410810b000404f853d014a448c23d90ed0212041c042815c82570004017854f0a92059c21e816f07160e242a885ef013e14f44008329090a505c84a8dcb02ea04ac32c8669031e17b4086815d24620f142e88b8b02f22ff20bac0130aa2153c2a4853d21ea0df45fe810d0c8248c41e285d102e904ae00980010aa2153c2a4853d09f205740be812b0bda12b4086855b17fa48c41e281798c8205d69a582e682df0004052830123ba0d54138847a82cf00042f7802f013e0ca4242853d01ba47641ce865d0cbe198427c815d0bda4dbc0b3416988be37ba04fc00106360ca424285d30a7a154404f4167800230bc06e8c31073d026e0008039185e048c94d80dd0156026c0608c3124c5030600090ed01ba0e2c1388355030e51bc032402f805e03045c0415780024e940bd414581c6173c73c40c1818214bc0178dc281c7038c00040c1800200bc0a293a50182151c6e4800102ea372a0a2c02f1b7a00040ab802f014a004402981451b3a36fc0ca845a828b11cc0a24157805e36220a2c001014a523406041378002037418691970156) (q (ReplayFast.packedGroup 6 0x24c04d80850556032c083853d0a76042c0b880c108621bc422940cb8a1e024c0428571021e201c3c380cf0aa2042c06580f3008606cc06081490131033e28784fb02e2154c378882b036e033c27e40c98192044a030c06100f103562409125030e180a054c0e302f21784080408f851e00b2017d101011e153405d80a90126331c0e590fb037e069c234853509ce00bc01c87b50b4605c47b1842d02e62a84544820f042e0bec61f408f80d644040498045198e072c87d81bf0a9a14d401c80bb011e006c03084df09d2139c09880e90f6a022c10b81711ec610b40e1404d809601e4080816903320e6c1c3804d01aa06020e5c46900d652340e241c98ab6085205ec189077e02f20e3c54d017507160c293b683872a7c55185b9153617c484641bf8a9a1c2a0b9c54d01761c2c208401f8372067c05d8a4a802b06240b989fe800b001400f4001800a005400040a3800a028c000408f800a023c000406f80de000202ec05d0001032600280c8820300142fa8000819b0014066401982020002009c00100260062069c01301a506f62c78000836b00140da41a78026069a0ddd433000106de002933283670f9c00041af8026001411841ab80261c8a0d4c00528da00020d2c005107d068e38a8000834307bc000419f800a1432015c0050055067600289988337001412b40178026005a0ccc005247d065e0028910832b004c2054191800a51f20c7c00516d1062e009840883132e1c000418780260fe20c1c01307e5060600983e882ff00141b1417d800a31f20bdc30f000105e61ed800082eb34840004173800a35f20b8c0051ffd05be00294be82db270c00040cf800a033a07dc0fb000105a6a6b800082cf0ed40004165863200020b1cca500010586a15800082b747640004157875600020a9d123000105364d78000828b004c1d3413780264d6a095ccb1000104a6969800082470dfc0004121a6ee000208ed1950001046e00983a08233004c1be40a981520002030c0610001044e0028ffa821f00147f9410b800a3d32084c0051901041e0028ff6820700147fa40f3800a3a4a071c0130695035e00980d681bb00147fe40d1800a0c7a060c0051ddd02f600284448177001422540b5800a1132056c0051ff102ae00282e4814f001417040a5800a0ba204fc00505c5026e0028fb8813300147f84097800a09da045c00504f9015e02b8000810f001413c4085800a3e32016c013005901fe055800080f7029c0004079a1da000203bc1a1000101d60028db680c7018c0004073815a2f8c83c405f800a0a7a028c00128ea35842d2404f8ad20aec5d04033800a00ca026c001000a088c92c81e70be9012e00080050732017c2fa40498002018427040398026000438f8097015500de22f8073204900be00085e301e5001601c8001000a00bc05280370a5e1524027847a800b000401b8005005e01e2002c001005e01240268881006e0294008806328324b4c42d811b009e068c8178c8d2042041c0d081d50aa2001408982d904ba087c03b402f8002013401785510a9214f42358881006e02940089021206640d4816918d202900be0008037005e01240b980bd01120294008813b0096043c0c089f4809700dc02585470a5e3d5c000804d08d6220405280111eb63d547b0918d1ec5012e00080a5009202f401b813b005e05cc044801103063dac25780230645012602580490a7a14bc01c8f58809300bc2458049009600dc7ab80010092013c025804d0bca2204052801100a23d0c79e8f491e82151c8c68f4a80a3012c0248f5b000200bc052801100960124766816105620f2c02781291ea9013e00080dd009a2204235812080930124027804b00a21524a0b82a106522ee4002802f00723694000804d0bca00dc052801120423f0c02dcefd205a212480a405180260004024804d0aa2179409581710a92013c194804b1772037401b802f23b21a9c329865d0cc21a8ca518709222613e41a5805100ea039c0e881dd00b501d60098001009a1794095817103be075402dc3dd015617f4a56405189163122024c0010652012c5dc804f000a029401b847a800b000400980dd009a17942a484650aa204ac4408037005e0224052806308d64f1c9bb92d310b604241c4843d000a07541a584670bba177c4b091d7097e00b432c80490b0a1afc0738709244e043403a404f80020ca40258bb901ba0134440803705b2218c027812111464f1a027c001009a00dc43180788097000406e804d110200dc05281b90096218c0a98001009a012c01b8863014a0374440811c8097012c027852f00723e62027c04b006e3e5c0258edb1f3600040178155014a0044018911b0f461e943cb853700b651ca025c001037203740268881006e02940258087000201342f2802f009e14bc4e7404f8002013423585e5006e00bc05280111f7e3f1490e8fc0809702642d4846b00f6012c000802f055a00dc05280111df6055403f94f08097004c000804d0bca06e40528011005e0ab40458085061205c401b858f0bde00c4194811722ca447c0258051009e0944053951b26c227fc5058a0506920d6c3508a01080a1f6c42184310c91022e00080a5002200bc0dc80310ed21dcc65a808a80f70004235802f055a029400881b900620224297809b013e1da43b9848b00f6022a04fc001014a) (ReplayFast.packedGroup 6 0xfc08d402f81e20134a6f838307220d7c1b2802f021a03a40218696805f03c4026882b0d2d008e07894df06be008c017941301ce003c0ea807a805f03c4a6f838307220d7c0268a1f005e043c0278c46809b323464484a1188d00be02b811b007a398a011c38301e20e441b2835f29be00bc09e804d188e013c011816b1919013e53e80bf140501361c1839106ca0d7ca6f802f027a286c623402f81ce03ac086803e804f0624220815a802f0124043401587060e3405a400d802a003400b846b016e0134013806d08e600bc29780bb0e1602e40cf8127154500be036855321f6022c4378a0b0c7a407c753902b239640f2013c017016e0134239846b023e151c29d8027005e40b480a902109063e649db815100b501360068015009a151c5c4404d80da003400a80bb034e3b347b1863d1e7606741f6404580da292c500824d08e622e2017c5471f85009e2448014802f003400b802700ae00f403d813b21d1009e00b800d009e042c03593b700c604a406281690a5e06c4082812f2a020282010c1351ced005e00b804e8033022c4fc4017805e00340398019002e02640354017a20201140a9806b00f601e40e28085034600b400b810501f20284013861d21ea45ec09b401980e600bc010801900d500860398045019e4edc017802102a601ac03d804d03520382039d3b7008a003402b811100f605a403980a30202066406b802080e74404022805700f604940b4802f001a01cc29d81b080e74404022805700f6049408880cf276e02ec3858185020e059429686a50f6a0302017c00d009e00bc081404f823e029c874803d01b201b2006c01510560034239806d009e01cc0a0800f00f20bac06684891f323a741bc902e80e7013c036882b002a4edc9df815109123bf474e83cb28ae1e742a887e30bee0572027c015009e4efc2e0404f819a0504006810308e60204036950f028620ac00a8fc31d223e1c7718fc702be013c2b4808d1675003600a80cd0b82033429e8015023e04fc00693b702a201cc244805b80b64082006c015019a04fc415853d001a00f40a0c0a721d100360068f951d0e3e5c7cd81d31f3100362449021205a3bf474e901526a602c4029800c827f20ac2358129018a04cc175818d027e0504a1a87bb0f5a064c750902f204a19dc78041419d0e3b6c7cb86771f3104fe09093b680e74edc02b802583a201ea00acfc9002a033403980452202009402b80b700f604ee0b48125182500960398015019a43ec085808b004a3d7c091c0f70213151c05d40f780da10b45004073802a033487d811f014e43a401e806d00e611cc06cd50f0102290a039c11f011600944fd4015a06200544158ea3002a04242a7811f204e3c0c54381230f0d00567af806d034e10b400a81c70fa22a2200ac10900e6069c036801520de1e5478b401580da10b408b87d1002a2a22039c10900da069c29e8021087e03dc09d853b0e1602ec7af842d08222a8c06c8073022e280209dc53d021711cc01740e18a7a00bc03580a10a520384071410980ae044401e807b02d20244874811b014e02dc092813b0042041c08481010332035e11c80d700210426175853b02120592083c10b020e0042084c109197233143638c5a8277015c03d803d21d202dc092813b1056068a09dc05700f600f433d41318c86038a08fc11f05424404036813105760aa47c34131823e0a8403691011f920a8c7cf412f8a0604da060c09103a243a402b80b7024a068c297815d03a2068c0609046824b0e2407f80f90306004410281ae805700ac089411d822e367202fc52f00bd044e1de810c80bf0494036853b00bd03461c3838501a1044602b807880d701ac23d410f80d604fa086c06b0281022e035813a810f01ac045408180d6021a008c0810021042e0978010820f09ac008407d80fa0042081c475002100f601e8010807f00fc00840418082004202bc0570021017e0dc805e81e71cb4086406780ce01b2038c5d100e1013e127804e81bb23fc036405d80ba06aa069c0ad223d033e0ab817e8197319403640c98bf60722060c53d0369020602b8080816f11dc00840ad84aa01b2050c06308cd026e1dd80b481330264062851f026d026609480c500c61874291846680df01bc2f586db01c5021600d80b703450176069805c80eb1474292814500fd01b604281030a82043c04281030a8e01b42a4810a80db026c0838085020606e4036819f00ea43ec079819b0182044485d406d80da026425b926b018101b60368085020643ec04d85410142151c235803901920214081854702e243ec03a81790bb62a4c2a481870a0603041ba81550215028604281030136041c03180dd08d602b42a381710e2618cc08e406d810a040c2a480850206150408780c101e6026c083810b033601b204dc0850a5e040a042c0cb0a7a042c04290af01420634060815902961224089851f01c617841e5809a814301ec0078085091601d487480c10542048c05040cb819e032c0858085215e20ac07980c127e60f2c05040cb820e122c03a8085215e0304a2c80a1813615c40654085810a02842a68170814302140508535020d028605080dd010a11cc05686330262042c43487130e85028604284fb091601d424481130a6a0282098c54f010b0214067c48b00e9021604280cb8912044a042c7df0ae2)))) (q (q (ReplayFast.packedGroup 6 0xd412688ad03ca1eec3d687d903f64d4c1ec8f55149211ac040400b80023d6409680051ec614ec7ad854d1eae004c0b681a7001a008c799824d006611ac7aa805300161c445aa85810b9e2922019cf33049a02042c08a48805b00147b140138026367400280b700ae016c29d8f62803700047ac401380023142008d50f00d9003e0008b80800b004c002872d001e004407640138a9e0016002801303ba004c002801b03ae04aa00dc001003612bc0168641143e00043ea402d8002001400d802d095e004c2458e9d1cbe1cb40c4818f00660ef450d4033831200540ad81d702e900b600084928037004c002872d0312063c0c481dd03ae04e4032807a8027004c002853d0e5a00e43da80050a7a1cb401c801300da12d400d850914aa0ce4551401b8e5a14f401c85090e7e1cc4552401380021cb4009868502321c22009c0050e5a14f40098670800b00043968011005a001400d81190e121a14338401b805a1cb4002806d0f6a142425a801b06721cfc52a402d80021cb42a9401d8002016200dc72d15461cc40028aa4802712e43a4807e80231cb405d400f8072001603a805c800315040078549002200740008dbf21f6022c00981228003003c0088117003a00140a880010a8e006c0168dc68037003c2a4801121f6022c00d402d833e045c02f8dcb1b86019ca7e8dc50f421fc49a982ca803b003c008800502a200040448031091a409c06594f10eea14dc32880d3203611ac81f400f8a9200047af800f000215247af8f57002201b4002815121f600bc0098e77112e3ccc76680b1049a0da4063878f0f1a1ec43b680f50c9a01a4077401390de0082007c48d1b3900162a48011000201b4002808b01f643ec089810d0782004c007811f17b2051a007c54900220014045852f010a004c07d810d071600540d1800f003a48bc134820301c5004e00280110a9203ec08683b7070a0e1c04590fb0226000405580a50a5e05b402394d1010a01fc91782930322038c2828410800b00040098033006e00ec87d8005005900ee4378010805b00cc0088037022e004c2a4800121f602ac052852f03d2011c0378085005a03942a4800102a6151c038902b0176062c3da4037806e15246ce85490002211a01bc0330022152487d8020806700040198119006e27f434885470e0d00de4fa854907de042450040338066283c29785470a9200e450880370176280201bc5490e663d8a019c5490245004e00080950026032c4fd401b8176067c500401380221524036809500260af400d8a5b142e151c05d83ef14bd006e2a380110a9201b404a8013057a285c00d80bb0a5e48c452f803914ce29a439b8f628037004403685490382297c0c48547009e02d452183bf076602b41268a67022a296a009c11d1b7d00462a480b70022015c0b4807b0a5e5342008c05702d204440008013001a151c00d8199002200cc020809e8037151c009801b0067000408f816f14c9006e0008013001a001200bc1830345004e02b852f022201ec0d180ff002600f404790e88027151c29780570346065c03d80db02d25344099801300ae01ec2a0852f037a05a40b085470222000405b80510a5a03cc0c3850701920a4c14a8183008201f401980368027004c2a3852f0a8240f402b816900f6068ca6880db073a03fc0998017203e40ac75382611e0d005e088801500ae00fc0b380b7035e0042009c0b70a8e015c0b0805d02660144297803a800314bc022804b0a8e067c0dc80bb003600042f784fb0a8214b403b903d02a600e403c8169002e04cc0de801328ea01545258049033220f404b4055953e030c54c9025096e418200bc01715422a7c5528aa3149619cc0308498808b012c0dc801b07121504031401b816e11cc00d85a9008a012c0dc80010bde151c01c80bd00da17442e585d7033e48c40d28a4b153e2a9453d8a9b153a07cc12486830c1a2092022c04b037200042a0809321f614bc2a380bb033e015400d80b70bae022c02240558372054c039805b0166022c07b404b80961524198404b80020054025801b0d4601545a280e280ab012c2a38541003648c42a480bb0bc2069c02a404b809615242a380bb0a82143c000807280ef03cc3da8429084e06ac390814d0bb603f40bc40738072054c3da8079152614b454085e101a1012e2a385491ec500062a08501035a14bc28081790e02152407181950bfe012c4668387070a0002025c5490036434c92a804b00c7054c0d140618d9614fa00dc547002a018c23584730a92018429781bd00e61c0c2808507030e06b40ca85ff0bb20124054801b257e0e5c0004073802a018c29781ab0a9202ec05b84730f6a01cc0d68ca301a901ce2978549017606ac3da903d037a069c3f38073033e3d8a039ca9d154a2a64306851120f64db4832406382f24c640d040618d4e018c00a846b0342427403085a680c71a9c33585dd01aa038a02dc07b007a43a409281a2809f062404d404d9056015c088803d00f643a403b828f052604c4016402f998e003200ac0150a920e44297802f00ae068a017c0f1002a15242a3838d0a5e199c3938383072204341c680b50cb61b0c0be8c8918be328408b843316262c3c39a8b108047331c049800c802b00bc01180f129be0d84545835f14fa0f641f28a97155207743a98014805f03c4026802f00ae) (ReplayFast.packedGroup 5 0xda002c003001e004c01d803d004600fc05b804f02660174038804b104600140294011831a003e004807a8017000c088400980ae000e0018489001601bc00185ef00da00cc023800f001a00bc094854d037605ec02082eb00aa018c15d824d0c6201243e4853708d601640a180730102034c03480090035003e001848d0051002e00580330a76017a005c003001e00cc00185ef005e15442a680410036120c02a40038016000c2a680130075002e01a806d0126000c239950f0102153400f854f0059000e01a80310022000c0dc80150ae2069c00c853b009602ec0058050803315c4049806d003208443d087a50fe214dc069911f049a05dc9a98f9a80333f0481187951df5002e1e5800a802b00440018dbf00da00546e280d307021db200ac03b000636fc08b81b90a7611ac6e181bd1b7a12dc033802b1409000e00880031b3a154401d40038072000c2358f550aa20172001c571012601ac00185510a76005402181b2802b008400c4003805a00fc027882b0005002600a8026800b00140604003800a0022000c001000501ce0008b5280e300140b8406f8002058a005c00b151101a60058ba880cf002c54c406580023792031c001206501860008de280bf0004816405d800a407a02cc001205d0156000902080a700148244051800a3c1a027c0052085012e0028fcc8093002c19e404780024052022c0011b9d01060008f98807f00147d1403b800a372a01cc00500723d8c815853d105640f40e98ea68073014c2b880930aa214ec06e8f5b1e763d5c799936d242607940c687f300fe1ee41758581050900460088001000a40d42a88f58802300040088dc1000a0004049903520423e6429d84b280230014000806d1b8240d4810901501261544094846b00223e647ac82eb223e44140a74031800a0004018848b00da40d481090150aa23d64235902f0072034a018c001000a00c42a88c088063122c0008f590002408403680310ca200e606f8768806b00049e280051b8e00bc01c803b208e3e7c813855108d614ec01a8f5f203646b481c403b9b8e01b4006816d005e4114041903e8073153401bc005208d002e005842d00d900ce0028001206900a60008dc0804b00049e2401980da0204a878018802700040028c088017000400280131812154400540138016004c4158029000a000429e85510a9e3a9c815903d206a3c1c80f81bd095e057c0e984b70942015c0128b7680530004002800b1056153c062818d0aa20484753902b206a3c1c04886770079004e0028029001701b40008f59013a001400e8f630a763d6c2a68f5700163d8400980930ae23ccc06e8f3b034e)) (q (ReplayFast.packedGroup 2 0x1c0008061008a005403240078012001400880030aa202dc29d805b0a9a00646df80130266370c6de93e908b6203c003879726d6362200cc003000a02dc2a681330a7606f4245800100aa011c031805f002b05e425b80af00cd004e00480050006154405b853b00b60072002c033002600ec00285710912) (q (ReplayFast.packedGroup 1 0xe002853b000e00040058003001e002401e90e9001a0a3c0268016800f00044558028800300240028003016e153429d85510266016c0de80191b7e) (ReplayFast.packedGroup 0 0x6123400180010049)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33735 : (runProg 6 (evenMask 217) (s33735,get4 s33735 0) p33735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h34 h38 h72 h77 h94 h98 h103 h104 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u102 := (R u38 Z1905 38)
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s33735 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3724,Z7657,(R u1 Z3 1)⟩,⟨Z908,(R (R Z4740 u8 8) u72 72),Z908,Z908⟩,⟨(R u30 Z1526 30),Z5724,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2797,Z7048,Z2797,Z2797⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z3994 u8 8) u72 72),Z7836,(R Z188 u72 72)⟩,⟨Z1042,(R (R (R Z4834 u8 8) u72 72) u120 120),Z1042,Z1042⟩,⟨(R u101 Z1901 101),Z6484,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2954 57),Z7199,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4182,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1177,(R Z4987 u120 120),Z1177,Z1177⟩,⟨(R u112 Z2358 112),(R Z6772 u77 77),(R u112 Z2358 112),(R u112 Z2358 112)⟩,⟨Z3198,(R (R (R Z7358 u34 34) u77 77) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R (R Z718 u77 77) u94 94),Z4460,(R (R Z718 u77 77) u94 94),(R (R Z718 u77 77) u94 94)⟩,⟨(R u27 Z1377 27),Z5178,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2589,Z6916,Z2589,Z2589⟩,⟨Z3386,Z7480,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,(R (R Z7748 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z932,(R (R Z4760 u8 8) u72 72),Z932,Z932⟩,⟨(R u91 Z1591 91),(R Z5869 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2850,Z7076,Z2850,Z2850⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R (R Z4034 u8 8) u72 72) u120 120),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1095,(R (R Z4856 u8 8) u72 72),Z1095,Z1095⟩,⟨Z2130,(R (R Z6566 u34 34) u98 98),Z2130,Z2130⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7253 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z592,Z4264,Z592,Z592⟩,⟨Z1197,Z5056,Z1197,Z1197⟩,⟨(R u112 Z2414 112),Z6800,(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨Z3252,(R Z7387 u77 77),Z3252,Z3252⟩⟩,⟨⟨Z755,Z4520,Z755,Z755⟩,⟨Z1394,Z5321,Z1394,Z1394⟩,⟨Z2642,Z6940,Z2642,Z2642⟩,⟨Z3469,(R (R Z7529 u34 34) u98 98),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R (R Z7764 u34 34) u98 98),(R u65 Z64 65)⟩,⟨(R u91 Z982 91),(R (R Z4783 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1651,Z6142,Z1651,Z1651⟩,⟨(R Z2880 u40 40),Z7113,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z472,Z4080,Z472,Z472⟩,⟨Z1111,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1111,Z1111⟩,⟨Z2220,Z6706,Z2220,Z2220⟩,⟨Z3100,Z7285,Z3100,Z3100⟩⟩,⟨⟨Z616,Z4324,Z616,Z616⟩,⟨(R Z1225 u8 8),Z5085,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u112 (R u104 Z2472 104) 112),(R (R Z6843 u34 34) u98 98),(R u112 (R u104 Z2472 104) 112),(R u112 (R u104 Z2472 104) 112)⟩,⟨Z3282,Z7417,Z3282,Z3282⟩⟩,⟨⟨Z789,Z4612,Z789,Z789⟩,⟨(R u91 Z1428 91),(R Z5427 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2672 u36 36),(R (R Z6995 u34 34) u98 98),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3525,(R (R Z7590 u34 34) u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,Z7793,(R u65 Z126 65)⟩,⟨Z1021,(R (R Z4807 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u100 Z1799 100),(R (R Z6311 u34 34) u98 98),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2937 121),Z7168,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z504,Z4138,Z504,Z504⟩,⟨(R Z1143 u94 94),Z4926,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u112 Z2261 112),Z6741,(R u112 Z2261 112),(R u112 Z2261 112)⟩,⟨(R u121 Z3150 121),(R Z7320 u77 77),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u30 Z679 30),Z4402,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5116,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2529 121),Z6882,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3337,(R (R Z7451 u34 34) u98 98),Z3337,Z3337⟩⟩,⟨⟨(R Z824 u72 72),Z4704,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u30 Z1505 30),Z5580,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u101 Z2736 101),Z7021,(R u101 Z2736 101),(R u101 Z2736 101)⟩,⟨Z3602,Z7620,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3743,Z7671,(R u1 Z10 1)⟩,⟨Z914,(R (R Z4746 u8 8) u72 72),Z914,Z914⟩,⟨(R u27 Z1560 27),(R Z5812 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7055 u77 77),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z247,(R (R Z4002 u8 8) u72 72),Z7845,Z247⟩,⟨(R (R Z1066 u5 5) u53 53),(R (R Z4838 u8 8) u72 72),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R Z6542 u34 34) u98 98),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u121 Z2975 121),Z7208,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z560,Z4210,Z560,Z560⟩,⟨Z1182,(R Z4998 u120 120),Z1182,Z1182⟩,⟨(R u112 Z2368 112),(R Z6777 u77 77),(R u112 Z2368 112),(R u112 Z2368 112)⟩,⟨(R Z3207 u94 94),(R Z7363 u77 77),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R (R Z722 u77 77) u94 94),Z4472,(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨(R u91 Z1381 91),(R Z5183 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2593 u98 98),(R (R (R Z6922 u34 34) u77 77) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3413,Z7492,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R (R Z7752 u34 34) u98 98),(R u65 Z32 65)⟩,⟨Z936,(R (R Z4765 u8 8) u72 72),Z936,Z936⟩,⟨(R u91 Z1598 91),(R (R Z5992 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7083,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4042 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1099,(R (R Z4874 u8 8) u72 72),Z1099,Z1099⟩,⟨Z2150,Z6630,Z2150,Z2150⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7259,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z602,Z4280,Z602,Z602⟩,⟨Z1201,Z5062,Z1201,Z1201⟩,⟨Z2421,Z6811,Z2421,Z2421⟩,⟨Z3262,(R Z7391 u77 77),Z3262,Z3262⟩⟩,⟨⟨Z768,Z4532,Z768,Z768⟩,⟨(R u27 Z1400 27),Z5367,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2647,Z6944,Z2647,Z2647⟩,⟨Z3488,Z7546,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3858,(R (R Z7768 u34 34) u98 98),(R Z87 u98 98)⟩,⟨Z995,(R (R Z4787 u8 8) u72 72),Z995,Z995⟩,⟨(R Z1655 u94 94),Z6212,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2885 u40 40),(R (R Z7132 u34 34) u98 98),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z481,(R Z4106 u120 120),Z481,Z481⟩,⟨(R u30 Z1115 30),Z4904,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2226,(R Z6715 u77 77),Z2226,Z2226⟩,⟨Z3105,(R Z7294 u77 77),Z3105,Z3105⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z4356 u120 120),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1229,Z5093,Z1229,Z1229⟩,⟨(R u112 (R u104 Z2476 104) 112),(R (R Z6847 u34 34) u98 98),(R u112 (R u104 Z2476 104) 112),(R u112 (R u104 Z2476 104) 112)⟩,⟨Z3294,Z7421,Z3294,Z3294⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R Z4634 u120 120),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R u30 Z1450 30),Z5441,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2677,(R (R Z6999 u34 34) u98 98),Z2677,Z2677⟩,⟨Z3547,(R (R Z7594 u34 34) u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z139,Z3887,Z7820,Z139⟩,⟨Z1028,(R (R Z4812 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6324,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u121 Z2942 121),(R (R (R Z7178 u34 34) u77 77) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z509,Z4146,Z509,Z509⟩,⟨(R Z1147 u94 94),Z4946,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u112 (R u100 Z2267 100) 112),Z6749,(R u112 (R u100 Z2267 100) 112),(R u112 (R u100 Z2267 100) 112)⟩,⟨(R u30 Z3168 30),(R Z7326 u77 77),(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩,⟨⟨(R u30 Z683 30),Z4416,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 Z1324 30),Z5132,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2554,Z6892,Z2554,Z2554⟩,⟨Z3352,Z7458,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z862 65),(R Z4720 u120 120),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u30 Z1509 30),Z5606,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u101 Z2745 101),Z7028,(R u101 Z2745 101),(R u101 Z2745 101)⟩,⟨Z3614,Z7625,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3753,Z7679,(R u65 Z20 65)⟩,⟨Z922,(R (R Z4750 u8 8) u72 72),Z922,Z922⟩,⟨(R u27 Z1570 27),(R Z5828 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2815,(R Z7062 u77 77),Z2815,Z2815⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4014 u8 8) u72 72),Z7852,(R (R Z295 u72 72) u102 102)⟩,⟨Z1070,(R (R Z4846 u8 8) u72 72),Z1070,Z1070⟩,⟨(R u57 Z2067 57),(R (R Z6550 u34 34) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2979 121),(R (R Z7217 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z578,(R Z4238 u120 120),Z578,Z578⟩,⟨Z1187,Z5009,Z1187,Z1187⟩,⟨Z2401,Z6787,Z2401,Z2401⟩,⟨Z3211,(R Z7377 u77 77),Z3211,Z3211⟩⟩,⟨⟨Z726,(R Z4500 u120 120),Z726,Z726⟩,⟨(R u91 Z1385 91),(R Z5189 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2613,(R Z6928 u77 77),Z2613,Z2613⟩,⟨Z3433,Z7506,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,(R (R Z7756 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R u91 Z964 91),(R (R Z4769 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u30 Z1622 30),(R (R Z6064 u34 34) u98 98),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2863,Z7095,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z411 1),Z4050,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1103 30),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R Z2167 u98 98),Z6649,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z3074,Z7275,Z3074,Z3074⟩⟩,⟨⟨Z607,(R Z4300 u120 120),Z607,Z607⟩,⟨Z1208,Z5070,Z1208,Z1208⟩,⟨(R u112 Z2464 112),(R (R Z6819 u34 34) u98 98),(R u112 Z2464 112),(R u112 Z2464 112)⟩,⟨Z3266,(R Z7396 u77 77),Z3266,Z3266⟩⟩,⟨⟨(R Z773 u77 77),Z4544,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u27 Z1404 27),(R Z5404 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2652,Z6959,Z2652,Z2652⟩,⟨Z3495,Z7552,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3862,Z7780,(R u1 Z91 1)⟩,⟨Z1003,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1003,Z1003⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6254 u34 34) u77 77) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2929 57),(R (R Z7136 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z486,Z4116,Z486,Z486⟩,⟨Z1127,Z4910,Z1127,Z1127⟩,⟨(R (R Z2245 u36 36) u48 48),Z6731,(R (R Z2245 u36 36) u48 48),(R (R Z2245 u36 36) u48 48)⟩,⟨(R u121 Z3132 121),(R Z7301 u77 77),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z671,Z4368,Z671,Z671⟩,⟨(R (R Z1250 u72 72) u120 120),Z5099,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u112 (R u104 Z2481 104) 112),Z6864,(R u112 (R u104 Z2481 104) 112),(R u112 (R u104 Z2481 104) 112)⟩,⟨Z3303,Z7430,Z3303,Z3303⟩⟩,⟨⟨(R u112 Z807 112),Z4676,(R u112 Z807 112),(R u112 Z807 112)⟩,⟨(R Z1495 u94 94),Z5473,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u100 Z2687 100),Z7004,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3568,Z7599,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z3978 u8 8) u72 72),Z7825,(R (R Z164 u8 8) u36 36)⟩,⟨Z1033,(R (R Z4817 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u100 Z1854 100),Z6376,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2946,(R Z7186 u77 77),Z2946,Z2946⟩⟩,⟨⟨(R u27 Z518 27),Z4158,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1158,Z4952,Z1158,Z1158⟩,⟨(R u101 Z2307 101),(R (R Z6754 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u30 Z3174 30),(R Z7336 u77 77),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R u30 Z687 30),Z4428,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R Z1354 u94 94),Z5139,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2567 u34 34),Z6900,(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3372,Z7471,Z3372,Z3372⟩⟩,⟨⟨Z878,Z4728,Z878,Z878⟩,⟨(R u30 Z1513 30),Z5641,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2764,(R Z7037 u77 77),Z2764,Z2764⟩,⟨Z3642,(R (R Z7643 u34 34) u98 98),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3757,(R (R Z7737 u34 34) u98 98),(R u65 Z24 65)⟩,⟨Z928,(R (R Z4754 u8 8) u72 72),Z928,Z928⟩,⟨(R u91 Z1584 91),(R Z5857 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2830 u39 39) u53 53),Z7069,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z300,(R (R Z4026 u8 8) u72 72),Z300,Z300⟩,⟨Z1091,(R (R Z4851 u8 8) u72 72),Z1091,Z1091⟩,⟨(R u121 Z2106 121),(R (R Z6558 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2998,(R (R Z7248 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨Z588,Z4246,Z588,Z588⟩,⟨Z1193,(R Z5043 u120 120),Z1193,Z1193⟩,⟨(R (R Z2407 u39 39) u48 48),Z6792,(R (R Z2407 u39 39) u48 48),(R (R Z2407 u39 39) u48 48)⟩,⟨Z3239,(R Z7381 u77 77),Z3239,Z3239⟩⟩,⟨⟨Z731,Z4508,Z731,Z731⟩,⟨(R u91 Z1390 91),Z5247,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2627,Z6933,Z2627,Z2627⟩,⟨Z3445,(R (R Z7525 u34 34) u98 98),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R (R Z7760 u34 34) u98 98),(R u1 Z41 1)⟩,⟨(R u91 Z973 91),(R (R Z4778 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1641,(R Z6106 u77 77),Z1641,Z1641⟩,⟨Z2870,Z7103,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z441 65),Z4060,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1107,(R (R Z4895 u8 8) u72 72),Z1107,Z1107⟩,⟨Z2193,Z6664,Z2193,Z2193⟩,⟨Z3092,Z7280,Z3092,Z3092⟩⟩,⟨⟨Z612,Z4312,Z612,Z612⟩,⟨Z1219,Z5077,Z1219,Z1219⟩,⟨(R u112 Z2468 112),Z6827,(R u112 Z2468 112),(R u112 Z2468 112)⟩,⟨Z3273,Z7408,Z3273,Z3273⟩⟩,⟨⟨Z777,Z4604,Z777,Z777⟩,⟨(R u91 Z1424 91),Z5409,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2660,Z6976,Z2660,Z2660⟩,⟨Z3519,(R (R Z7568 u34 34) u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,Z7787,(R u65 Z116 65)⟩,⟨Z1014,(R (R Z4799 u8 8) u72 72),Z1014,Z1014⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),(R Z6274 u77 77),(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,⟨(R u121 Z2933 121),Z7157,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z497,Z4130,Z497,Z497⟩,⟨Z1134,(R Z4917 u120 120),Z1134,Z1134⟩,⟨(R u112 (R u100 Z2254 100) 112),Z6735,(R u112 (R u100 Z2254 100) 112),(R u112 (R u100 Z2254 100) 112)⟩,⟨(R u121 Z3142 121),(R Z7306 u77 77),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z675,Z4380,Z675,Z675⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5104,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2516 121),Z6869,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3319,(R (R Z7447 u34 34) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z815,Z4688,Z815,Z815⟩,⟨(R u30 Z1501 30),Z5537,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2695 u120 120),Z7016,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3575,Z7615,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z3986 u8 8) u72 72),Z7831,(R u100 Z176 100)⟩,⟨Z1038,(R (R Z4826 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u100 Z1864 100),Z6423,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u57 Z2950 57),Z7195,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4174 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1170,Z4963,Z1170,Z1170⟩,⟨(R Z2325 u77 77),Z6762,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨Z3186,(R (R (R Z7353 u34 34) u77 77) u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u30 Z691 30),Z4452,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1358 u94 94),Z5159,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2578,Z6910,Z2578,Z2578⟩,⟨Z3378,Z7475,Z3378,Z3378⟩⟩,⟨⟨Z898,(R (R Z4735 u8 8) u72 72),Z898,Z898⟩,⟨(R u30 Z1519 30),Z5695,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2775 u53 53),(R (R Z7043 u34 34) u98 98),(R Z2775 u53 53),(R Z2775 u53 53)⟩,⟨Z3649,(R (R Z7648 u34 34) u98 98),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,Z7667,(R u1 Z5 1)⟩,⟨Z909,(R (R Z4742 u8 8) u72 72),Z909,Z909⟩,⟨Z1553,Z5744,Z1553,Z1553⟩,⟨(R (R Z2800 u102 102) u120 120),Z7051,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z3996 u8 8) u72 72),Z7840,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1044,(R (R Z4835 u8 8) u72 72),Z1044,Z1044⟩,⟨(R u101 Z1902 101),Z6488,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2955 57),Z7200,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4184,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1178,Z4988,Z1178,Z1178⟩,⟨(R u112 Z2359 112),(R Z6773 u77 77),(R u112 Z2359 112),(R u112 Z2359 112)⟩,⟨Z3201,(R (R (R Z7359 u34 34) u77 77) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R Z719 u77 77),Z4466,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u91 Z1378 91),Z5180,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2590 u98 98),(R Z6917 u77 77),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3388,Z7486,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R (R Z7749 u34 34) u98 98),(R u65 Z29 65)⟩,⟨Z933,(R (R Z4762 u8 8) u72 72),Z933,Z933⟩,⟨(R u91 Z1592 91),(R Z5870 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7078,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z343,(R (R (R Z4036 u8 8) u72 72) u120 120),Z343,Z343⟩,⟨Z1096,(R (R Z4857 u8 8) u72 72),Z1096,Z1096⟩,⟨(R Z2138 u34 34),(R (R Z6568 u34 34) u98 98),(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7254 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z593,Z4268,Z593,Z593⟩,⟨Z1198,Z5057,Z1198,Z1198⟩,⟨(R u112 Z2415 112),Z6801,(R u112 Z2415 112),(R u112 Z2415 112)⟩,⟨Z3258,(R Z7388 u77 77),Z3258,Z3258⟩⟩,⟨⟨Z758,Z4522,Z758,Z758⟩,⟨(R u27 Z1395 27),Z5352,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2644,Z6941,Z2644,Z2644⟩,⟨Z3470,(R (R Z7530 u34 34) u98 98),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R (R Z7765 u34 34) u98 98),(R u65 Z66 65)⟩,⟨Z985,(R (R Z4784 u8 8) u72 72),Z985,Z985⟩,⟨Z1652,Z6143,Z1652,Z1652⟩,⟨Z2881,(R (R Z7128 u34 34) u98 98),Z2881,Z2881⟩⟩,⟨⟨Z475,Z4086,Z475,Z475⟩,⟨(R u30 Z1112 30),(R (R Z4901 u8 8) u72 72),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2221,Z6707,Z2221,Z2221⟩,⟨Z3101,Z7287,Z3101,Z3101⟩⟩,⟨⟨Z617,Z4328,Z617,Z617⟩,⟨(R Z1226 u8 8),Z5086,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u112 Z2473 112),(R (R Z6844 u34 34) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R Z3288 u48 48),Z7418,(R Z3288 u48 48),(R Z3288 u48 48)⟩⟩,⟨⟨(R Z798 u8 8),Z4618,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1429 91),Z5431,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2673 u36 36),(R (R Z6996 u34 34) u98 98),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3539,(R (R Z7591 u34 34) u98 98),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,Z7795,(R u65 Z127 65)⟩,⟨Z1022,(R (R Z4808 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u100 Z1801 100),(R (R Z6312 u34 34) u98 98),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u121 Z2939 121),Z7171,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z506,Z4140,Z506,Z506⟩,⟨Z1144,Z4931,Z1144,Z1144⟩,⟨(R u112 Z2262 112),Z6743,(R u112 Z2262 112),(R u112 Z2262 112)⟩,⟨Z3155,(R (R (R Z7322 u34 34) u77 77) u98 98),Z3155,Z3155⟩⟩,⟨⟨Z680,(R Z4406 u120 120),Z680,Z680⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5125,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2532 121),(R Z6885 u77 77),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3339,(R (R Z7452 u34 34) u98 98),Z3339,Z3339⟩⟩,⟨⟨Z830,Z4708,Z830,Z830⟩,⟨(R u30 Z1506 30),Z5587,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u101 Z2738 101),Z7022,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3603,Z7621,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3745,Z7673,(R u1 Z15 1)⟩,⟨Z916,(R (R (R Z4747 u8 8) u72 72) u120 120),Z916,Z916⟩,⟨(R u27 Z1564 27),(R Z5813 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2806,(R Z7056 u77 77),Z2806,Z2806⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z4004 u8 8) u72 72),Z7847,(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R Z4840 u8 8) u72 72),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u38 (R u37 Z1914 37) 38),(R (R Z6544 u34 34) u98 98),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u121 Z2976 121),Z7209,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z565,Z4212,Z565,Z565⟩,⟨Z1183,Z5001,Z1183,Z1183⟩,⟨(R u112 Z2371 112),(R Z6778 u77 77),(R u112 Z2371 112),(R u112 Z2371 112)⟩,⟨(R Z3208 u94 94),(R Z7364 u77 77),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z723 u94 94),Z4480,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1382 91),Z5184,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2594,(R Z6925 u77 77),Z2594,Z2594⟩,⟨Z3415,Z7494,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R (R Z7753 u34 34) u98 98),(R u65 Z33 65)⟩,⟨(R u27 Z941 27),(R (R Z4766 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1606,Z6002,Z1606,Z1606⟩,⟨(R Z2858 u103 103),(R (R Z7085 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4044 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u30 Z1100 30),(R (R Z4878 u8 8) u72 72),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2162,Z6632,Z2162,Z2162⟩,⟨Z3052,Z7260,Z3052,Z3052⟩⟩,⟨⟨Z603,Z4292,Z603,Z603⟩,⟨Z1202,Z5064,Z1202,Z1202⟩,⟨(R Z2434 u103 103),Z6813,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3263,(R Z7392 u77 77),Z3263,Z3263⟩⟩,⟨⟨Z770,Z4536,Z770,Z770⟩,⟨(R u27 Z1401 27),Z5370,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2648,Z6945,Z2648,Z2648⟩,⟨Z3489,Z7547,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z7776,Z88⟩,⟨Z999,(R (R Z4788 u8 8) u72 72),Z999,Z999⟩,⟨(R Z1656 u94 94),Z6222,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u57 Z2915 57),(R (R Z7133 u34 34) u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z482,(R Z4108 u120 120),Z482,Z482⟩,⟨Z1122,Z4905,Z1122,Z1122⟩,⟨Z2227,Z6718,Z2227,Z2227⟩,⟨(R u57 Z3106 57),(R Z7295 u77 77),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4360,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1232,Z5096,Z1232,Z1232⟩,⟨(R u112 Z2477 112),Z6849,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨(R u112 Z3296 112),Z7422,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R Z4636 u120 120),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u30 Z1455 30),Z5443,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u100 Z2681 100),(R (R Z7000 u34 34) u98 98),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3550,(R (R Z7595 u34 34) u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3891,Z7821,Z141⟩,⟨Z1029,(R (R Z4813 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z6362 u34 34) u98 98),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u121 Z2943 121),(R Z7181 u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z510,Z4148,Z510,Z510⟩,⟨Z1148,Z4947,Z1148,Z1148⟩,⟨(R u112 Z2268 112),Z6750,(R u112 Z2268 112),(R u112 Z2268 112)⟩,⟨(R u30 Z3171 30),(R Z7328 u77 77),(R u30 Z3171 30),(R u30 Z3171 30)⟩⟩,⟨⟨Z684,Z4420,Z684,Z684⟩,⟨Z1331,(R Z5134 u120 120),Z1331,Z1331⟩,⟨(R Z2562 u34 34),Z6894,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3353,Z7468,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z866 65),Z4722,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u30 Z1510 30),(R Z5621 u120 120),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u101 Z2746 101),Z7029,(R u101 Z2746 101),(R u101 Z2746 101)⟩,⟨Z3616,Z7628,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R (R Z7734 u34 34) u98 98),(R u65 Z21 65)⟩,⟨Z924,(R (R Z4751 u8 8) u72 72),Z924,Z924⟩,⟨(R u27 Z1571 27),Z5829,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2824,(R Z7063 u77 77),Z2824,Z2824⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4016 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1072,(R (R Z4847 u8 8) u72 72),Z1072,Z1072⟩,⟨(R u121 Z2093 121),(R (R Z6552 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2980 121),(R (R Z7228 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z580,(R Z4240 u120 120),Z580,Z580⟩,⟨Z1188,Z5011,Z1188,Z1188⟩,⟨(R (R (R Z2403 u39 39) u45 45) u48 48),Z6788,(R (R (R Z2403 u39 39) u45 45) u48 48),(R (R (R Z2403 u39 39) u45 45) u48 48)⟩,⟨Z3219,(R Z7378 u77 77),Z3219,Z3219⟩⟩,⟨⟨Z727,Z4502,Z727,Z727⟩,⟨(R u91 Z1387 91),Z5190,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2616,(R Z6929 u77 77),Z2616,Z2616⟩,⟨Z3437,Z7509,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3822,(R (R Z7757 u34 34) u98 98),(R u1 Z37 1)⟩,⟨(R u91 Z967 91),(R (R Z4770 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1626,Z6076,Z1626,Z1626⟩,⟨Z2864,(R (R Z7097 u34 34) u98 98),Z2864,Z2864⟩⟩,⟨⟨(R u1 Z417 1),Z4052,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u30 Z1104 30),(R (R Z4891 u8 8) u72 72),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R Z2168 u98 98),Z6661,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z3075,Z7276,Z3075,Z3075⟩⟩,⟨⟨Z608,Z4304,Z608,Z608⟩,⟨Z1210,Z5073,Z1210,Z1210⟩,⟨(R u112 Z2465 112),Z6822,(R u112 Z2465 112),(R u112 Z2465 112)⟩,⟨Z3268,(R (R Z7401 u34 34) u98 98),Z3268,Z3268⟩⟩,⟨⟨(R Z774 u77 77),Z4548,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u91 Z1421 91),Z5405,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2654,(R (R Z6961 u34 34) u98 98),Z2654,Z2654⟩,⟨Z3508,Z7554,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,Z7782,(R u1 Z92 1)⟩,⟨Z1005,(R (R Z4796 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6255 u34 34) u77 77) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2930 121),Z7139,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z488,Z4122,Z488,Z488⟩,⟨Z1128,Z4912,Z1128,Z1128⟩,⟨(R (R Z2249 u36 36) u48 48),(R Z6732 u77 77),(R (R Z2249 u36 36) u48 48),(R (R Z2249 u36 36) u48 48)⟩,⟨(R u121 Z3136 121),(R Z7303 u77 77),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z672,Z4372,Z672,Z672⟩,⟨(R (R Z1251 u72 72) u120 120),Z5100,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u112 Z2484 112),Z6865,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨(R u112 Z3306 112),Z7431,(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨Z809,(R Z4678 u120 120),Z809,Z809⟩,⟨(R (R Z1496 u77 77) u94 94),Z5478,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2688,Z7006,Z2688,Z2688⟩,⟨Z3570,Z7601,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z3980 u8 8) u72 72),Z7827,(R Z165 u36 36)⟩,⟨Z1034,(R (R Z4818 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z6410 u34 34) u98 98),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u57 Z2947 57),(R Z7187 u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4160,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1160,Z4953,Z1160,Z1160⟩,⟨(R u101 Z2310 101),Z6759,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u30 Z3177 30),(R Z7337 u77 77),(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩,⟨⟨(R u30 Z688 30),Z4434,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1355 u94 94),(R Z5144 u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2568,(R Z6901 u77 77),Z2568,Z2568⟩,⟨Z3373,Z7472,Z3373,Z3373⟩⟩,⟨⟨Z883,Z4732,Z883,Z883⟩,⟨(R u30 Z1515 30),(R Z5659 u120 120),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2766,Z7038,Z2766,Z2766⟩,⟨Z3644,(R (R Z7645 u34 34) u98 98),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,(R (R Z7738 u34 34) u98 98),(R u65 Z25 65)⟩,⟨Z929,(R (R Z4755 u8 8) u72 72),Z929,Z929⟩,⟨(R u91 Z1585 91),Z5860,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2832 u39 39) u53 53),Z7070,(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4028 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1092,(R (R Z4853 u8 8) u72 72),Z1092,Z1092⟩,⟨(R u121 Z2109 121),(R (R Z6560 u34 34) u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7250 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z589,Z4250,Z589,Z589⟩,⟨Z1194,(R Z5047 u120 120),Z1194,Z1194⟩,⟨(R u112 Z2409 112),Z6794,(R u112 Z2409 112),(R u112 Z2409 112)⟩,⟨Z3245,(R Z7383 u77 77),Z3245,Z3245⟩⟩,⟨⟨Z733,Z4510,Z733,Z733⟩,⟨(R u91 Z1391 91),Z5266,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2632,Z6934,Z2632,Z2632⟩,⟨Z3446,(R (R Z7526 u34 34) u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R (R Z7761 u34 34) u98 98),(R u1 Z43 1)⟩,⟨(R u91 Z977 91),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1642,(R (R Z6130 u34 34) u98 98),Z1642,Z1642⟩,⟨Z2872,(R (R Z7108 u34 34) u98 98),Z2872,Z2872⟩⟩,⟨⟨(R Z455 u77 77),Z4068,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1108,(R (R Z4896 u8 8) u72 72),Z1108,Z1108⟩,⟨Z2194,Z6680,Z2194,Z2194⟩,⟨Z3093,Z7282,Z3093,Z3093⟩⟩,⟨⟨Z613,Z4316,Z613,Z613⟩,⟨(R Z1222 u8 8),Z5082,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u112 (R u104 Z2469 104) 112),(R (R Z6839 u34 34) u98 98),(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,⟨Z3275,(R (R Z7413 u34 34) u98 98),Z3275,Z3275⟩⟩,⟨⟨Z778,(R Z4606 u120 120),Z778,Z778⟩,⟨(R u91 Z1425 91),(R Z5412 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2662,Z6979,Z2662,Z2662⟩,⟨Z3521,Z7571,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,Z7788,(R u65 Z117 65)⟩,⟨Z1015,(R (R Z4800 u8 8) u72 72),Z1015,Z1015⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),(R Z6284 u77 77),(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,⟨(R u121 Z2934 121),Z7158,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z498,Z4132,Z498,Z498⟩,⟨Z1137,Z4918,Z1137,Z1137⟩,⟨(R u112 Z2256 112),Z6736,(R u112 Z2256 112),(R u112 Z2256 112)⟩,⟨(R u121 Z3143 121),(R (R (R Z7310 u34 34) u77 77) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z676,Z4386,Z676,Z676⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5111 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2519 121),Z6870,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3321,(R (R Z7448 u34 34) u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u112 Z816 112),Z4692,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R u30 Z1502 30),Z5557,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u101 Z2729 101),Z7017,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3579,Z7616,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z3988 u8 8) u72 72),Z7832,(R u100 Z182 100)⟩,⟨Z1039,(R (R Z4827 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u100 (R Z1868 u98 98) 100),Z6424,(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,⟨(R u57 Z2951 57),Z7196,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4176 u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1173,Z4980,Z1173,Z1173⟩,⟨Z2329,(R Z6766 u77 77),Z2329,Z2329⟩,⟨Z3187,(R (R (R Z7355 u34 34) u77 77) u98 98),Z3187,Z3187⟩⟩,⟨⟨Z708,(R Z4454 u120 120),Z708,Z708⟩,⟨(R u27 Z1364 27),(R Z5161 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2580,Z6911,Z2580,Z2580⟩,⟨Z3382,Z7476,Z3382,Z3382⟩⟩,⟨⟨Z904,(R (R Z4736 u8 8) u72 72),Z904,Z904⟩,⟨(R u30 Z1520 30),Z5696,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2784,Z7044,Z2784,Z2784⟩,⟨Z3651,(R (R Z7649 u34 34) u98 98),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,Z7669,(R u1 Z6 1)⟩,⟨Z910,(R (R Z4743 u8 8) u72 72),Z910,Z910⟩,⟨(R u27 Z1554 27),(R Z5747 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7053 u77 77),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z3998 u8 8) u72 72),Z7841,(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1063 u5 5),(R (R Z4836 u8 8) u72 72),(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u101 Z1903 101),(R (R Z6534 u34 34) u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2973 121),Z7201,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4186,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1180,Z4989,Z1180,Z1180⟩,⟨Z2361,(R Z6774 u77 77),Z2361,Z2361⟩,⟨Z3205,(R (R (R Z7360 u34 34) u77 77) u98 98),Z3205,Z3205⟩⟩,⟨⟨(R (R Z720 u77 77) u94 94),Z4468,(R (R Z720 u77 77) u94 94),(R (R Z720 u77 77) u94 94)⟩,⟨(R u91 Z1379 91),Z5181,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2591 u98 98),(R Z6919 u77 77),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3390,Z7487,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R (R Z7750 u34 34) u98 98),(R u65 Z30 65)⟩,⟨Z934,(R (R Z4763 u8 8) u72 72),Z934,Z934⟩,⟨(R u91 Z1596 91),(R Z5871 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7079,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4038 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u30 Z1097 30),(R (R Z4858 u8 8) u72 72),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2140,Z6580,Z2140,Z2140⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7255 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z596,Z4270,Z596,Z596⟩,⟨Z1199,Z5060,Z1199,Z1199⟩,⟨(R u112 Z2418 112),Z6806,(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨Z3259,(R Z7389 u77 77),Z3259,Z3259⟩⟩,⟨⟨Z759,Z4524,Z759,Z759⟩,⟨(R u27 Z1396 27),Z5364,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2645,Z6942,Z2645,Z2645⟩,⟨Z3471,Z7532,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R (R Z7766 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z989,(R (R Z4785 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1653 u94 94),Z6150,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2882 u40 40),(R (R Z7130 u34 34) u98 98),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z478,Z4088,Z478,Z478⟩,⟨(R u30 Z1113 30),(R (R Z4902 u8 8) u72 72),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2222,Z6708,Z2222,Z2222⟩,⟨Z3102,Z7290,Z3102,Z3102⟩⟩,⟨⟨Z621,Z4348,Z621,Z621⟩,⟨(R Z1227 u8 8),Z5088,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u112 Z2474 112),(R (R Z6845 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3291,Z7419,Z3291,Z3291⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z4620,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u91 Z1430 91),Z5432,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2675,(R (R Z6997 u34 34) u98 98),Z2675,Z2675⟩,⟨Z3545,(R (R Z7592 u34 34) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,Z7796,(R u65 Z129 65)⟩,⟨Z1026,(R (R (R Z4809 u8 8) u72 72) u120 120),Z1026,Z1026⟩,⟨Z1811,Z6321,Z1811,Z1811⟩,⟨(R u121 Z2940 121),(R Z7173 u77 77),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z507,Z4142,Z507,Z507⟩,⟨(R Z1145 u94 94),Z4935,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2265,Z6744,Z2265,Z2265⟩,⟨Z3158,(R Z7323 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R u30 Z681 30),(R Z4408 u120 120),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5127,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2537,Z6886,Z2537,Z2537⟩,⟨Z3341,Z7454,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z836 1),(R Z4712 u120 120),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u30 Z1507 30),Z5596,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u101 Z2740 101),Z7025,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3604,Z7623,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3750,Z7674,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z918,(R (R Z4748 u8 8) u72 72),Z918,Z918⟩,⟨(R u27 Z1565 27),Z5814,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2811,(R (R (R Z7058 u34 34) u77 77) u98 98),Z2811,Z2811⟩⟩,⟨⟨Z290,(R (R Z4006 u8 8) u72 72),Z7850,Z290⟩,⟨(R (R Z1068 u5 5) u53 53),(R (R Z4843 u8 8) u72 72),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u38 (R u37 Z1915 37) 38),(R (R Z6546 u34 34) u98 98),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u121 Z2977 121),Z7210,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z570,Z4222,Z570,Z570⟩,⟨Z1184,Z5003,Z1184,Z1184⟩,⟨(R Z2380 u102 102),(R (R Z6783 u34 34) u98 98),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3209 u94 94),(R Z7366 u77 77),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z724,Z4496,Z724,Z724⟩,⟨(R u91 Z1383 91),(R Z5187 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2600,(R Z6926 u77 77),Z2600,Z2600⟩,⟨Z3417,(R (R Z7502 u34 34) u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,(R (R Z7754 u34 34) u98 98),(R u65 Z34 65)⟩,⟨(R u27 Z945 27),(R (R Z4767 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u30 Z1620 30),Z6004,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2860,Z7086,Z2860,Z2860⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4046 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1101,(R (R Z4881 u8 8) u72 72),Z1101,Z1101⟩,⟨(R Z2164 u98 98),Z6633,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨Z3069,Z7272,Z3069,Z3069⟩⟩,⟨⟨Z604,Z4296,Z604,Z604⟩,⟨Z1205,Z5065,Z1205,Z1205⟩,⟨(R u112 Z2462 112),Z6814,(R u112 Z2462 112),(R u112 Z2462 112)⟩,⟨Z3264,(R Z7394 u77 77),Z3264,Z3264⟩⟩,⟨⟨(R Z771 u77 77),(R Z4540 u120 120),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u27 Z1402 27),Z5392,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2649,(R (R Z6949 u34 34) u98 98),Z2649,Z2649⟩,⟨Z3491,Z7549,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,Z7778,(R u1 Z89 1)⟩,⟨Z1001,(R (R Z4793 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1657,Z6224,Z1657,Z1657⟩,⟨(R u57 Z2916 57),(R (R Z7134 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z484,Z4110,Z484,Z484⟩,⟨Z1124,Z4908,Z1124,Z1124⟩,⟨Z2233,(R (R Z6721 u34 34) u98 98),Z2233,Z2233⟩,⟨(R u57 Z3112 57),(R (R (R Z7297 u34 34) u77 77) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4362,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1238,Z5097,Z1238,Z1238⟩,⟨(R u112 (R u104 Z2478 104) 112),Z6851,(R u112 (R u104 Z2478 104) 112),(R u112 (R u104 Z2478 104) 112)⟩,⟨(R u112 Z3300 112),(R (R Z7424 u34 34) u98 98),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z4638,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨Z1473,Z5452,Z1473,Z1473⟩,⟨Z2682,Z7002,Z2682,Z2682⟩,⟨Z3563,(R (R Z7596 u34 34) u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z3974 u8 8) u72 72),Z7822,(R Z162 u8 8)⟩,⟨Z1031,(R (R Z4814 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z6364 u34 34) u98 98),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u121 Z2944 121),(R Z7182 u77 77),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z511,Z4154,Z511,Z511⟩,⟨Z1151,(R Z4948 u120 120),Z1151,Z1151⟩,⟨(R u100 Z2269 100),Z6751,(R u100 Z2269 100),(R u100 Z2269 100)⟩,⟨Z3172,(R Z7330 u77 77),Z3172,Z3172⟩⟩,⟨⟨(R u30 Z685 30),Z4424,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨Z1347,Z5135,Z1347,Z1347⟩,⟨Z2563,Z6895,Z2563,Z2563⟩,⟨Z3355,Z7469,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z868 65),Z4724,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u30 Z1511 30),Z5622,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2748,Z7030,Z2748,Z2748⟩,⟨Z3619,Z7629,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3755,(R (R Z7735 u34 34) u98 98),(R u65 Z22 65)⟩,⟨Z926,(R (R Z4752 u8 8) u72 72),Z926,Z926⟩,⟨(R u27 Z1572 27),(R Z5853 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2827 u39 39) u53 53),(R Z7067 u77 77),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4018 u8 8) u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1081,(R (R Z4848 u8 8) u72 72),Z1081,Z1081⟩,⟨(R u121 Z2096 121),(R (R Z6554 u34 34) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2981 121),Z7231,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z582,Z4242,Z582,Z582⟩,⟨Z1189,(R Z5025 u120 120),Z1189,Z1189⟩,⟨(R (R (R Z2404 u39 39) u45 45) u48 48),Z6789,(R (R (R Z2404 u39 39) u45 45) u48 48),(R (R (R Z2404 u39 39) u45 45) u48 48)⟩,⟨Z3233,(R Z7379 u77 77),Z3233,Z3233⟩⟩,⟨⟨Z728,Z4504,Z728,Z728⟩,⟨(R u91 Z1388 91),Z5192,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2621,(R Z6930 u77 77),Z2621,Z2621⟩,⟨Z3441,(R (R Z7522 u34 34) u98 98),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R (R Z7758 u34 34) u98 98),(R u1 Z38 1)⟩,⟨(R u91 Z970 91),(R (R Z4773 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1631,Z6088,Z1631,Z1631⟩,⟨Z2866,Z7100,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z424 1),Z4056,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1105,(R (R Z4892 u8 8) u72 72),Z1105,Z1105⟩,⟨(R Z2169 u98 98),Z6662,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨Z3076,Z7277,Z3076,Z3076⟩⟩,⟨⟨Z609,Z4308,Z609,Z609⟩,⟨Z1214,Z5074,Z1214,Z1214⟩,⟨(R u112 (R u104 Z2466 104) 112),Z6823,(R u112 (R u104 Z2466 104) 112),(R u112 (R u104 Z2466 104) 112)⟩,⟨Z3269,Z7404,Z3269,Z3269⟩⟩,⟨⟨Z775,Z4550,Z775,Z775⟩,⟨(R u91 Z1422 91),Z5406,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2656,Z6964,Z2656,Z2656⟩,⟨Z3512,Z7558,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,Z7784,(R u1 Z101 1)⟩,⟨Z1008,(R (R Z4797 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6256 u34 34) u77 77) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2931 121),Z7152,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z491,Z4126,Z491,Z491⟩,⟨Z1131,Z4915,Z1131,Z1131⟩,⟨(R u112 Z2250 112),Z6733,(R u112 Z2250 112),(R u112 Z2250 112)⟩,⟨(R u121 Z3137 121),(R Z7304 u77 77),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z673,Z4376,Z673,Z673⟩,⟨(R (R Z1252 u72 72) u120 120),Z5101,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2488,Z6866,Z2488,Z2488⟩,⟨(R u112 Z3309 112),(R (R Z7444 u34 34) u98 98),(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩,⟨⟨(R u112 Z810 112),(R Z4680 u120 120),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R (R Z1498 u77 77) u94 94),Z5485,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R u100 Z2689 100),Z7007,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3572,Z7612,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z3982 u8 8) u72 72),Z7828,(R (R Z166 u8 8) u36 36)⟩,⟨Z1036,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1036,Z1036⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z6412 u34 34) u98 98),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u57 Z2948 57),Z7190,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4168,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1164,Z4957,Z1164,Z1164⟩,⟨(R u101 Z2313 101),Z6760,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u30 Z3178 30),(R Z7338 u77 77),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z689,Z4436,Z689,Z689⟩,⟨(R Z1356 u94 94),Z5146,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2571,Z6902,Z2571,Z2571⟩,⟨Z3375,Z7473,Z3375,Z3375⟩⟩,⟨⟨Z894,(R (R Z4733 u8 8) u72 72),Z894,Z894⟩,⟨(R u30 Z1517 30),Z5661,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2768,Z7039,Z2768,Z2768⟩,⟨Z3645,(R (R Z7646 u34 34) u98 98),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R (R Z7739 u34 34) u98 98),(R u65 Z26 65)⟩,⟨Z930,(R (R Z4757 u8 8) u72 72),Z930,Z930⟩,⟨(R u91 Z1586 91),(R Z5863 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2845,(R (R Z7072 u34 34) u98 98),Z2845,Z2845⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4030 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1093,(R (R Z4854 u8 8) u72 72),Z1093,Z1093⟩,⟨Z2112,(R (R Z6562 u34 34) u98 98),Z2112,Z2112⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7251 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z590,Z4260,Z590,Z590⟩,⟨Z1195,Z5048,Z1195,Z1195⟩,⟨(R u112 Z2411 112),(R (R Z6796 u34 34) u98 98),(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨Z3246,(R Z7384 u77 77),Z3246,Z3246⟩⟩,⟨⟨Z737,Z4512,Z737,Z737⟩,⟨(R u91 Z1392 91),(R Z5307 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2639,(R (R Z6936 u34 34) u98 98),Z2639,Z2639⟩,⟨Z3447,(R (R Z7527 u34 34) u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R (R Z7762 u34 34) u98 98),(R u65 Z62 65)⟩,⟨(R u91 Z979 91),(R (R Z4781 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1649,(R (R Z6132 u34 34) u98 98),Z1649,Z1649⟩,⟨Z2874,Z7111,Z2874,Z2874⟩⟩,⟨⟨Z459,Z4070,Z459,Z459⟩,⟨(R u30 Z1109 30),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2217,Z6696,Z2217,Z2217⟩,⟨Z3094,Z7283,Z3094,Z3094⟩⟩,⟨⟨Z614,Z4320,Z614,Z614⟩,⟨Z1223,Z5083,Z1223,Z1223⟩,⟨(R u112 (R u104 Z2470 104) 112),(R (R Z6841 u34 34) u98 98),(R u112 (R u104 Z2470 104) 112),(R u112 (R u104 Z2470 104) 112)⟩,⟨Z3277,Z7414,Z3277,Z3277⟩⟩,⟨⟨Z780,(R Z4608 u120 120),Z780,Z780⟩,⟨(R u91 Z1426 91),(R Z5414 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2665,(R (R Z6992 u34 34) u98 98),Z2665,Z2665⟩,⟨Z3522,Z7575,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,Z7790,(R u65 Z118 65)⟩,⟨Z1016,(R (R Z4801 u8 8) u72 72),Z1016,Z1016⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R Z6309 u34 34) u98 98),(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,⟨(R u121 Z2935 121),Z7160,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z499,Z4134,Z499,Z499⟩,⟨Z1140,Z4921,Z1140,Z1140⟩,⟨(R u100 Z2258 100),(R (R Z6738 u34 34) u98 98),(R u100 Z2258 100),(R u100 Z2258 100)⟩,⟨(R u121 Z3144 121),(R Z7311 u77 77),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u30 Z677 30),Z4388,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5113,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2523 121),Z6871,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3326,(R (R Z7449 u34 34) u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u112 Z819 112),(R Z4696 u120 120),(R u112 Z819 112),(R u112 Z819 112)⟩,⟨(R u30 Z1503 30),Z5558,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u101 Z2732 101),Z7019,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3589,Z7617,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z3990 u8 8) u72 72),Z7833,(R u100 Z183 100)⟩,⟨Z1040,(R (R Z4829 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1898 101),(R (R Z6454 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2952 57),Z7197,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4178,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1175,Z4982,Z1175,Z1175⟩,⟨(R (R Z2352 u45 45) u48 48),(R Z6767 u77 77),(R (R Z2352 u45 45) u48 48),(R (R Z2352 u45 45) u48 48)⟩,⟨Z3192,(R (R (R Z7356 u34 34) u77 77) u98 98),Z3192,Z3192⟩⟩,⟨⟨Z712,(R Z4456 u120 120),Z712,Z712⟩,⟨(R u27 Z1371 27),Z5162,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2585,Z6912,Z2585,Z2585⟩,⟨Z3384,Z7477,Z3384,Z3384⟩⟩,⟨⟨Z905,(R (R Z4738 u8 8) u72 72),Z905,Z905⟩,⟨(R u30 Z1521 30),(R Z5721 u120 120),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2786,Z7046,Z2786,Z2786⟩,⟨Z3708,(R (R Z7650 u34 34) u98 98),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3742,Z7670,(R u1 Z9 1)⟩,⟨Z911,(R (R Z4745 u8 8) u72 72),Z911,Z911⟩,⟨(R u27 Z1558 27),Z5750,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z7054 u77 77),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),(R (R Z4000 u8 8) u72 72),Z7843,(R u101 (R u65 Z239 65) 101)⟩,⟨(R (R Z1065 u5 5) u53 53),(R (R Z4837 u8 8) u72 72),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z6536 u34 34) u98 98),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u121 Z2974 121),(R (R Z7205 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4202,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1181,Z4990,Z1181,Z1181⟩,⟨(R u112 Z2367 112),(R Z6775 u77 77),(R u112 Z2367 112),(R u112 Z2367 112)⟩,⟨(R Z3206 u94 94),(R (R (R Z7361 u34 34) u77 77) u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R (R Z721 u77 77) u94 94),Z4470,(R (R Z721 u77 77) u94 94),(R (R Z721 u77 77) u94 94)⟩,⟨(R u91 Z1380 91),Z5182,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2592 u98 98),(R Z6920 u77 77),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3412,(R (R Z7491 u34 34) u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R (R Z7751 u34 34) u98 98),(R u65 Z31 65)⟩,⟨Z935,(R (R (R Z4764 u8 8) u72 72) u120 120),Z935,Z935⟩,⟨(R u91 Z1597 91),(R (R Z5990 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7082,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4040 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1098,(R (R Z4873 u8 8) u72 72),Z1098,Z1098⟩,⟨(R Z2141 u34 34),Z6592,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7256 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z598,Z4272,Z598,Z598⟩,⟨Z1200,Z5061,Z1200,Z1200⟩,⟨Z2420,(R (R Z6808 u34 34) u98 98),Z2420,Z2420⟩,⟨Z3260,(R Z7390 u77 77),Z3260,Z3260⟩⟩,⟨⟨Z760,Z4530,Z760,Z760⟩,⟨(R u27 Z1398 27),Z5365,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2646,Z6943,Z2646,Z2646⟩,⟨Z3472,Z7533,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R (R Z7767 u34 34) u98 98),(R u65 Z69 65)⟩,⟨Z992,(R (R Z4786 u8 8) u72 72),Z992,Z992⟩,⟨(R Z1654 u94 94),(R (R Z6194 u34 34) u98 98),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2884 u40 40),(R (R Z7131 u34 34) u98 98),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z480,Z4104,Z480,Z480⟩,⟨Z1114,(R (R Z4903 u8 8) u72 72),Z1114,Z1114⟩,⟨Z2223,Z6714,Z2223,Z2223⟩,⟨Z3103,Z7291,Z3103,Z3103⟩⟩,⟨⟨(R Z639 u5 5),Z4352,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1228,Z5090,Z1228,Z1228⟩,⟨(R u112 (R u104 Z2475 104) 112),(R (R Z6846 u34 34) u98 98),(R u112 (R u104 Z2475 104) 112),(R u112 (R u104 Z2475 104) 112)⟩,⟨(R u112 Z3293 112),Z7420,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R Z800 u48 48),Z4632,(R Z800 u48 48),(R Z800 u48 48)⟩,⟨Z1447,Z5434,Z1447,Z1447⟩,⟨(R u100 Z2676 100),(R (R Z6998 u34 34) u98 98),(R u100 Z2676 100),(R u100 Z2676 100)⟩,⟨Z3546,(R (R Z7593 u34 34) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,Z7818,(R u65 Z130 65)⟩,⟨Z1027,(R (R Z4810 u8 8) u72 72),Z1027,Z1027⟩,⟨(R Z1817 u103 103),Z6322,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2941 121),(R Z7176 u77 77),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z508,Z4144,Z508,Z508⟩,⟨(R Z1146 u94 94),Z4941,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u112 (R u100 Z2266 100) 112),(R Z6748 u77 77),(R u112 (R u100 Z2266 100) 112),(R u112 (R u100 Z2266 100) 112)⟩,⟨(R u30 Z3162 30),(R Z7325 u77 77),(R u30 Z3162 30),(R u30 Z3162 30)⟩⟩,⟨⟨Z682,Z4412,Z682,Z682⟩,⟨Z1307,Z5129,Z1307,Z1307⟩,⟨Z2541,(R (R Z6891 u34 34) u98 98),Z2541,Z2541⟩,⟨Z3351,Z7455,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z859 65),(R Z4716 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u30 Z1508 30),Z5599,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u101 Z2742 101),Z7026,(R u101 Z2742 101),(R u101 Z2742 101)⟩,⟨Z3613,Z7624,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,Z7675,(R u65 Z19 65)⟩,⟨Z920,(R (R Z4749 u8 8) u72 72),Z920,Z920⟩,⟨(R u27 Z1566 27),Z5816,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2813,(R Z7061 u77 77),Z2813,Z2813⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4008 u8 8) u72 72),Z7851,(R Z294 u72 72)⟩,⟨Z1069,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1069,Z1069⟩,⟨Z2064,(R (R Z6548 u34 34) u98 98),Z2064,Z2064⟩,⟨(R u121 Z2978 121),Z7215,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z576,Z4224,Z576,Z576⟩,⟨Z1186,(R Z5008 u120 120),Z1186,Z1186⟩,⟨Z2382,Z6786,Z2382,Z2382⟩,⟨(R Z3210 u94 94),(R Z7367 u77 77),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z725,(R Z4498 u120 120),Z725,Z725⟩,⟨(R u91 Z1384 91),(R Z5188 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2606,(R Z6927 u77 77),Z2606,Z2606⟩,⟨Z3418,Z7505,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3820,(R (R Z7755 u34 34) u98 98),Z35⟩,⟨(R u27 Z954 27),(R (R Z4768 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u30 Z1621 30),(R (R Z6062 u34 34) u98 98),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2861,Z7090,Z2861,Z2861⟩⟩,⟨⟨Z406,(R (R Z4048 u8 8) u72 72),Z406,Z406⟩,⟨Z1102,(R (R Z4889 u8 8) u72 72),Z1102,Z1102⟩,⟨(R Z2165 u98 98),Z6640,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨Z3073,Z7274,Z3073,Z3073⟩⟩,⟨⟨Z605,(R Z4298 u120 120),Z605,Z605⟩,⟨Z1206,Z5067,Z1206,Z1206⟩,⟨(R u112 (R u104 Z2463 104) 112),Z6816,(R u112 (R u104 Z2463 104) 112),(R u112 (R u104 Z2463 104) 112)⟩,⟨Z3265,(R Z7395 u77 77),Z3265,Z3265⟩⟩,⟨⟨(R Z772 u77 77),Z4542,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u27 Z1403 27),Z5403,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2651,Z6956,Z2651,Z2651⟩,⟨Z3493,Z7550,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,Z7779,(R u1 Z90 1)⟩,⟨Z1002,(R (R Z4794 u8 8) u72 72),Z1002,Z1002⟩,⟨(R Z1658 u94 94),Z6230,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2923 57),(R (R Z7135 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z485,Z4112,Z485,Z485⟩,⟨Z1125,Z4909,Z1125,Z1125⟩,⟨Z2239,Z6722,Z2239,Z2239⟩,⟨(R u57 Z3118 57),(R Z7300 u77 77),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4364,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R Z1249 u120 120),(R Z5098 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u112 (R u104 Z2479 104) 112),Z6863,(R u112 (R u104 Z2479 104) 112),(R u112 (R u104 Z2479 104) 112)⟩,⟨(R u112 Z3302 112),Z7427,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z804,Z4648,Z804,Z804⟩,⟨(R (R Z1494 u77 77) u94 94),Z5462,(R (R Z1494 u77 77) u94 94),(R (R Z1494 u77 77) u94 94)⟩,⟨(R u100 Z2683 100),Z7003,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3564,Z7598,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z3976 u8 8) u72 72),Z7824,(R (R Z163 u8 8) u36 36)⟩,⟨Z1032,(R (R Z4815 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u100 Z1853 100),Z6374,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2945 121),(R Z7183 u77 77),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,⟨Z1152,Z4949,Z1152,Z1152⟩,⟨(R u101 Z2304 101),Z6752,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u30 Z3173 30),(R (R (R Z7333 u34 34) u77 77) u98 98),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z686,Z4426,Z686,Z686⟩,⟨Z1353,Z5136,Z1353,Z1353⟩,⟨(R Z2564 u34 34),Z6896,(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3357,Z7470,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z875 65),Z4726,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u30 Z1512 30),Z5623,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2753,Z7033,Z2753,Z2753⟩,⟨Z3620,Z7631,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R (R Z7736 u34 34) u98 98),(R u65 Z23 65)⟩,⟨Z927,(R (R Z4753 u8 8) u72 72),Z927,Z927⟩,⟨(R u91 Z1580 91),Z5854,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2829 u39 39) u53 53),Z7068,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4020 u8 8) u72 72),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1089,(R (R Z4850 u8 8) u72 72),Z1089,Z1089⟩,⟨(R u121 Z2102 121),(R (R Z6556 u34 34) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2982 121),Z7232,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z583,Z4244,Z583,Z583⟩,⟨Z1190,Z5034,Z1190,Z1190⟩,⟨(R (R (R Z2406 u39 39) u45 45) u48 48),Z6790,(R (R (R Z2406 u39 39) u45 45) u48 48),(R (R (R Z2406 u39 39) u45 45) u48 48)⟩,⟨Z3234,(R Z7380 u77 77),Z3234,Z3234⟩⟩,⟨⟨Z729,Z4506,Z729,Z729⟩,⟨(R u91 Z1389 91),Z5202,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2626,(R Z6931 u77 77),Z2626,Z2626⟩,⟨Z3443,(R (R Z7524 u34 34) u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R (R Z7759 u34 34) u98 98),(R u1 Z40 1)⟩,⟨(R u91 Z971 91),(R (R Z4776 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1640,Z6090,Z1640,Z1640⟩,⟨Z2868,Z7101,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z434 65),Z4058,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1106 30),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2175,Z6663,Z2175,Z2175⟩,⟨Z3077,Z7278,Z3077,Z3077⟩⟩,⟨⟨Z610,Z4310,Z610,Z610⟩,⟨Z1216,Z5076,Z1216,Z1216⟩,⟨(R u112 Z2467 112),Z6826,(R u112 Z2467 112),(R u112 Z2467 112)⟩,⟨Z3271,Z7405,Z3271,Z3271⟩⟩,⟨⟨(R Z776 u77 77),Z4552,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u91 Z1423 91),(R Z5408 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2658,(R (R Z6972 u34 34) u98 98),Z2658,Z2658⟩,⟨Z3517,Z7565,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,Z7786,(R u65 Z115 65)⟩,⟨Z1011,(R (R Z4798 u8 8) u72 72),Z1011,Z1011⟩,⟨Z1765,(R Z6268 u77 77),Z1765,Z1765⟩,⟨(R u121 Z2932 121),Z7153,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z496,Z4128,Z496,Z496⟩,⟨Z1133,Z4916,Z1133,Z1133⟩,⟨Z2253,Z6734,Z2253,Z2253⟩,⟨(R u121 Z3138 121),(R Z7305 u77 77),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u30 Z674 30),Z4378,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5103,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u57 Z2490 57),Z6867,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3312 u120 120),(R (R Z7446 u34 34) u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u112 Z813 112),Z4684,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R Z1499 u77 77),(R Z5495 u120 120),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u100 Z2693 100),Z7008,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3574,Z7614,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z3984 u8 8) u72 72),Z7830,(R (R Z167 u8 8) u36 36)⟩,⟨Z1037,(R (R Z4824 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6421,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u57 Z2949 57),(R (R Z7192 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4172,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1167,Z4958,Z1167,Z1167⟩,⟨(R u101 Z2316 101),Z6761,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3179,(R Z7340 u77 77),Z3179,Z3179⟩⟩,⟨⟨(R u30 Z690 30),Z4448,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1357,Z5157,Z1357,Z1357⟩,⟨Z2574,(R (R Z6907 u34 34) u98 98),Z2574,Z2574⟩,⟨Z3376,Z7474,Z3376,Z3376⟩⟩,⟨⟨Z896,(R (R Z4734 u8 8) u72 72),Z896,Z896⟩,⟨(R u30 Z1518 30),Z5677,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2771,Z7040,Z2771,Z2771⟩,⟨Z3647,(R (R Z7647 u34 34) u98 98),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,(R (R Z7740 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z931,(R (R Z4759 u8 8) u72 72),Z931,Z931⟩,⟨(R u91 Z1590 91),(R Z5865 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2847,Z7075,Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4032 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1094,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1094,Z1094⟩,⟨Z2117,(R (R Z6564 u34 34) u98 98),Z2117,Z2117⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7252 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z591,Z4262,Z591,Z591⟩,⟨Z1196,(R Z5051 u120 120),Z1196,Z1196⟩,⟨(R u112 Z2412 112),Z6799,(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨Z3251,(R Z7386 u77 77),Z3251,Z3251⟩⟩,⟨⟨Z739,Z4518,Z739,Z739⟩,⟨(R u91 Z1393 91),Z5313,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2641,Z6939,Z2641,Z2641⟩,⟨Z3449,(R (R Z7528 u34 34) u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R (R Z7763 u34 34) u98 98),(R u65 Z63 65)⟩,⟨(R u91 Z980 91),(R (R Z4782 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1650,Z6141,Z1650,Z1650⟩,⟨Z2877,Z7112,Z2877,Z2877⟩⟩,⟨⟨Z471,Z4078,Z471,Z471⟩,⟨(R u30 Z1110 30),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2219,Z6698,Z2219,Z2219⟩,⟨Z3099,Z7284,Z3099,Z3099⟩⟩,⟨⟨Z615,Z4322,Z615,Z615⟩,⟨(R Z1224 u8 8),(R Z5084 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u112 Z2471 112),(R (R Z6842 u34 34) u98 98),(R u112 Z2471 112),(R u112 Z2471 112)⟩,⟨Z3279,Z7416,Z3279,Z3279⟩⟩,⟨⟨Z783,Z4610,Z783,Z783⟩,⟨(R u91 Z1427 91),Z5419,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2670 u36 36),(R (R Z6994 u34 34) u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3524,(R (R Z7588 u34 34) u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,Z7791,(R u65 Z125 65)⟩,⟨Z1018,(R (R Z4802 u8 8) u72 72),Z1018,Z1018⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z6310 u34 34) u98 98),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u121 Z2936 121),Z7164,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z501,Z4136,Z501,Z501⟩,⟨(R Z1142 u94 94),Z4924,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u112 (R u100 Z2260 100) 112),Z6739,(R u112 (R u100 Z2260 100) 112),(R u112 (R u100 Z2260 100) 112)⟩,⟨(R u121 Z3149 121),(R Z7315 u77 77),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z678,Z4400,Z678,Z678⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5115,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2525 121),Z6872,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3331,(R (R Z7450 u34 34) u98 98),Z3331,Z3331⟩⟩,⟨⟨(R u112 Z822 112),Z4700,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R u30 Z1504 30),Z5578,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u101 Z2734 101),Z7020,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3598,Z7618,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z3992 u8 8) u72 72),Z7834,(R u100 Z187 100)⟩,⟨Z1041,(R (R Z4832 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u101 Z1899 101),(R (R Z6456 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2953 57),Z7198,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4180,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1176,Z4985,Z1176,Z1176⟩,⟨(R u112 Z2356 112),(R (R (R Z6769 u34 34) u77 77) u98 98),(R u112 Z2356 112),(R u112 Z2356 112)⟩,⟨Z3195,(R (R (R Z7357 u34 34) u77 77) u98 98),Z3195,Z3195⟩⟩,⟨⟨Z715,Z4458,Z715,Z715⟩,⟨(R u27 Z1374 27),Z5163,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2588 u98 98),Z6915,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3385,Z7478,Z3385,Z3385⟩⟩,⟨⟨Z906,(R (R Z4739 u8 8) u72 72),Z906,Z906⟩,⟨(R u30 Z1524 30),Z5723,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2788,Z7047,Z2788,Z2788⟩,⟨Z3716,(R (R Z7651 u34 34) u98 98),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33735 ok33735)
