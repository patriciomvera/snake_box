import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s23569 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783712106397941788) (lf 57349) (lf 57349)) (node (lf 11342766215) (lf 1116994971833925690) (lf 11342766215) (lf 11342766215)) (node (lf 1646789) (lf 98417297588260) (lf 1646789) (lf 1646789)) (lf 16443547861)) (node (node (lf 9740205152082650513412) (lf 878307492130979886) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466419) (lf 7822320292945868685340) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 90169349013516) (lf 134705007206597) (lf 134705007206597)) (lf 3162371)) (node (node (lf 117108525670547) (lf 963880284506996808) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622825) (lf 8486529186987256873000) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 738671710131486740) (lf 123709890928797) (lf 123709890928797)) (lf 3359035)) (node (node (lf 86322065875085) (lf 1135043454868357240) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228243487) (lf 8486529204579442917448) (lf 4228243487) (lf 4228243487)) (node (lf 6913040425) (lf 7305757420083579682852) (lf 6913040425) (lf 6913040425)) (lf 3187075))) (node (node (node (lf 1335431) (lf 864777999202385950) (lf 1335431) (lf 1335431)) (node (lf 101166412513444) (lf 1144031962760986710) (lf 101166412513444) (lf 101166412513444)) (node (lf 1794187) (lf 76974940848136) (lf 1794187) (lf 1794187)) (lf 8523849851)) (node (node (lf 7379454317793767399556) (lf 954862086377865268) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103916265447573) (lf 9372080982320913285148) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711868629) (lf 990868890009862156) (lf 16711868629) (lf 16711868629)) (lf 3260685)) (node (node (lf 5838725143) (lf 1008922874092453972) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311931) (lf 8486313016404165951532) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658223678075989245982) (lf 122056126218266) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3293509)) (node (node (lf 52228882915343) (lf 837755302262030364) (lf 52228882915343) (lf 52228882915343)) (node (lf 11806208975238779568176) (lf 666607519627640840) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925293) (lf 990895279497248828) (lf 1925293) (lf 1925293)) (lf 95667176431662))) (node (node (node (lf 2483200005) (lf 878300894658461736) (lf 2483200005) (lf 2483200005)) (node (lf 3020201997) (lf 6420223628153316507676) (lf 3020201997) (lf 3020201997)) (node (lf 1843407) (lf 8117233999950018412552) (lf 1843407) (lf 1843407)) (lf 70926889361469)) (node (node (lf 1216014782356905990) (lf 900822189384204346) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1515687) (lf 9297933724652820332584) (lf 1515687) (lf 1515687)) (node (lf 16711950489) (lf 90169483231246) (lf 16711950489) (lf 16711950489)) (lf 3195163)) (node (node (lf 12416393365) (lf 1035945571368353878) (lf 12416393365) (lf 12416393365)) (node (lf 106115557187765) (lf 9298276000423524368428) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329693) (lf 12616958000) (lf 70925010329693) (lf 70925010329693)) (lf 3408215)) (node (node (lf 1351717) (lf 783718703803252776) (lf 1351717) (lf 1351717)) (node (lf 1859779) (lf 1112510063635562508) (lf 1859779) (lf 1859779)) (lf 111830139851395718072385586) (lf 136352529252472))) (node (node (node (lf 1543577607) (lf 1144006673658003496) (lf 1543577607) (lf 1543577607)) (node (lf 104465350049934) (lf 9371720694350722990108) (lf 104465350049934) (lf 104465350049934)) (node (lf 12544308438262509879364) (lf 990866690986606600) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 115457138711704186634747966)) (node (node (lf 1812111379) (lf 963877535526600768) (lf 1812111379) (lf 1812111379)) (node (lf 3825639449) (lf 9150449844055423057960) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 84672327663636) (lf 14967070931) (lf 14967070931)) (lf 3309867)) (node (node (lf 8043618172539944263818) (lf 1144037459983581280) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103915996946589) (lf 8265042170506912530496) (lf 103915996946589) (lf 103915996946589)) (node (lf 125909316706469) (lf 13154238532) (lf 125909316706469) (lf 125909316706469)) (lf 3260783)) (node (node (lf 125906229469349) (lf 1035922481959714860) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023060679) (lf 1112511164086730778) (lf 127008023060679) (lf 127008023060679)) (lf 8389599349) (lf 963853892469833752)))) (node (node (node (node (lf 548871) (lf 878307490923020316) (lf 548871) (lf 548871)) (node (lf 15503581351) (lf 1035933477075992640) (lf 15503581351) (lf 15503581351)) (node (lf 876623) (lf 135804450734128) (lf 876623) (lf 876623)) (lf 1040503)) (node (node (lf 84122371432583) (lf 1008901983371526190) (lf 84122371432583) (lf 84122371432583)) (node (lf 417811) (lf 9150485866255372320796) (lf 417811) (lf 417811)) (node (lf 12618104422856248672278) (lf 108861046964236) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3449251)) (node (node (lf 99516071190661) (lf 1026930679290298440) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228341787) (lf 9150620980841263448104) (lf 4228341787) (lf 4228341787)) (node (lf 1008927827197329564) (lf 999880487445331988) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3522875)) (node (node (lf 121506572230797) (lf 1144052853146370172) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575583) (lf 9371981927318366765128) (lf 12953575583) (lf 12953575583)) (node (lf 8121000009) (lf 8117459195324550135844) (lf 8121000009) (lf 8121000009)) (lf 3416479))) (node (node (node (lf 1597579) (lf 963857191004717086) (lf 1597579) (lf 1597579)) (node (lf 101166412497032) (lf 1035953268285292644) (lf 101166412497032) (lf 101166412497032)) (node (lf 6375989319) (lf 630578723212591112) (lf 6375989319) (lf 6375989319)) (lf 17114833147)) (node (node (lf 1155085) (lf 1026919680415924276) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 9371720695450234617886) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255833) (lf 846753703142064140) (lf 15101255833) (lf 15101255833)) (lf 3211535)) (node (node (lf 10671546515) (lf 1035944471856726100) (lf 10671546515) (lf 10671546515)) (node (lf 68723570860077) (lf 9150422824656682041388) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862815) (lf 8117306067439661121562) (lf 140202833862815) (lf 140202833862815)) (lf 3227975)) (node (node (lf 122606218076303) (lf 1008892088102420508) (lf 122606218076303) (lf 122606218076303)) (node (lf 11806492703664571351088) (lf 98415417884680) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 2072749) (lf 107214867136570))) (node (node (node (lf 10000343173) (lf 900827139132686376) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350157) (lf 7379454319987958022172) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646737) (lf 9127198728) (lf 1646737) (lf 1646737)) (lf 14020088513050675216444)) (node (node (lf 96217938911367) (lf 963872584167505978) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466535) (lf 8412499016312405999656) (lf 1466535) (lf 1466535)) (node (lf 1117015867253227672) (lf 108861181181966) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3326235)) (node (node (lf 32437673631771) (lf 1135024763170685014) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399665325) (lf 9150485876150976970798) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843421) (lf 14898937904) (lf 1843421) (lf 1843421)) (lf 3277149)) (node (node (lf 55528894341157) (lf 1026913083681701928) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 16577052686) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2007251) (lf 139651064135806))) (node (node (node (lf 10134560903) (lf 864785695783780396) (lf 10134560903) (lf 10134560903)) (node (lf 104465350049934) (lf 7084360458003596869660) (lf 104465350049934) (lf 104465350049934)) (node (lf 12544308438262509764628) (lf 990866692194926600) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1148555360443547838)) (node (node (lf 14161207443) (lf 1026927930309902400) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 8412616109902717845544) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 9932505108) (lf 16846119067) (lf 16846119067)) (lf 3244337)) (node (node (lf 15944730714125) (lf 1117018061242564708) (lf 15944730714125) (lf 15944730714125)) (node (lf 9298023808194401697964) (lf 9298167925027583557696) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134705543946405) (lf 13288456262) (lf 134705543946405) (lf 134705543946405)) (lf 3482023)) (node (node (lf 6641602578041397330052) (lf 810743600102408238) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489704943750) (lf 2023472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389566565) (lf 1026927927625547800)))) (node (node (node (node (lf 9518817198302440767492) (lf 1008913529384468508) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786647049) (lf 1035937875122503752) (lf 26940786647049) (lf 26940786647049)) (node (lf 1486246157188972610) (lf 1112511166368432188) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2089207)) (node (node (lf 110511187435657) (lf 1135002772938129454) (lf 110511187435657) (lf 110511187435657)) (node (lf 1466515) (lf 9371909845535072895004) (lf 1466515) (lf 1466515)) (node (lf 14430134471) (lf 9396289548) (lf 14430134471) (lf 14430134471)) (lf 3178761)) (node (node (lf 7822122132367603810436) (lf 1117002671837872200) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1126004373065261234) (lf 9372062974519473537064) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1826911) (lf 990873290472652820) (lf 1826911) (lf 1826911)) (lf 3408193)) (node (node (lf 121508719730837) (lf 774702708455473176) (lf 121508719730837) (lf 121508719730837)) (node (lf 17114325179) (lf 9298276022413756923988) (lf 17114325179) (lf 17114325179)) (node (lf 1621351947657871400) (lf 990899676335603760) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 1035914785042776094) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342130966965370924) (lf 1144052853481914492) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6375989263) (lf 7305550239107557474312) (lf 6375989263) (lf 6375989263)) (lf 17114816747)) (node (node (lf 1206988891270258692) (lf 1116991672963498036) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 9002839869819446395028) (lf 6862963506918730334248) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101239497) (lf 8117459182130410602508) (lf 15101239497) (lf 15101239497)) (lf 3326223)) (node (node (lf 1253401) (lf 1135023663659057236) (lf 1253401) (lf 1253401)) (node (lf 68723839311925) (lf 7896107278036934131756) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699579551) (lf 11006246948) (lf 140202699579551) (lf 140202699579551)) (lf 3195211)) (node (node (lf 999903581552459926) (lf 1134992877669023772) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953567416) (lf 135798813884424) (lf 12953567416) (lf 12953567416)) (lf 69826438291503) (lf 109964250185800))) (node (node (node (lf 11074117765) (lf 1008898684836642856) (lf 11074117765) (lf 11074117765)) (node (lf 11611185293) (lf 8486258964412544385052) (lf 11611185293) (lf 11611185293)) (node (lf 14430150867) (lf 120955406614536) (lf 14430150867) (lf 14430150867)) (lf 139105067049149)) (node (node (lf 7600842271574581174410) (lf 1116999922454822970) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 2023615) (lf 9371729708147047514152) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 9530507278) (lf 1794139) (lf 1794139)) (lf 3195173)) (node (node (lf 10404369013426366930962) (lf 1026943869671735392) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100906021037) (lf 9150620984139798331438) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772475619) (lf 108864268189756) (lf 15772475619) (lf 15772475619)) (lf 3277151)) (node (node (lf 88255274414894044026257412) (lf 1144006673993547816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 954873085387358340) (lf 98415821045774) (lf 954873085387358340) (lf 954873085387358340)) (lf 2023603) (lf 774702708119928856))) (node (node (node (lf 11208351879) (lf 1008900883859898412) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622121) (lf 9150422815860589019164) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330785989) (lf 81373255860236) (lf 121510330785989) (lf 121510330785989)) (lf 70927023841345)) (node (node (lf 46730922074131) (lf 1116999922857476160) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953526453) (lf 9371846801737359360040) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 120956211920916) (lf 53332555767837) (lf 53332555767837)) (lf 3391797)) (node (node (lf 51129237069837) (lf 1144039659006836836) (lf 51129237069837) (lf 51129237069837)) (node (lf 9298023808193998979228) (lf 9372081002112122585152) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 127008828350631) (lf 14764998748) (lf 127008828350631) (lf 127008828350631)) (lf 3252619)) (node (node (lf 8412526040113556504708) (lf 1144009972528431150) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528713) (lf 2023534) (lf 4899528713) (lf 4899528713)) (lf 7852433461) (lf 1116999920173121560)))) (node (node (node (node (lf 1335429) (lf 1135014318951071772) (lf 1335429) (lf 1335429)) (node (lf 89462576903014139050622984) (lf 1008922874427998292) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1695883) (lf 135802974634054) (lf 1695883) (lf 1695883)) (lf 13872528070710259515448)) (node (node (lf 7379382255801213173892) (lf 864790093830291508) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 93091568025198314593337380) (lf 9150611967044938924060) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430036119) (lf 8117306059743079727116) (lf 14430036119) (lf 14430036119)) (lf 3326217)) (node (node (lf 7822230220957885309060) (lf 1144024264971190339) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548349) (lf 8486285994806401679404) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 103364428267546) (lf 69825364418591) (lf 69825364418591)) (lf 3178821)) (node (node (lf 990895282651873428) (lf 711654512695427100) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9371810785588751483038) (lf 9150621013826612281444) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1925347) (lf 999907975236206640) (lf 1925347) (lf 1925347)) (lf 86871083409438))) (node (node (node (lf 4630585349) (lf 1144001176099864606) (lf 4630585349) (lf 4630585349)) (node (lf 3288703013) (lf 7895918118056491204636) (lf 3288703013) (lf 3288703013)) (node (lf 1695887) (lf 81372987424776) (lf 1695887) (lf 1695887)) (lf 16846119099)) (node (node (lf 774698310208405636) (lf 1144013270727770164) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 516119) (lf 8264916056523206393896) (lf 516119) (lf 516119)) (node (lf 14295834777) (lf 666610813397794830) (lf 14295834777) (lf 14295834777)) (lf 3424537)) (node (node (lf 10268893333) (lf 1008923973604081750) (lf 10268893333) (lf 10268893333)) (node (lf 33538661785629) (lf 7896161321232462676012) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161129118) (lf 120957285662756) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391829)) (node (node (lf 303139) (lf 1116979578671136798) (lf 303139) (lf 303139)) (node (lf 581699) (lf 846775145632071692) (lf 581699) (lf 581699)) (lf 13503584176538181550126) (lf 123158389719136))) (node (node (node (lf 13221798021) (lf 1116985075893731368) (lf 13221798021) (lf 13221798021)) (node (lf 3288719375) (lf 6420241642551826022428) (lf 3288719375) (lf 3288719375)) (node (lf 14698569875) (lf 6936714436824497684488) (lf 14698569875) (lf 14698569875)) (lf 16980353213)) (node (node (lf 9731956873) (lf 900827140743299136) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361316282518) (lf 9371783751342576058408) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967087323) (lf 891790796242944014) (lf 14967087323) (lf 14967087323)) (lf 3162411)) (node (node (lf 120407194820755) (lf 1117015862219309152) (lf 120407194820755) (lf 120407194820755)) (node (lf 139101174472885) (lf 9371846808334429126708) (lf 139101174472885) (lf 139101174472885)) (node (lf 6778806341) (lf 12617515068) (lf 6778806341) (lf 6778806341)) (lf 3228009)) (node (node (lf 125906229436579) (lf 954857688666898476) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 135799619190804) (lf 1630279) (lf 1630279)) (lf 1859795) (lf 900803497686532120))) (node (node (node (lf 1122313) (lf 1116999921515298860) (lf 1122313) (lf 1122313)) (node (lf 1369121227842879528) (lf 8412580074508629049372) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832803989) (lf 6051225687487578062860) (lf 14832803989) (lf 14832803989)) (lf 70926889590881)) (node (node (lf 46732801187861) (lf 1144021520621748288) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526441) (lf 8486511172588747358248) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441861148) (lf 738671705970737172) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3359031)) (node (node (lf 51131384569877) (lf 1135033559263707238) (lf 51131384569877) (lf 51131384569877)) (node (lf 8523358271) (lf 9371909869724328706120) (lf 8523358271) (lf 8523358271)) (node (lf 135255433986214) (lf 882795691481890852) (lf 135255433986214) (lf 135255433986214)) (lf 3449251)) (node (node (lf 6912548903) (lf 1135006071808557108) (lf 6912548903) (lf 6912548903)) (node (lf 110514274869385) (lf 891811143516471332) (lf 110514274869385) (lf 110514274869385)) (lf 16712114357) (lf 1144021517937393688))))) (node (node (node (node (node (lf 286725) (lf 810733704162213916) (lf 286725) (lf 286725)) (node (lf 15503532199) (lf 1135009370343440442) (lf 15503532199) (lf 15503532199)) (node (lf 13490495625) (lf 103366105989168) (lf 13490495625) (lf 13490495625)) (lf 16443547829)) (node (node (lf 79791760605869319544422404) (lf 900815592314437678) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 434227) (lf 8265042150715703230492) (lf 434227) (lf 434227)) (node (lf 134705007206549) (lf 9395634188) (lf 134705007206549) (lf 134705007206549)) (lf 3293443)) (node (node (lf 86321931657349) (lf 1008916277022687304) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711622809) (lf 9150611973642008690728) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218653) (lf 738671711339446292) (lf 139103322218653) (lf 139103322218653)) (lf 3391803)) (node (node (lf 103914386186389) (lf 1135043458626453624) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341871) (lf 9150611991234194735176) (lf 8523341871) (lf 8523341871)) (node (lf 8121016393) (lf 8117414159328276348964) (lf 8121016393) (lf 8121016393)) (lf 3219847))) (node (node (node (lf 1597575) (lf 900806796221415454) (lf 1597575) (lf 1597575)) (node (lf 92919873962120) (lf 1117015862554853472) (lf 92919873962120) (lf 92919873962120)) (node (lf 1925259) (lf 7231754255613330292744) (lf 1925259) (lf 1925259)) (lf 8389615723)) (node (node (lf 1155211) (lf 963869285632622644) (lf 1155211) (lf 1155211)) (node (lf 101716973625493) (lf 6346436652957855711262) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150809) (lf 999876089398820876) (lf 14430150809) (lf 14430150809)) (lf 3293453)) (node (node (lf 10268893331) (lf 1008922877850550356) (lf 10268893331) (lf 10268893331)) (node (lf 33539064504365) (lf 9297969755648862617644) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025195679) (lf 10335666202) (lf 123710025195679) (lf 123710025195679)) (lf 3342661)) (node (node (lf 10551960982613777399830) (lf 864776900026302492) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806492703664705601592) (lf 12013600776) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16980467941) (lf 8117459212916736180292) (lf 16980467941) (lf 16980467941)) (lf 107214061830190))) (node (node (node (lf 4630683653) (lf 864783496760524840) (lf 4630683653) (lf 4630683653)) (node (lf 4094009357) (lf 6641584557038233780252) (lf 4094009357) (lf 4094009357)) (node (lf 1695889) (lf 8191020976244990836744) (lf 1695889) (lf 1695889)) (lf 14020102025499227619388)) (node (node (lf 1216014783430647814) (lf 900827140340645946) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1515671) (lf 9371720700947792756776) (lf 1515671) (lf 1515671)) (node (lf 16711753881) (lf 9529851918) (lf 16711753881) (lf 16711753881)) (lf 3244315)) (node (node (lf 12416393353) (lf 1035945575126450262) (lf 12416393353) (lf 12416393353)) (node (lf 106115557187757) (lf 9372062976718496792620) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101321437) (lf 13153894448) (lf 15101321437) (lf 15101321437)) (lf 3424599)) (node (node (lf 29140078370853) (lf 837761899331797032) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 98415686828044) (lf 1613893) (lf 1613893)) (lf 2023669) (lf 138548129915004))) (node (node (node (lf 4764803079) (lf 1144021519011135528) (lf 4764803079) (lf 4764803079)) (node (lf 12752117926) (lf 7379481341585722294300) (lf 12752117926) (lf 12752117926)) (node (lf 12544200348022960848916) (lf 7305757404690416893960) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 115457138711704186634616894)) (node (node (lf 10134659219) (lf 1008911878976176192) (lf 10134659219) (lf 10134659219)) (node (lf 8120639541) (lf 9298023796645367906344) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 6051225691885624573972) (lf 16846151899) (lf 16846151899)) (lf 3326251)) (node (node (lf 8043618171440365453450) (lf 1144037463741677664) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905971885) (lf 9150485886046581620800) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443547845) (lf 13154385988) (lf 16443547845) (lf 16443547845)) (lf 3285391)) (node (node (lf 125905424130181) (lf 1116987275252531244) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466157489772093634) (lf 12013830180) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8121131109) (lf 1008889888743620632)))) (node (node (node (node (lf 286739) (lf 900805696709787676) (lf 286739) (lf 286739)) (node (lf 15503515783) (lf 1116998270368809024) (lf 15503515783) (lf 15503515783)) (node (lf 745539) (lf 135804584968240) (lf 745539) (lf 745539)) (lf 974951)) (node (node (lf 92918464454791) (lf 1008913530592428078) (lf 92918464454791) (lf 92918464454791)) (node (lf 1482931) (lf 9298059818845317169180) (lf 1482931) (lf 1482931)) (node (lf 12618104419007622332438) (lf 120955675049996) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3514795)) (node (node (lf 117110136316053) (lf 1035937874786959432) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178124558541550665754) (lf 9298194933431208296488) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 81371242823700) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3277117)) (node (node (lf 121508719730843) (lf 1144052856904466556) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114341567) (lf 9372062992111659581512) (lf 17114341567) (lf 17114341567)) (node (lf 8120999977) (lf 8191246171619522560036) (lf 8120999977) (lf 8120999977)) (lf 3441021))) (node (node (node (lf 1335443) (lf 1008893187278503966) (lf 1335443) (lf 1335443)) (node (lf 3959808045) (lf 1144040758854008934) (lf 3959808045) (lf 3959808045)) (node (lf 7449731143) (lf 5460875831733246869512) (lf 7449731143) (lf 7449731143)) (lf 16980599019)) (node (node (lf 147336437276676) (lf 1026927929504596020) (lf 147336437276676) (lf 147336437276676)) (node (lf 6936804533563976614036) (lf 8486403080700132130846) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711868617) (lf 7305793435686459179020) (lf 16711868617) (lf 16711868617)) (lf 3244303)) (node (node (lf 14429642899) (lf 1035944475614822484) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 9297996777246626889772) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699612375) (lf 891797393312710682) (lf 140202699612375) (lf 140202699612375)) (lf 3293511)) (node (node (lf 122608365592719) (lf 1026906486611935260) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115624304824) (lf 1112492471180820488) (lf 106115624304824) (lf 106115624304824)) (lf 16980418733) (lf 105562781081664))) (node (node (node (lf 11074084997) (lf 954855489308098600) (lf 11074084997) (lf 11074084997)) (node (lf 33538124849165) (lf 7822176177757792567324) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843345) (lf 103363220307976) (lf 1843345) (lf 1843345)) (lf 14020102025498824769596)) (node (node (lf 6420178585566483398790) (lf 1008908580441292858) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466519) (lf 8486285992607378423848) (lf 1466519) (lf 1466519)) (node (lf 1117010369560772760) (lf 120955809267726) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3490077)) (node (node (lf 10404224882845128286226) (lf 1135024766928781398) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916399665309) (lf 9371846805035894243374) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913040483) (lf 901168) (lf 6913040483) (lf 6913040483)) (lf 3342685)) (node (node (lf 88253503491431971867082756) (lf 1035920282936459304) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940565910645915652) (lf 806234502782550030) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2007219) (lf 702645114081869848))) (node (node (node (lf 11208302727) (lf 878307491996762156) (lf 11208302727) (lf 11208302727)) (node (lf 104465350049934) (lf 8486313007608072929308) (lf 104465350049934) (lf 104465350049934)) (node (lf 14832804051) (lf 74775381524488) (lf 14832804051) (lf 14832804051)) (lf 140204243140798)) (node (node (lf 14161240211) (lf 1035933476740448320) (lf 14161240211) (lf 14161240211)) (node (lf 3825541145) (lf 8486403086197690269736) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 103364025614356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309873)) (node (node (lf 33537051025429) (lf 1117018065000661092) (lf 33537051025429) (lf 33537051025429)) (node (lf 9298023808194401697948) (lf 9371954901322555981888) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1099004218327990436) (lf 13288603718) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359091)) (node (node (lf 8412526040113757855906) (lf 1008901983707070510) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646665) (lf 16577429564) (lf 1646665) (lf 1646665)) (lf 8389566549) (lf 1035911486507892760)))) (node (node (node (node (lf 1106053) (lf 1116978478823964700) (lf 1106053) (lf 1106053)) (node (lf 3288670245) (lf 1117002668415320136) (lf 3288670245) (lf 3288670245)) (node (lf 1695939) (lf 135802303397948) (lf 1695939) (lf 1695939)) (lf 2023655)) (node (node (lf 110512261177481) (lf 1135014320159031342) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482805) (lf 9150593952646429409308) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 6936714439023520940044) (lf 14430134423) (lf 14430134423)) (lf 3211529)) (node (node (lf 7822230220957885309074) (lf 1135017066589290568) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9224227824150620029082) (lf 9372080988917983051816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 81372451291156) (lf 69825498701911) (lf 69825498701911)) (lf 3440961)) (node (node (lf 121508719730829) (lf 864774701003046936) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819226783) (lf 9298276029010826690656) (lf 12819226783) (lf 12819226783)) (node (lf 1621361843396739112) (lf 999906875724562480) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3408255))) (node (node (node (lf 872488965) (lf 1116979578335592478) (lf 872488965) (lf 872488965)) (node (lf 1342130966965354530) (lf 7084252369413516525592) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7449731087) (lf 8117206978352254140424) (lf 7449731087) (lf 7449731087)) (lf 17114816731)) (node (node (lf 95118293082253) (lf 1116999922052169780) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002857884217955877012) (lf 7379472340983537303592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950549) (lf 990868892426141708) (lf 16711950549) (lf 16711950549)) (lf 3227925)) (node (node (lf 1261038683667218452) (lf 1135023667417153620) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 35738221912093) (lf 8486403088396713525292) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161194702) (lf 103365099356196) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3244363)) (node (node (lf 999903581552459918) (lf 1144000076923781148) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953551032) (lf 806222408020246540) (lf 12953551032) (lf 12953551032)) (lf 13503584176538450182222) (lf 116561319952468))) (node (node (node (lf 13221601413) (lf 1008913530189774888) (lf 13221601413) (lf 13221601413)) (node (lf 12684992653) (lf 9150341751067296202780) (lf 12684992653) (lf 12684992653)) (node (lf 14295916691) (lf 122054918258696) (lf 14295916691) (lf 14295916691)) (lf 16980549853)) (node (node (lf 7600842271574514024582) (lf 1135009370007896122) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1368215) (lf 7084360464600666636328) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 738668407435853838) (lf 6376104027) (lf 6376104027)) (lf 3227941)) (node (node (lf 87421711769747) (lf 1026943873429831776) (lf 87421711769747) (lf 87421711769747)) (node (lf 139100906021021) (lf 7084387492795500675124) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504007331) (lf 120958896275516) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 88255274414894044227608580) (lf 837764098355052588) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026930679425286276) (lf 98415821193230) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2056419) (lf 810731505138958360))) (node (node (node (lf 13355835527) (lf 1026927928967725100) (lf 13355835527) (lf 13355835527)) (node (lf 35737416605737) (lf 9297996768450533867548) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330785941) (lf 6051198665889813790732) (lf 121510330785941) (lf 121510330785941)) (lf 70927023808609)) (node (node (lf 29139004497941) (lf 1135012668542779456) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 8265096200508301541416) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 122055723565076) (lf 68725987057693) (lf 68725987057693)) (lf 3424565)) (node (node (lf 51131384569883) (lf 1144039662764933220) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592315) (lf 8265096218100487585864) (lf 4362592315) (lf 4362592315)) (node (lf 135255434215622) (lf 14899069022) (lf 135255434215622) (lf 135255434215622)) (lf 3375481)) (node (node (lf 8412526040113757855876) (lf 837768496401563700) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4899512329) (lf 1466496) (lf 4899512329) (lf 4899512329)) (lf 16980582645) (lf 1134990678310223896)))) (node (node (node (node (lf 1597573) (lf 1144000076588236828) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 1135023663994601556) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794243) (lf 135804451029084) (lf 1794243) (lf 1794243)) (lf 16712114361)) (node (node (lf 7379454313395251101828) (lf 878307492533633076) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 93091568025198314593337364) (lf 9150620974244193681436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 738667312084975628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178765)) (node (node (lf 1237015) (lf 1144024269602144328) (lf 1237015) (lf 1237015)) (node (lf 35738222026805) (lf 9150368781461153497132) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664186958) (lf 107762474844186) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3195205)) (node (node (lf 990895282651873420) (lf 756690508969213980) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 9372081032898448162936) (lf 1581121) (lf 1581121)) (node (lf 2056427) (lf 108859033698352) (lf 2056427) (lf 2056427)) (lf 92368641548328))) (node (node (node (lf 1409392645) (lf 774711504212951080) (lf 1409392645) (lf 1409392645)) (node (lf 4094042157) (lf 8264852999531353325596) (lf 4094042157) (lf 4094042157)) (node (lf 14966972615) (lf 6051198663690790535176) (lf 14966972615) (lf 14966972615)) (lf 9372081034554964132026)) (node (node (lf 774704907479523466) (lf 1144021519816441908) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 93696104730989123072213014) (lf 8412490009113151242280) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852185) (lf 84671925010446) (lf 16711852185) (lf 16711852185)) (lf 3490073)) (node (node (lf 10268893321) (lf 1008923977362178134) (lf 10268893321) (lf 10268893321)) (node (lf 68723570810925) (lf 9150539918246993887276) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918370892693662) (lf 122056797306916) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3424597)) (node (node (lf 11208532131) (lf 1134993977180651550) (lf 11208532131) (lf 11208532131)) (node (lf 1614019) (lf 882803942651101196) (lf 1614019) (lf 1614019)) (lf 1007733) (lf 125357412974692))) (node (node (node (lf 7231862348606289805445) (lf 1116999921246863400) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449485359) (lf 6862963500321660567580) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 7231862342004387381256) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1139548161054572732)) (node (node (lf 9731940489) (lf 954868683447631936) (lf 9731940489) (lf 9731940489)) (node (lf 1515577) (lf 7379562412976084877352) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 990869989521489934) (lf 14832853203) (lf 14832853203)) (lf 3195179)) (node (node (lf 120409073901723) (lf 1117015865977405536) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557073053) (lf 9298023806540972556346) (lf 106115557073053) (lf 106115557073053)) (node (lf 6778560549) (lf 108864805060676) (lf 6778560549) (lf 6778560549)) (lf 3309929)) (node (node (lf 99517413531813) (lf 963864887921655852) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687899719) (lf 12013748250) (lf 56630687899719) (lf 56630687899719)) (lf 1859763) (lf 900827138058944536))) (node (node (node (lf 22541666164743) (lf 1135001673426501676) (lf 22541666164743) (lf 22541666164743)) (node (lf 1369129474381430828) (lf 9150449837458353291292) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16443416773) (lf 693631311650439180) (lf 16443416773) (lf 16443416773)) (lf 70926889590849)) (node (node (lf 83418980840616371454885892) (lf 954873081494143048) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526425) (lf 9150593959243499175976) (lf 12953526425) (lf 12953526425)) (node (lf 12839492372788973043740) (lf 6936714443421567451156) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3408183)) (node (node (lf 51131384569869) (lf 1135033563021803622) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228341807) (lf 9150593976835685220424) (lf 4228341807) (lf 4228341807)) (node (lf 1108012517094375590) (lf 891802890870849572) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473785)) (node (node (lf 6912598055) (lf 1144013271063314484) (lf 6912598055) (lf 6912598055)) (node (lf 1646791) (lf 1112510065246175268) (lf 1646791) (lf 1646791)) (lf 16980549861) (lf 711654512359882780))))) (node (node (node (node (node (lf 155655) (lf 837755301926486044) (lf 155655) (lf 155655)) (node (lf 11745419427) (lf 900825488254632000) (lf 11745419427) (lf 11745419427)) (node (lf 13490495625) (lf 107764152565808) (lf 13490495625) (lf 13490495625)) (lf 16443416757)) (node (node (lf 9740205152083657170950) (lf 954858787842981934) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 483379) (lf 8412616103305648078876) (lf 483379) (lf 483379)) (node (lf 9003002017000365523092) (lf 103363488743436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3318163)) (node (node (lf 99516339658901) (lf 1008916280780783688) (lf 99516339658901) (lf 99516339658901)) (node (lf 1531963) (lf 9298185926231953539112) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 882786895388868628) (lf 139103053717661) (lf 139103053717661)) (lf 3440955)) (node (node (lf 121506572230805) (lf 1144050654123114616) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575611) (lf 9371972920119112007752) (lf 12953575611) (lf 12953575611)) (node (lf 8121016361) (lf 846766897281597476) (lf 8121016361) (lf 8121016361)) (lf 3375485))) (node (node (node (lf 1204363) (lf 954849991749959710) (lf 1204363) (lf 1204363)) (node (lf 828755251310133384) (lf 1135030261064368224) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1053962173398139018) (lf 7305541231908302716936) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 8389615675)) (node (node (lf 1171595) (lf 1008905281906409524) (lf 1171595) (lf 1171595)) (node (lf 103915996881045) (lf 7822194193255813709854) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101255881) (lf 7231970430594467725324) (lf 15101255881) (lf 15101255881)) (lf 3326221)) (node (node (lf 10671562903) (lf 1026937272601968724) (lf 10671562903) (lf 10671562903)) (node (lf 33539064504349) (lf 7084387488397454164012) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862871) (lf 10335813658) (lf 140202833862871) (lf 140202833862871)) (lf 3162439)) (node (node (lf 87421577519247) (lf 900805697045331996) (lf 87421577519247) (lf 87421577519247)) (node (lf 11806492703664705601584) (lf 16577003528) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 2072805) (lf 891820486949388356) (lf 2072805) (lf 2072805)) (lf 107214464483380))) (node (node (node (lf 4630814725) (lf 878307491728326696) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350181) (lf 6862945485923151052828) (lf 33538393350181) (lf 33538393350181)) (node (lf 1843401) (lf 84671522357256) (lf 1843401) (lf 1843401)) (lf 114852675792889672658288700)) (node (node (lf 1216014783430770703) (lf 954865384912748602) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 2023609) (lf 6641611585233067819048) (lf 2023609) (lf 2023609)) (node (lf 1117015867253227720) (lf 103363622961166) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3277083)) (node (node (lf 828746454143238280) (lf 1117010364661170262) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115557187741) (lf 8412616113201252728878) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101321437) (lf 13288128560) (lf 15101321437) (lf 15101321437)) (lf 3490135)) (node (node (lf 55528357437477) (lf 864783497096069160) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042054213) (lf 98415686975500) (lf 55531042054213) (lf 55531042054213)) (lf 2056437) (lf 138551552508028))) (node (node (node (lf 4764852231) (lf 878300894926897196) (lf 4764852231) (lf 4764852231)) (node (lf 11745411214) (lf 9150368772665060474908) (lf 11745411214) (lf 11745411214)) (node (lf 12544308438262509879316) (lf 7305793433487435923464) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140204511772894)) (node (node (lf 10403094675) (lf 1008913531800387648) (lf 10403094675) (lf 10403094675)) (node (lf 4362543145) (lf 9371810772940340330536) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 8117261028144852451348) (lf 14967070875) (lf 14967070875)) (lf 3178801)) (node (node (lf 8043618172539877081226) (lf 1035953267949748324) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100905971869) (lf 9371846814931498893376) (lf 139100905971869) (lf 139100905971869)) (node (lf 16443547813) (lf 120959567364166) (lf 16443547813) (lf 16443547813)) (lf 3309935)) (node (node (lf 125906229502117) (lf 1135001673762045996) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 16577232932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8121131093) (lf 1008913529116033048)))) (node (node (node (node (lf 548883) (lf 954848892238331932) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 1135012668878323776) (lf 1384489) (lf 1384489)) (node (lf 876611) (lf 12013387824) (lf 876611) (lf 876611)) (lf 974935)) (node (node (lf 92919001325703) (lf 1116988374428614702) (lf 92919001325703) (lf 92919001325703)) (node (lf 1532083) (lf 9371846795140289593372) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248573974) (lf 122055186694156) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3547567)) (node (node (lf 117110136348821) (lf 1035937878545055816) (lf 117110136348821) (lf 117110136348821)) (node (lf 105016045559963) (lf 9371981909726180720680) (lf 105016045559963) (lf 105016045559963)) (node (lf 1135028616763703452) (lf 7305793440084505690132) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3350935)) (node (node (lf 103914386137229) (lf 702645114417414168) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325103) (lf 9372081006510169096264) (lf 12819325103) (lf 12819325103)) (node (lf 6778593321) (lf 891802893555384356) (lf 6778593321) (lf 6778593321)) (lf 3539325))) (node (node (node (lf 1597587) (lf 1008913529518686238) (lf 1597587) (lf 1597587)) (node (lf 1342104577880981538) (lf 1135043455203901560) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 5302181903) (lf 78074452492296) (lf 5302181903) (lf 5302181903)) (lf 16980599003)) (node (node (lf 147337511018500) (lf 1035926879670681652) (lf 147337511018500) (lf 147337511018500)) (node (lf 9002857885867424759972) (lf 9371846796239801221150) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430052505) (lf 8191237151226128269324) (lf 14430052505) (lf 14430052505)) (lf 3260687)) (node (node (lf 14429708439) (lf 1117009265149542484) (lf 14429708439) (lf 14429708439)) (node (lf 35738221977645) (lf 9371783753541599313964) (lf 35738221977645) (lf 35738221977645)) (node (lf 122610245099679) (lf 84669777707034) (lf 122610245099679) (lf 122610245099679)) (lf 3342663)) (node (node (lf 855771350710796430) (lf 1035913685866692636) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624304824) (lf 98415418392584) (lf 106115624304824) (lf 106115624304824)) (lf 138554170441900) (lf 107215269789760))) (node (node (node (lf 13221568645) (lf 954870334661230632) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 8264898035527627112476) (lf 103915460010125) (lf 103915460010125)) (node (lf 123159128375440) (lf 107761266884616) (lf 123159128375440) (lf 123159128375440)) (lf 16980599005)) (node (node (lf 7600770206283894702214) (lf 1026927929907249210) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1564839) (lf 9150368779262130241576) (lf 1564839) (lf 1564839)) (node (lf 1117015867253129368) (lf 122055320911886) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3490079)) (node (node (lf 10404368998033204142098) (lf 1144031962425442390) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139100906021045) (lf 8486529190285791756334) (lf 139100906021045) (lf 139100906021045)) (node (lf 7181475939) (lf 1048624) (lf 7181475939) (lf 7181475939)) (lf 3162463)) (node (node (lf 88255274414894044227608610) (lf 1116985076229275688) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377215173) (lf 98415820537870) (lf 125908377215173) (lf 125908377215173)) (lf 2056439) (lf 711652313336627224))) (node (node (node (lf 13355786375) (lf 900814492802809900) (lf 13355786375) (lf 13355786375)) (node (lf 26941189365801) (lf 9297969746852769595420) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916741) (lf 78074720927756) (lf 14295916741) (lf 14295916741)) (lf 70927023841401)) (node (node (lf 7748434236364146507923) (lf 1035935129564659776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639529) (lf 9150485872852442087464) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 107762072190996) (lf 1810525) (lf 1810525)) (lf 3326257)) (node (node (lf 51129237069845) (lf 1135032459752079460) (lf 51129237069845) (lf 51129237069845)) (node (lf 9298023808194401632412) (lf 9298276011418640646208) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892455) (lf 122060555403356) (lf 1892455) (lf 1892455)) (lf 3391859)) (node (node (lf 8412490009117514285188) (lf 1035923581471342638) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 901171) (lf 4899528773) (lf 4899528773)) (lf 8389566517) (lf 1035935126880305176)))) (node (node (node (node (lf 1138821) (lf 1116999920441557020) (lf 1138821) (lf 1138821)) (node (lf 2751766537) (lf 1135017066924834888) (lf 2751766537) (lf 2751766537)) (node (lf 1794255) (lf 891820490371940420) (lf 1794255) (lf 1794255)) (lf 2023639)) (node (node (lf 110512261243017) (lf 837768496066019380) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538930286613) (lf 9298167905236374257692) (lf 33538930286613) (lf 33538930286613)) (node (lf 14967038151) (lf 7231862344203410636812) (lf 14967038151) (lf 14967038151)) (lf 3227913)) (node (node (lf 7822230218758660702340) (lf 1135017070347386952) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126003273486450842) (lf 7084333445201925619756) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690001951) (lf 90170288537626) (lf 53332690001951) (lf 53332690001951)) (lf 3522881)) (node (node (lf 846763051944411276) (lf 1134990678645768216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325167) (lf 9372063005305799114848) (lf 17114325167) (lf 17114325167)) (node (lf 1925227) (lf 107759522054192) (lf 1925227) (lf 1925227)) (lf 83572548526104))) (node (node (node (lf 1409359877) (lf 1116999920575774750) (lf 1409359877) (lf 1409359877)) (node (lf 1342130966965370914) (lf 9371846792941266337816) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1695943) (lf 639585922467348488) (lf 1695943) (lf 1695943)) (lf 17114816699)) (node (node (lf 6346382602072256233604) (lf 1135006071473012788) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 516153) (lf 7822194198753371848744) (lf 516153) (lf 516153)) (node (lf 15101239449) (lf 76974404780044) (lf 15101239449) (lf 15101239449)) (lf 3375385)) (node (node (lf 10330428896601853558792) (lf 1144030862913814612) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311917) (lf 9298059827641410191404) (lf 68723839311917) (lf 68723839311917)) (node (lf 8265145767599913156766) (lf 107763145932836) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293515)) (node (node (lf 999903581552427150) (lf 963857191340261406) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1597507) (lf 806234502648332300) (lf 1597507) (lf 1597507)) (lf 13503516619794991923246) (lf 117657408987222))) (node (node (node (lf 11074183301) (lf 1026927928699289640) (lf 11074183301) (lf 11074183301)) (node (lf 103365704188044) (lf 9297915703657241051164) (lf 103365704188044) (lf 103365704188044)) (node (lf 14698602707) (lf 9127706632) (lf 14698602707) (lf 14698602707)) (lf 16980549821)) (node (node (lf 79724190736521) (lf 1144016569262653498) (lf 79724190736521) (lf 79724190736521)) (node (lf 2023591) (lf 7084387486198430908456) (lf 2023591) (lf 2023591)) (node (lf 6241869851) (lf 8117306060842591354894) (lf 6241869851) (lf 6241869851)) (lf 3309861)) (node (node (lf 102815008792731) (lf 1035951068926492768) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557138605) (lf 9297996781644673400884) (lf 106115557138605) (lf 106115557138605)) (node (lf 8634112179769926238370) (lf 122058407919676) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342687)) (node (node (lf 99517145063587) (lf 864785696119324716) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412670170696942895236) (lf 81371846803476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056403) (lf 864774700667502616))) (node (node (node (lf 13355901063) (lf 1035935128222482476) (lf 13355901063) (lf 13355901063)) (node (lf 11215908654132681343016) (lf 7379562406379015110684) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832804037) (lf 666609719254876172) (lf 14832804037) (lf 14832804037)) (lf 70927023808577)) (node (node (lf 46731190542357) (lf 1135014321366990912) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 9298113868637915480104) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 9933013012) (lf 68725718556701) (lf 68725718556701)) (lf 3506485)) (node (node (lf 33537050976269) (lf 1117019160754192486) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592303) (lf 9298113886230101524552) (lf 4362592303) (lf 4362592303)) (node (lf 135255434215590) (lf 14899216478) (lf 135255434215590) (lf 135255434215590)) (lf 3408249)) (node (node (lf 1368103) (lf 864790094165835828) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 2023552) (lf 13490512069) (lf 13490512069)) (lf 16712114405) (lf 1135014318682636312)))) (node (node (node (node (lf 1138823) (lf 756691608145297438) (lf 1138823) (lf 1138823)) (node (lf 101716168319113) (lf 1144030863249358932) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925315) (lf 12013535342) (lf 1925315) (lf 1925315)) (lf 136905708437688)) (node (node (lf 7379454317793297612932) (lf 900818890849321012) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 93091568007182266614972436) (lf 9298275991627431346204) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101255893) (lf 882782497342357516) (lf 15101255893) (lf 15101255893)) (lf 3195149)) (node (node (lf 2080579607) (lf 963886877818667092) (lf 2080579607) (lf 2080579607)) (node (lf 35738222026797) (lf 6862999537914772619308) (lf 35738222026797) (lf 35738222026797)) (node (lf 105784551419033653416149022) (lf 108861986488346) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227973)) (node (node (lf 990895282651824268) (lf 774704907478728732) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 35738356260913) (lf 806221308240166920) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925349) (lf 120953661784112) (lf 1925349) (lf 1925349)) (lf 94567664803884))) (node (node (node (lf 2483134469) (lf 878296496611885096) (lf 2483134469) (lf 2483134469)) (node (lf 3288702989) (lf 9371657643955939688476) (lf 3288702989) (lf 3288702989)) (node (lf 13893165199) (lf 7231790284410349322248) (lf 13893165199) (lf 13893165199)) (lf 2072701)) (node (node (lf 774704907278172292) (lf 864793392365174842) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1515699) (lf 8486276985408123666472) (lf 1515699) (lf 1515699)) (node (lf 16711950537) (lf 693632411162066958) (lf 16711950537) (lf 16711950537)) (lf 3522841)) (node (node (lf 101715094446217) (lf 1026938372113596502) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570745373) (lf 9371900847131911159852) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371950412022486253726) (lf 11006754852) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3490133)) (node (node (lf 15235063971) (lf 1144001176435408926) (lf 15235063971) (lf 15235063971)) (node (lf 1630403) (lf 891811141905858572) (lf 1630403) (lf 1630403)) (lf 958547) (lf 126456924602470))) (node (node (node (lf 1105927) (lf 1134999474403246120) (lf 1105927) (lf 1105927)) (node (lf 61026184060943) (lf 9150359765465805717532) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 8117306057544056471560) (lf 1744981) (lf 1744981)) (lf 2089087)) (node (node (lf 79724123619464) (lf 954870336271843392) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543157) (lf 8265006128515753967656) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 882783599672721422) (lf 16846135515) (lf 16846135515)) (lf 3244331)) (node (node (lf 6862900449933387776138) (lf 1135030260728823904) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139101174472877) (lf 8486403096093294919738) (lf 139101174472877) (lf 139101174472877)) (node (lf 15369789637) (lf 120959433146436) (lf 15369789637) (lf 15369789637)) (lf 3211631)) (node (node (lf 95119098552453) (lf 1008900884195442732) (lf 95119098552453) (lf 95119098552453)) (node (lf 98530627489893313900199942) (lf 16577151002) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9224480056518695862450) (lf 954846693215076376))) (node (node (node (lf 40134926082057) (lf 1144008872681259052) (lf 40134926082057) (lf 40134926082057)) (node (lf 1369129474381430824) (lf 9298023790048298139676) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14295802005) (lf 8117261023746805940236) (lf 14295802005) (lf 14295802005)) (lf 70926889394241)) (node (node (lf 86321931657363) (lf 954873085252239432) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711688377) (lf 9298167911833444024360) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 7231862348601457147924) (lf 139103053766813) (lf 139103053766813)) (lf 3424567)) (node (node (lf 10478164998020038606868) (lf 1144040758518464614) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228341791) (lf 9298167929425630068808) (lf 4228341791) (lf 4228341791)) (node (lf 8121016421) (lf 990882084149395492) (lf 8121016421) (lf 8121016421)) (lf 3506553)) (node (node (lf 11342766243) (lf 864793392700719162) (lf 11342766243) (lf 11342766243)) (node (lf 13490512009) (lf 999897534573559844) (lf 13490512009) (lf 13490512009)) (lf 16980549845) (lf 756690508633669660))))) (node (node (node (node (node (lf 286727) (lf 864776899690758172) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 1008911879311720512) (lf 15503515811) (lf 15503515811)) (node (lf 1646729) (lf 108863664209968) (lf 1646729) (lf 1646729)) (lf 991351)) (node (node (lf 9740205152083657170948) (lf 963865987097739310) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 417827) (lf 8486403079600620503068) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 107761535320076) (lf 1761367) (lf 1761367)) (lf 3416479)) (node (node (lf 117108525703317) (lf 1026930675532202056) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094124059) (lf 9371972902526925963304) (lf 4094124059) (lf 4094124059)) (node (lf 1135030266232520916) (lf 891794094777827348) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3506491)) (node (node (lf 103914386186381) (lf 1144050657881211000) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575599) (lf 9150620998433449492552) (lf 12953575599) (lf 12953575599)) (node (lf 6912811049) (lf 8117450188125295378468) (lf 6912811049) (lf 6912811049)) (lf 3391869))) (node (node (node (lf 1335435) (lf 954870333990141982) (lf 1335435) (lf 1335435)) (node (lf 101166412513416) (lf 1144037460319125600) (lf 101166412513416) (lf 101166412513416)) (node (lf 1695823) (lf 8117197971152999383048) (lf 1695823) (lf 1695823)) (lf 8523833403)) (node (node (lf 1269899) (lf 1008913530995081268) (lf 1269899) (lf 1269899)) (node (lf 134702859460757) (lf 9150359766565317345310) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711950551) (lf 7305757406889440149516) (lf 16711950551) (lf 16711950551)) (lf 3162383)) (node (node (lf 14429659287) (lf 1026937276360065108) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860085) (lf 7822257251347178405932) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025162911) (lf 6936714446720102334490) (lf 123710025162911) (lf 123710025162911)) (lf 3211591)) (node (node (lf 105014032031887) (lf 954848892573876252) (lf 105014032031887) (lf 105014032031887)) (node (lf 11806492703664705568816) (lf 806234502379896840) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1876141) (lf 102264246198330))) (node (node (node (lf 9463472261) (lf 900812293779554344) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 7084306414808068325404) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101141137) (lf 90169080578056) (lf 15101141137) (lf 15101141137)) (lf 14020102025499227422780)) (node (node (lf 96217938927759) (lf 954870335869190202) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564851) (lf 8264925063722461151272) (lf 1564851) (lf 1564851)) (node (lf 1008923978503880856) (lf 107761669537806) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3293467)) (node (node (lf 1269787) (lf 1117010368419266646) (lf 1269787) (lf 1269787)) (node (lf 139101174472891) (lf 8486403089496225153070) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843423) (lf 14764703792) (lf 1843423) (lf 1843423)) (lf 3539287)) (node (node (lf 55528894308389) (lf 900812294115098664) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953868501719538221060) (lf 12013649934) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2007267) (lf 139647641542782))) (node (node (node (lf 9597689991) (lf 878304193461829676) (lf 9597689991) (lf 9597689991)) (node (lf 12752117902) (lf 6862999529118679597084) (lf 12752117902) (lf 12752117902)) (node (lf 12544308434414017740820) (lf 891787501600555016) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 140204511772862)) (node (node (lf 14161191059) (lf 1026926277485690944) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 8265042157312772997160) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 90169885884436) (lf 14698569883) (lf 14698569883)) (lf 3211569)) (node (node (lf 1286173) (lf 1035953271707844708) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 9150593972437638709312) (lf 139100905906333) (lf 139100905906333)) (node (lf 15369543845) (lf 122059079008326) (lf 15369543845) (lf 15369543845)) (lf 3342703)) (node (node (lf 125906229436549) (lf 1144008873016803372) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486430125394151096454) (lf 417840) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121131061) (lf 1026904287253135384)))) (node (node (node (node (lf 548899) (lf 1008892087766876188) (lf 548899) (lf 548899)) (node (lf 2751782921) (lf 1144019868133081152) (lf 2751782921) (lf 2751782921)) (node (lf 876635) (lf 1112496872717058108) (lf 876635) (lf 876635)) (lf 2040055)) (node (node (lf 92919001391241) (lf 1116999921649516590) (lf 92919001391241) (lf 92919001391241)) (node (lf 1466531) (lf 8265105201110486532124) (lf 1466531) (lf 1466531)) (node (lf 14967038163) (lf 9396142092) (lf 14967038163) (lf 14967038163)) (lf 3383707)) (node (node (lf 6641530511650192507012) (lf 1117002668079775816) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 855787295844221082) (lf 9298275998224501112872) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1135030266232471708) (lf 891794097462362132) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3375425)) (node (node (lf 121506572181645) (lf 756688309945958424) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325087) (lf 8486511196778003169364) (lf 12819325087) (lf 12819325087)) (node (lf 8120770601) (lf 882808885621522480) (lf 8120770601) (lf 8120770601)) (lf 3359103))) (node (node (node (lf 1597603) (lf 1026927928028200990) (lf 1597603) (lf 1597603)) (node (lf 1342130966160048162) (lf 1144050654458658936) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7449862223) (lf 639585917098639368) (lf 7449862223) (lf 7449862223)) (lf 16980598971)) (node (node (lf 147337511141389) (lf 1035935128759353396) (lf 147337511141389) (lf 147337511141389)) (node (lf 9002857885867424759956) (lf 6420241649148895789096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868569) (lf 882782501369053196) (lf 16711868569) (lf 16711868569)) (lf 3293455)) (node (node (lf 14429642887) (lf 1117009268907638868) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977629) (lf 9298023798844391161900) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699612319) (lf 8191201130125690634266) (lf 140202699612319) (lf 140202699612319)) (lf 3162443)) (node (node (lf 999886538786652302) (lf 1116978479159509020) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953567420) (lf 98415418540040) (lf 12953567420) (lf 12953567420)) (lf 69826438324271) (lf 109960827592776))) (node (node (node (lf 10000375941) (lf 963862688562855976) (lf 10000375941) (lf 10000375941)) (node (lf 12684992677) (lf 8412471988117571960860) (lf 12684992677) (lf 12684992677)) (node (lf 5839167571) (lf 108860778528776) (lf 5839167571) (lf 5839167571)) (lf 16980598973)) (node (node (lf 7600842263877932630150) (lf 1116994971498381370) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1564823) (lf 9297942731852075089960) (lf 1564823) (lf 1564823)) (node (lf 1117015867118911640) (lf 9530359822) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3178789)) (node (node (lf 10404369013426501156891) (lf 1144031966183538774) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103916399599773) (lf 9150611976940543574062) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504023779) (lf 107764756545596) (lf 15504023779) (lf 15504023779)) (lf 3211615)) (node (node (lf 88255274378863047984037892) (lf 1134999474738790440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276696404162) (lf 891811142040076302) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 2023635) (lf 756688309610414104))) (node (node (node (lf 10134610055) (lf 900827139401121836) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622125) (lf 7084387479601361141788) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916693) (lf 8117206980551277395980) (lf 14295916693) (lf 14295916693)) (lf 70927023841377)) (node (node (lf 1220629) (lf 1116998270033264704) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 9298059825442386935848) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 108861583835156) (lf 68725987057749) (lf 68725987057749)) (lf 3375413)) (node (node (lf 33537051025421) (lf 1135032463510175844) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298010295745849426076) (lf 9372062987713613070400) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7449927751) (lf 14764851292) (lf 7449927751) (lf 7449927751)) (lf 3539315)) (node (node (lf 8412526037914533249156) (lf 1116988374764159022) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 1466478) (lf 40136939708425) (lf 40136939708425)) (lf 7852564533) (lf 1116976279800709144)))) (node (node (node (node (lf 1204357) (lf 1134992877333479452) (lf 1204357) (lf 1204357)) (node (lf 3288670217) (lf 1144024266179592264) (lf 3288670217) (lf 3288670217)) (node (lf 1925327) (lf 108863664685126) (lf 1925327) (lf 1925327)) (lf 2039929)) (node (node (lf 6198790635083801870468) (lf 878304193998700596) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538661720085) (lf 9371954881531346681884) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038103) (lf 7305649320498383061004) (lf 14967038103) (lf 14967038103)) (lf 3293449)) (node (node (lf 7822230220957683957892) (lf 1144024265844047944) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1126004372998078618) (lf 7379481350381815316524) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701855) (lf 10335158298) (lf 69825498701855) (lf 69825498701855)) (lf 3547567)) (node (node (lf 990878240020267148) (lf 1143997877900525592) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325151) (lf 9372081019704308629600) (lf 17114325151) (lf 17114325151)) (node (lf 909419) (lf 990900775847247920) (lf 909419) (lf 909419)) (lf 85771571781660))) (node (node (node (lf 2483101701) (lf 1134993976845107230) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 6198817663272125448220) (lf 1417261) (lf 1417261)) (node (lf 1827023) (lf 5682263782215928414216) (lf 1827023) (lf 1827023)) (lf 16846250171)) (node (node (lf 702640716170477700) (lf 1135014320561684532) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 466967) (lf 7895981175048344272936) (lf 466967) (lf 466967)) (node (lf 16711852233) (lf 81373390077966) (lf 16711852233) (lf 16711852233)) (lf 3408153)) (node (node (lf 1261038683667218440) (lf 1144030866671910996) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723839311901) (lf 9371846803936382615596) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161194654) (lf 108862657576996) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3342667)) (node (node (lf 8191210140077751713934) (lf 1008893187614048286) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 98415686320140) (lf 565315) (lf 565315)) (lf 13503584176538449985582) (lf 123154967126112))) (node (node (node (lf 13221666949) (lf 1035935127954047016) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 9371702679952213475356) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 9127854088) (lf 14430134419) (lf 14430134419)) (lf 139104664395965)) (node (node (lf 9731956877) (lf 900825487919087680) (lf 9731956877) (lf 9731956877)) (node (lf 2023575) (lf 7379535391378320605224) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 882783596853985294) (lf 6376087579) (lf 6376087579)) (lf 3457321)) (node (node (lf 120407194837147) (lf 1035951072684589152) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557138589) (lf 9298023803242437673012) (lf 106115557138589) (lf 106115557138589)) (node (lf 1876069) (lf 12617367612) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 125905424130211) (lf 900814493138354220) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026937276495052932) (lf 135799618535444) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2056371) (lf 878307490654584856))) (node (node (node (lf 13356032135) (lf 1116987274916986924) (lf 13356032135) (lf 13356032135)) (node (lf 11215908654132681343016) (lf 8265006121918684200988) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16443482325) (lf 84671790792716) (lf 16443482325) (lf 16443482325)) (lf 70927023611969)) (node (node (lf 46732801155093) (lf 1144019867797536832) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 8412724196293774934056) (lf 16711622837) (lf 16711622837)) (node (lf 12839366271999406669852) (lf 9933160468) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3522869)) (node (node (lf 51129237020685) (lf 1117019164512288870) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362592287) (lf 9371900862525073948744) (lf 4362592287) (lf 4362592287)) (node (lf 1108012517094375590) (lf 1048686) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424633)) (node (node (lf 3154452519) (lf 1035926880006225972) (lf 3154452519) (lf 3154452519)) (node (lf 13490512069) (lf 98417296932900) (lf 13490512069) (lf 13490512069)) (lf 16712114389) (lf 1143997877564981272)))) (node (node (node (node (lf 1204359) (lf 810734803673841694) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 1008923973939626070) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925339) (lf 16576938094) (lf 1925339) (lf 1925339)) (lf 2056315)) (node (node (lf 7379454317793767399558) (lf 900827139937992756) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103916265447589) (lf 9372062967922403770396) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150857) (lf 891789696731316236) (lf 14430150857) (lf 14430150857)) (lf 3244301)) (node (node (lf 5838675991) (lf 963886881576763476) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026781) (lf 7084360466799689891884) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424664121374) (lf 120956614574106) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260741)) (node (node (lf 1302559) (lf 783712106733486108) (lf 1302559) (lf 1302559)) (node (lf 70922862567473) (lf 806222407751811080) (lf 70922862567473) (lf 70922862567473)) (node (lf 2072811) (lf 7305793462074738245692) (lf 2072811) (lf 2072811)) (lf 107213927612460))) (node (node (node (lf 4630618117) (lf 810740301231980584) (lf 4630618117) (lf 4630618117)) (node (lf 4094009381) (lf 6346436651858344083484) (lf 4094009381) (lf 4094009381)) (node (lf 14966972559) (lf 7305577260705321746440) (lf 14966972559) (lf 14966972559)) (lf 70926889607261)) (node (node (lf 1171471) (lf 878307492936286266) (lf 1171471) (lf 1171471)) (node (lf 1564857) (lf 9150359772062875484200) (lf 1564857) (lf 1564857)) (node (lf 15101141145) (lf 693632415322816526) (lf 15101141145) (lf 15101141145)) (lf 3162395)) (node (node (lf 10268876937) (lf 1026938375871692886) (lf 10268876937) (lf 10268876937)) (node (lf 95507501207548606221221916) (lf 9150548925446248644652) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1843297) (lf 11006902308) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 1017911383462019235) (lf 774711504548495400) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1728707) (lf 990890333708189708) (lf 1728707) (lf 1728707)) (lf 1007699) (lf 136349106659448))) (node (node (node (lf 1006706695) (lf 1135014319756378152) (lf 1006706695) (lf 1006706695)) (node (lf 7449468943) (lf 9297933718055750565916) (lf 7449468943) (lf 7449468943)) (node (lf 51132995510293) (lf 738665114269679624) (lf 51132995510293) (lf 51132995510293)) (lf 70927023726687)) (node (node (lf 1204243) (lf 963875882702389312) (lf 1204243) (lf 1204243)) (node (lf 3825639465) (lf 8412580081105698816040) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 990869990729809934) (lf 14832853147) (lf 14832853147)) (lf 3260715)) (node (node (lf 8043492070650799079562) (lf 1135030264486920288) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472861) (lf 9371846811632964010042) (lf 139101174472861) (lf 139101174472861)) (node (lf 15369789605) (lf 122058944790596) (lf 15369789605) (lf 15369789605)) (lf 3244399)) (node (node (lf 125905692598437) (lf 1026915282704957484) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 135800021188634) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007157) (lf 954870333587488792))) (node (node (node (lf 9740205143286557491204) (lf 864786795295408174) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1369129474381414440) (lf 9371810766343270563868) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16443416725) (lf 8191048000041778364428) (lf 16443416725) (lf 16443416725)) (lf 70926620958785)) (node (node (lf 99516071190675) (lf 963880280748900424) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416524441) (lf 9371954888128416448552) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218709) (lf 8117306064141126238228) (lf 139103322218709) (lf 139103322218709)) (lf 3506487)) (node (node (lf 10478164998020038606860) (lf 1144040762276560998) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341883) (lf 9371954905720602493000) (lf 8523341883) (lf 8523341883)) (node (lf 6913040457) (lf 7231970443788607258660) (lf 6913040457) (lf 6913040457)) (lf 3539321)) (node (node (lf 11745435815) (lf 1008908580776837178) (lf 11745435815) (lf 11745435815)) (node (lf 13490512009) (lf 98417297440804) (lf 13490512009) (lf 13490512009)) (lf 16980549813) (lf 774704907143184412))))))
set_option maxRecDepth 524288 in
private def p23569 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbdc16d84b3094e12f408a83d1123a228c3f083e511fe0274418c0f71c790b6e30782670c3a0bf415f82db095620c216dc60f04ce187416d830305fa0afc3cd801d002a027446484a110612326307861d05ee0c0c16182bf014e02940148025002a045426383d11192229449087e3120603dc08e807d187a2e8441548c98c1e187418184c705ee0bf416182bf014e02944a688c911321f4c33b811d1172388440f48c9802a00a41e880250c1e187417b8303022a0bf416182bf014e029446488db0faa235c07b811d00fa2f544104ba1974206da464c01500520f44012860f0c3a0bdc181811505860afc05380a50cee232408e8e3b104a388449a4e3b814e029408e80f718b6245c41c807d17ab06dc61e8ba1892a38ea4a6c025002a045421080a7014a3854283811d11be24f407b894d11e620dc33b81b70a6226224a6c67d09de253446b493d926219f446d48df916a19f444c42678f3617d42fc8267114622a4255858d1139099e01385f9002a17d40f785f70be61e6c2108025003a237c25584a7095e0274283811504ce24f4492c9250b1a23ea49ec93d038e1f9c4b6890701ee13bc4a6c07d188124f649e87e70b1a1f6249ec0f719fe30ec277807d1225242e3fb866f0fe5237e2f985c50c1e1e6c4a4890b127219f433788df1c722532485c5f5127a071c2fb891d004e17e400a81ef004a007426084bd022a1f8404e88ff01ee01f461d42db8c1e0afc17e82db094212cc418c8df127219f433b894918b6253216dc83105fa0afc30782db123a236c25389210cfa19dc4988c5b126920c617b82fd057e183c44c88a3094e229433e8677116a1f4662d88b88d77182c15d42db804a005417b8303022a0bf43cd801d0be21f4446480f705b612ac04e8ba1042e2f5216dc28305b6237c35d8830910f0a6c3f5c6f10d0e1adc09947d185fa0b0415f879b014a1fac46f88310fa207dc13588868fd71e6c3f5801505ee186c17e8029004e12ac1e8890b11ae1634473854f1c2f15ac2d381e892171e6c3f582c10c1e242c4a0c5d30ae9216633e867711aa18bc4c447eb90b2009400a82f70606045416182bf014e029470b81b70fd5242e15f82bd014e0c5c253879b119203dc2f882db0582029448588d511961f440fb826b11112356141867711aa1aee099831b0d760a6c34586f492170afc307866691930c0c17e82bf0c1e1f543f084a711831f8c70a867718b61fda42cc1f910b21f444608831857e0af405388c9062e18d4317894d0ce225223f5c01d002a1fac4a0883101ee12ac04e890b00fa310a70bc025002a0bdc18181150052007470b87eb128203dc2558495013a0f444858e3d80fa30f471dc3ed187d385e0fc88590fa2230416182bf057a108420c80a7014a232418b8635035a14f2460c2bf057a029c25584a70b0e240c4608677062e18d448b485985fa237c255858711ad1f462f8828306060bf416d837306360aec37c868f0dde0a6c14c80f70386071c3f087d10fce129c2d58e148f372164307879b10a238ec4218e170cee17cc430861d0c520afc3334dc38576370c35a4e3b8f36214430782fd0c3a17142f9885d0cde218471cc38b0ccd1e6e225879a9c6f08242bc4e358d721de43894e338be61872718c38b0c5237c66f886689c5f0d7c0cd4df18842106405380a50052009c00e80150a6a37c40d64e2d8c060ac2621c0a7014a30ac62181a1186d099e00a802907a61f8c4908951114a240c1e281c704cd38ae0798cfa9c5306b429a4e2798e238960b88cf09c471a2c35d4e218a6206da70fc959084210644778df30cfa18444c086290cca199c1cb85349c3b0a3430886350bb9386e47381c510d1386614582ac85630a2c1584e1790ba210c33e88509c2b1f8c3f9867d0fa9384e03e87949c23007400a8e0f827e0272706c7910e7d316e314866684cf01f462d426584ca0b341334e0b89be057a155c28b05553826146862f0629381e146830e8767184c10385530ae90ebe1d982bf075d38165728add0ce62b82701c38b0cd138060288de09bff028c02780b69bfb12541f2475b8e421644342c6850eb502e6051825100a202e238ec7710e3937ee16683aa891b18342464df9809e063c05b4df780a60f4a1f3c3bd07cd37d60518053017137ce4c289590cee23ba114c2030af1088e11182c1045137c609281230a6a108401840cf814a033a6f7c2090a9e15d26f6c8470b0a242a6f5c03d048e37a60568de784f2379634e87830dcd37361f88dcc9bc7028c21a83bd00e6035c1f28031089a02dc15c80cd0252054c1c985278a4e06c26f0c0a30171377e3c086d89bbb085c13c4ddb85e20eb26ecc6a11baf1d8c3a44dd58bf61772370c6850dc1374e02283b7079207446e8c7210dab1d4c36a46db8f061b6a6e7c25d018536ce6d986da9b6300f46d880ac9b9b018c0404dcb8b2e096c1174dc9808a084c2ad81ce9b8f0bec1d8476d8f121db2392c7810e49371615d86ef1b871e4437c4dc1805e00641e94dbf8db21e0434d4dbd80ca030a204c0c3081208ba6ddc69b1b731e043534db78f021afa6dac6c11b671e0c3544db1839e36be34f86d38ee21b4a15cc439019d0ade15b82b9074536b62278488820703f4081803083c70e4431a831283af075c0f180309b570ddc1d34da9841215ea6d3c2030ae9049e24d8127099d) (q (ReplayFast.packedGroup 6 0x6dc3cd82670962243c47782eb130a19c44c087eb8b4a1aee2c6896885d706dc3cd849d0962243c20c801d00520f942c389750c260bac33385d30ae50bae30982cd0af1099e302828b036e1e6c4ac8267128a185424f8451121e0bac4778df30cfa260431485dd0b0e16344ba854f12d10bae3cd81b704ce251425187ef05d6127c487807d0c2a256414582f1055a260433789850716199c3f38833023a04dc35a868f0df219ac31a88cf0fce20cc1be82850ba6185424a84970ae60b644ba81f50d751f9e05380a5025a3882156c2f10c0a0a2c01380150559099e0db89590516108420c80a7090e099c16885cd0c220c5c29989851be6233c337851313022f841ac83071821099e0db89590c0a0a2c013801504ce0bc43f389850cde2604156c359055a16942d481ec8fcf02941c586670c6a233c31f8265111918fe178863f07591f4607781328c7f0d54115887684cf121c70f41b7836e099c3cd863f05b6229430787e70c3a0afc17e889911be19dc3e847e78c1e17142f988df116a19bc71c88b88c7f0b6c24384190052007425e83e5113a161c45683790b1a22a21bcc60f0bea2f54160861c85b7183c2fc82f70c3906de13384870c1e1e6c20c8029004e009400e8015052606dc30e85f50bee0f5c0f782db098212f408a809d07ca24941bc87e71062241a1bcc1c70b1a1f6407b8c3b042e33e216dc0270526005430781b70c3a17d40f785f70be6177c2e2879b04ce0b6c1bc863f126219bc71c89348c7f1e6c133860f036e18742ef85f50be617dc0138293002a07bc1bc82db0b8a18fc4b6866f12e21dae1c583b08c7f108428384870c1e163431f84c3122619bc48b838b1be118fe0e382df0526009400a81150c7e38e4485463f8506183408f80f7053a33fc37785410d1e23021bcc4210a0e00a400a83d705be0a4c141860d004a24844a8895d089e071c2c68903098604543f180f7053a33fc67e86ef0c7e15643b542db85be0a0c16d8379124225444ae81c706620a6437886870d6e163448184c31c2a047c3e6c0f702650de616d82df0cfa24f44b681c706f23854261858d12250de6141811f01ee1fac14e43098f121ada16dc4210a0e00a400a83d70526009446d88e311ce23cc0e384ef1b0e0f1446b84c3022a385407b8cfe836f1e6c14982670c1a121c30784210832029c0528025002a0af415f82c305fa186c18182db097a12dc08a81b706f2236c47187d50be203dc08f87cd117a221447b88c511b617c44718421014e141c47984ef19ca0c2445148858c1a0dfc45147cd814e0c5c317863511e619bc47b4379890e00a4012842108b60b0c15f82bd0c1a1f3408f8379124217c407b88d50ba62214465862f1c3a25743388960910b17c4306888491ab029c18b88cb110b0dcc451476b8d1e1dac2e04379823e0b0c16082bf057a0b7c3068487014e19dc1bc8885062e235448e893491ab047c30685f101ee04cc46a86b50cd21a3c28888c18e7e36b2442c11f0c1a174c4608577089e03dc1ec81330916216670686b486f319dc01480250842116c16f83790ba623042f880f7110a387442c48c1927a18a449a48858cfa0b7c14185f101ee04cc46a86b50c521a3c4bc88d30df207e45d04379883219dc21082df014e0c5c1bc85350cd223023e6c4210832029c052897c836f099c243802908420b6c25b84bd06060bf416182bf0f360b7c3078419014e029400e81b707d21f34442897d9c2a1f8c33b87f7118b18a47148668910b0afc15e82df05061834053811f12fa2484442893d0cee04dc49a86b50c521a3c18b86f9118a2e861b982ba92fb047c141860d014e113c2f880f7026a1ad435b868f0d0e1cfc37887391b5a0a6c23283190636150470388ca8f9b183446d88e30faa113c2f880f7023e04d435a86b70d1e1a1c39f87391b5a150423241b785b612dc25e83030c360bf4160879b0526099c30787cd036e0ffc2bc4941929a1ada460c9350be203dc46a47cd804e00545ea854f07ee385a0dbc487004a0054149811505860afc01381ef0f9a23040db891d85820afc4a08666836f108420c80a7014a14cc0db897d0cee248448e882a92fb24d441c891d81ee310a3e6c025002a0a4c08a88db0faa239c07b81c718750b6e17e82c1057e099c243860f0f361064014801d07ca0b6c25987cd0b0e24744758bd50b1a239a48ec419003a00a41f282c1123a2e845ea89550cee25f25eac54f0aed2e862c689710cee254248ec2c1057e15e44aa867d18b625e23e6c8d7120619f433b891318b6245a16dc267090e007400a8303013a0bf43cd82930c1e009408a84c705b61f743ec88250f9a24742258e12929b1e24378491d923a310c07c87cb014e028c494c549032d247605380a30a86065c3e580f91871209616182bf06f3029c05281ac85b7005401483d1090e106400e83e5057e0b7c141860d023e0b6c47d88db00fa221409b86b50d1e1be415d837906e60ddc49a88c5104a14a4464c6350cd122160fc81f7125238dc44242db823e121c20c801d00520f9416182bf05be183405380a50be203dc71e88d705b6151c0db882306ee228e16f8283042a083c6e2829c8fc31a3c37c82ba85b7047c16182bf0c1a029c0528135185630dc35a868f0e7e36b428881a1036e208a133c60f0f3610640148025003a0054133861d0606) (ReplayFast.packedGroup 6 0x108405380a30e7e0654285887f063e1fbc1d788ee8fdf029c0518195114a1f8c3f7880e863f029c70480a3032a029414582af057e0b0c17881ad11de203c46588e310560c7c45448ef8cfe22162d4886890ff029c21080a3032a142c0138015046e21fc1458885056522a60a48d1890ff08dc0538421014606542858e09004e00540f4887f10a222943f1880f03860ce4715487f814e028c0ca867f075e22643ea88070fdf03cc3f7433986720c8c4024831814634cc1218c808fdf029c0518c7119c205bc675473f8cb21cfa3f5c22b10fd1e6e0798ce68e7f108428584610d720d5c0db46b990a219e442e4689914a19e445a446184ce257433d88e284cf19e433f88f2836f16142c581b70cf225443f58954836f25b43f58978820f029c051879b036e099c458828305be041c27688a908c215244ac86b908f214140ca8981063217b433e88ef06b60d1443b88cf0386189414c86f30d121e2c32446b98fde22c421080a70146009c0128015125a045428380f7032a0d9c43b81e90386339a230c1071152108405380a30d7211840ca871188f220c2230c1070d7224840db8267116226042f6879b05be0a0c21083190e2221dc0e182990dde1bd4347868b0e7e1cf4230850708ee242a230c4ed014e02942a184b5097e12a40d7892d121e2514419860d089e048424583ed08c11c46454835b0e2124862108029002a11d428384bf07a11c460db86b91302041c477867d0a92256235cc79b036e099c458810711520b7c1418505125a17c435c831906be0d4c1b388ef119e21dc1b981c304e60a6437886870e220e8235cc1b704ce22c40538e09119e1ae418d83af11dd1ae60db80a711521e6c13388b1020e028c0ca80ef0a0a24b42f884ed05be0a0c14d86f50d161cf4232844f128a12b435c48a9820e099c46f88a8921712e4485890e91bf009400a8479022d06ce1c481ac835f06bc16781b2915306dc08382670f3622a4458881311be029c67080a318e205bc675842108ea11dc485890f09621964285490b8b0e16344ba89690fd7153c3f548df8832029c0518029003a03e4079892d0fde11d425184b907ca243c462816919120fb464348c59a360fb468e4107836e029c0518107032e204c460c6bb110f22b40bb87e782da31da35dc0a70146237a083c6bb036e099c458879b0fce243c44388c1020e17bc2d2896891831e6c0db82670d761f9c48788871162108420c80a7004a0054409810f096a128c4ac8945121623044628533130a382428988cf064a3552485c4a3096a387a462c94512b222c42108419004e00541ae887703d2070c4608533130a144c69d48c18c2238c2443c8b1004a00544c085ed020e043c25a8141118a2562083c0ef05be0a0c05380a50146066c08383190fde0a6c03e86f10d0e1adc09a811b023e04744a28833093a06b417583891be51f9e07786bb0f3606dc13388b105be0a0c05380a3004a005425c849f0fde043c4a2819b023e0c643f3835f130217b444347e78962127c70f46bb8f3606dc13386bb11620b7c49688c10146029c0128015022e066c3f3898106be045425684bf1c3d2356115888c9183029c0518197102603e448588d48fcf22c449685f10506029c0518025002a23040cb819b01de045418c84bf095a0a6c4ac89450dea13bc227868b0e7a119235dc1b704ce1e6c05380a30052009400a890f07a21aec3f389810b0e25d4309854f0fd617144608197022a248425489590cde19f44c28e3911dd24863098419005200741f28572918324b44588025002a204c08b80f909ea23523f5c027002a385a3f3c79b036e1ae63f5890e85d70e5c3f34267924a06dc490881305d6243c133879b014e028c0ca88c106320d841a58357097e129443b88cf11de1fbc4a28273050a0b941b9860d023e0e8438787130d1e1a2437c86b90576083c09b4925836e248440982670f3624940c885490842029c01380150a0e3824467897d11de16a42d2887712d207b418e81c51a6525f64ac84210832029c17883ad07160e244c285391066145c6aa83071a4124960db892110260bac492890e927b17fc32d4925814e028c0cd836506ae2604477867d088a256238ac68d0e2924860db82eb121e099c496879b0842029c0518025002a059c4908111027e12fc4ac850909e2347c645816f18a2354c10a82a51a7124860b381b705d6243c133892d0842028c49085090a1a12fc3f780f5124a31c40b7865919d524960538ce0924306dc175890f04ce24b448588ac91ab029c05188d49217029c05184f112b212fc3f780f511bf389c67048d59c4e3392456c0a70146322c67881691a3d0bae0db82670f360bac3f782f5115a25642c689690b4a2604462c67d0cde23bc3b589849183108405380a3032e06541b28506915b22b41f58015003a112c04d48ad836e029405180dd0f7d22a621088a38a921422442c5a503d920c62a4850685d700541f5801d0262027409883eb099e152400a802907a201f4496858d12d2180c2c389750a9e15ac2d2898105d620c440980f509ea3102418c0a70146065a31fce35026d0bae09880a70146009400a8111054a15240cd4267851606dc3cd8419014e00a400e82670962127448783e50b0e25d417588310c7e233c1c2830e90630d04467863f8c2616344b48e3717aa2234166863e85d7))) (q (ReplayFast.packedGroup 6 0xf3608d81410ed50ab642e867b0cda210c3b5886085030ab414087fc855b046c25f8107112a0a062a481b781de029c05188868237041c0db828102360ab422387cf0cea19b4479885d079a140440b8421126214343f14501814e029405181970f96150c28088b5035e24c407b8795106d1f3e1568861131219ec47b8825126a1f3c07b80f511721f2c40d47cf814e029405187cf032e150c0d7879510711f3e210850d0d76206a3e5c0a701460d5c0ca4447820e0a0408d81b7004a00542238861131219ec47b87cf104a1f2a3e7c025002a209408a4447820e046c0db8025002a19d433688f310ba111c1e68114888f009400a84470f970444344c357075d111e42e83cd89620bae2c78912855b1fcc33687f6823706dc0838025002a111c281811b05d60ab408742eb8a9222b43e985030f961f3c35d80f90fba12c42c787d8823706dc2a481b7088e140c41d82eb115a046c1e687ee8237111c17588ad023606dc281845d09621a2403e889d079a202a175c1b7088e140c0128015021e111c0db8025002a140c156c2ad0221046e08382ef088e06dc0128015101a140c08d80ef021e044409a835905e212741d6838905d5046e0db8447020e0bbc4068503014e0294456881f026a046c08e889103661fea448c0a7014a007400a86bb1872150c04e81af094a0baa40fc1b7088e041c177880d0a06029c052881f071206b408d8136903f0bbc40f883b88961e5a40fc0f3103e047409b480d820e111c0db86b70d0e1bc440685e508ba0bbc01280150a060444456845d004a005408880a7014a22a42a181af1122200c41d881e915311743f78891850603dc14d8319075d203622381b711222034281c5031151203601280150222203445688a10a920f32456c28b06b20bc42ff82ae91231a240838447036e13fc44888a9814e028c71748918962224444ac58f1015224625884ff004a0054156810f079a20a62c7889c8d13111c0db80a70146009400a884b09fe20a4156819b0d1121ee3098bd4904b12c44444447850206dc0838447104a2214258887b0cea2184444c58f122d21ee43d8842910b029c0518025002a044408a8365033521ee25888518b1e235a412c447104a1f5605180a7032e19d4460881a888f029c0528025002a150c28184ff035e044422386750fee206c49a883b1071111e01280150222029c05281af100e236c3ea883b10410a060db8447050120ee07a879490531f3c012801506be0d643444825814e028c0cb88c1100d1fbe45087e310051e5605380a5196e33cc0d08ce0888f18a430885470cc90a060db84470a920a02223c107088e1f0c33d87aa888f112c0db4281836e0a04223844b0f39111e0db84470896243c3d0426187620b041304447836e1e5405280a3003a0054223809d01b91f8e07a86ba8f2b0e2c1bd822b0f4d1cfe05380a50a5206ba1bdc0a7051a18d418b4281836e02940518025003a0054140835506b6043c1bd87d30f961aec07c87dd0962027406e879486f70a040db8107002a00941aa835b021e0d0c18c838b014e028c487873f076220941bd8895103e200c0a486bb115a05dc63b437b85de181c14185e7079a200440287fb03ee0dec08e82bb0df21a3c377829b01ee163c40684b110151cfe00a80250d13043c41f87fd079b03cc35d42818716376c14042eb823e047441442818146009c00a85a703de09520dbc1070146009c00a81b7050221443f1887105da0bac49688a908c20e2c487888903ee0f3412a83ab0b4e0bc40f743cd92ba1784230860706320d541ad83430d12203c465828301e60dec6e2829a85d716a44924281836e041c33c867305d60a0439f892085d721742d4883a85030f341c581070cf206dc30380a705da1fbc43d87f3121e22440fb82eb110a0a0409b86b50d1e1be415d837b11a60a341a1830e8503029c1408283050a1a244698355061d221603e891308921f0a175c11f023a252417588368fdf23bc1e6c1070cfe06dc4428460836f041c0db887d079a1dde47b867f12c10f3608381b708c20f3435cc8510b1616944a846678ef21dda1e6c10708c218a433f831f908618442c2858b11d6239c2a78575059a199a0dbc31f020e1fbc49281b70cf225144878891075e242c40b83450456234a0dbc1070fde249435c861712da163c2c58939120625442648601079a06da4b6c925128b0bc43b549398c22163c2c2858b120625544a8854f07c215ca496c11f023a24e4175882a924b24844b0866d12b9248633c86731311243e05282649217059c35c83af046e009c00a81e906de242c1c286110c6a199a3f7c107063e0ebc11b8027002a0d7c1ac81e90fde23bc485c015004a043c48789210ce61f8c48588a492431fdc45c890b81e6070c485490f901e19cc40d490b814e028c67f8ce302e231ca3f7c10710a219cc430838b0c521fba477c38b10ff184462d48318bf6196a18fc10708420c7c284850710fe064447783af046e009c00a890b0cfe210c2d281ed1c3620c2485c237004e005442885a503da25440e2883091df108428383af04ce22a62d4887090ff0c7c21085070a12029c051865903290ace14582b2863f041c23c847508ee0c7a43ec6730cea238a3f7c8610ef718443334769814e028c67d8d2702d2324a36bc6d70ed21dea39fc5a910f9099e4778266863f) (q (ReplayFast.packedGroup 6 0xb242ed85748f43087404e479d8072156c10a875b8eb60f223ccc03301011b163b186c48f2f084c6f5473f85220a3c01846f18066085c6f446eb8ea61baa29dc03f0de114de29d84150a6d1cde20b841f0a691bde3088391119119a6308866887ab013420283d48d4f0a2c08282f5055d0c3e146830e8d2b06e46d844978d4e1e043484419990605c46a3437b8e6e1042187c38f061d099e04082618ee21a520d9c419014e345c6a686f7075e09840d983b1070a1e643d087a7029208ac3cb835b0f3906ce0d9841904ce0bf43d587c284cf0dec1c5873f04ce1e6220cc44b0367029466180a71a2e10640d981af1a92068441b882b107219bc6a64419892e028c05280dd002a00742248418892f029466180a71a2e125c0d08d4903660dec1c58267814e345c0518c83004e005405287a7060e05246a0879706b60d5c3ce822b04821e84698826703d1125e37b879888331dac17d82f9013906ce21080a70832029429c8533092e06ca3d5c7bf0cda1f1a130c0a5070e09823cac2c107610c2e142814906151e46142830a8def029c05286f68f1f1e443c7476989ae06840a6471b859e0ec2380c6b901591be63c1871a8def0e241d882c303591bce0a68db70d351bc605583c70d731a9438687228d0f1ca43b886aa8a4b36ec0604503827e026227fc7790de50a6e07b82ac836f1e44380411b836e046c222844b0f5d06de08d8549020e1a2c08d81b708961efa0dbc4ff002a046c012829b05d20b8c2928503075e0d6408b81b71005149622587aa853713fc08d8107004a005414d84a90a4a140c17c811107620ebc0db8387070a0d743db452582360a6c25484ff014e028c44281b7032e201c3ea852505d50a6e27f81070d16046c012801508960a6c37886f9075e0d6435c429b820e046c27f868b07d6132c2258419003a00a41f280a7014a028c281819b032e0d9c1a9813905361f3c0d683930ed219d437b87eb11790a6e1f58419003a00a41f287b50f2a048405180a7032e03bc0cd83650c0e236c44c85e5089e0a6c34387411b5a14643b447cf87d6106400e802907ca1e5441047cb998e068468d47b79002201411587fe8f2b19d43b4477782e23112378c3eb0832007401483e50de11da63bb86f18ed2169437847778b4a16244b847698c2208a2378c5830b12259227fc11b09fe12d4083876908960bac3458025002a1efc3e386750f56140c1d783590de21e5a3b4c54702351be63d587bf0cea1f1a37bc8690cea21da2bbc2030aed1bc608781b68d73045c0db879684d7183c719411b8236041c013801504d60be41ae83590b4a07c4192c221059a0ec2135c10704d61a2c14086b9059a0e5c37885a506491bc63088421083215e417586bb892a14d235cc1070d1621fc1404325864a19fc473857d11d50c964a8857d12a909ae083868b064a0a041bd86b9020e1a2c19280a5050209ac446822b0b5221da230c46b0bb90c96083868b02360be41a3835d119e21dc1d8838711a90c7e1c483b084d70e54133c1ff04d5046e13382db020e099c14582f30bfe0abc18f8629064a046c32d8479099e029405184610126037235cc8cf117a19fc465468f8baa196a133c10704ce1a2e30783011c650f3616682bf044d099e083831f064a099c2108025002a0f342848117036e203c403867f10250f3618f8107064a099c1e680a501460374230c7bf0f6e19fc3d543cd814e028c0128015032a04fc08a432585f20e2c1d5431f875e0a061e68df284cf029c05182670a0a066a133c5fd014e38240838027002a099c14086290cb6237c23088cf1162204c19285a50b5225a418f887688c318442304281820e0a046f9861d8c1e1186180861c8503041c17c82810673183c30e428185f2108420c80a712b2233c4588813130a0c941d58389106614e428b81491a5d099e2fe83af079a18a432d88df04ce229433f889884cf029c7048027002a099c465880f11c60c6c2d285a903e22544140887084cf029c7048027002a19fc1338807046e0ce42d288e7063f07c4140c1c90ed1046e210828b0bfe0bd4157865b020a042c2844107820e118433f867302360a0418f88ef10c2162c2d28970863f0c7c1e6446182360a0435c8106863f18a418f43cd90fa1dda0dbc1b70d75046e083828108c224941c58dc702350a0608d8107014e028c14083cd12510dee1c8837a879b029c0528547035e12a425f84b501de041409f83cd0bca179c45043cd879a005401483d10c0e1a2c4258847109e20fc40e844f02420a6c343874109160fc41f68c4c85370a0c05380a30de21ce414d8465063213b40cd468b879a20a420c801d00520f9430382830dee1a2c18c829b0dde1a3c37c858f0b1637b447f8823120e184c5ea81211c6e07d415d838111051a2e14180a70146066c2768795053a1bd4345873d08ca163c22788fe8f2b070c0e3858f10da169c48346f78b1e23ea346c68d0ded0f3617682e3107d0ab6141829a8503046c25f8107050222543fe4281823612fc08382ad0502151c22582eb0f8e19d4428884285d71844314866485030a0417585490d750bae1568025002a046c25a811706b20eba156c281023612d4210850d020e046c35d8141055a12fc1e682eb0cf621421e6c10702361aec0a082ad027e12fc1e688890cda1f0c280c0a501460372223c7890e71) (ReplayFast.packedGroup 6 0x113c2448465088e1d0209cc14102720b62671c0491c1d324e03b82d898e7012423c813f0221316e247845a818303046dd80aa97ab2f54055440984b206e420440118dc20042621c25100a202f2620cdc90daa1c844734c3d8d722282379c1a10de52e865d0887098770be41104c37886206840624c2b848e084c34a4c11807e091c2ad8be1815a2f5635c83c897431aa434e80ac9313166c2cc85dc92b300fc12c895910e1261630182b2930303840b4876892fb07a40f68565055d25e612088b092eb090445248b18b2e06e44584971847a165c3d786a506f525b63b285dd0b3610924b4c58914a52596397874e927324e43da48e38856238a4b0c3f3107524c6218893092bb159c41147838f6a1e0c3484119885a15bc12f83df0d0e21c2089c119002e044a4acc6a90d3a255611e80ac907700cc10a88e710761e624a4c5650abe25224a8c4e70bb924e6349869d12712096329864d0eca20942ee49498eca142c284864d08c11cee1c6873a928b165c37e4939847a1eba49ac17708be14ea498c1a1018124b61f6891c925336ec43847878d461a6c3708db90f0d249601e81b9016224866df8dca923b156c1e4491788be0f1a489c7810d521a74057490f8d3602c2485c0590ace0f5a483c25b0de1240e2a7857491ff10cc44248998856226245ac433116923ee10b83f3010220ec1e348f78b361664479c46d08f61772477c72311d71a9405548e38ab60fb447148e78ab60fcc1e448e3879215bc38c872507bd1016026847d0809237e2fe865a91b7114c07648d781c205b40a648d59b720302469c1b9045d233e38c84d50df910162028832919712541f148c98aae073a460c00f045d22e645c822e80d301a404b48bd8dd6377245cc6e306f522d602f8dce9163097c11748ad89a60dea454c4d5029d22960bb803b016115a62b085690bb9228622f83ca913b1d4c2da48998ade0f7a44ac3df112316d43a9872a82bf03940af488d806602aa444c4d70de5221e02f80c0910b017c12f80c290fb10f403980d290ef14e440fc63507220c423f5c25d10e100160d08769000a03023cec43d00e603323c4c05f0d3636e406147878186001c11747839b721e0612c88708ef30964061449f887e127a3adc3b70eb51dc61f9879c824f185409346f380761bca3b7c1691c491d66308891c8eaf10ec6fe43c7876e0f1a1e5c3b707950f261db83c889131834244474d8c1a36b230cc6070c31122e306848a8cc7182433146618c1219821efc3b907bd0a661418298853b0a0c14e43dd87720f7239dc28d0fd51c5e21f881e8e131c5c38446bd8e2e1af237dc7790df51c363bc873a8dc71c3437146c98e1a1b22358c70d0d611cbe3c1872e8da31e0c36847458eae1d1239ec7570e791b2e3ab86ca8e6b1e243c347038f121c0a399c7710eb11ca63b887288dfb1e0437e46818f021a02398c7810e9917063b785c088231ccc208472f8e62104237fc73508211bf6397841085771bfc15d46fb8dfa0aea341c6fb0575004634180108d031a040084871885a36f2436c04d07a50f561dd83d48aef184c2bb48698c2638da430c6111c0521760538e0a90a3184c6f742298c2608a20b0c0a702c10576053815c82c7029c0b14165814e05921f4c3bd07d10f8e1de83e28197029406540d3814a034a332c6110cc90c5e1468316862b0a3418a415f814e057a22dc3bf08b502ee05180ba817b028c05e40b5814602d2335c6110cd503b614880ec855f0a2c157484f8c2636a22bdc6130af515ce30985728f4f184c6d345758c2615d22bcc6130af10f961de83e48aab0f042aa43cf87760f3a1ebc3bb07ad0f4e1dd83d2837f0a3c0df40d1814a0342066c0a501990ae605282b8816f028c05b449b8c2a126a2e8c5d10f4d1fbe21c87ee9097028c6fc4847877637da3b1c45d0a111d863b087518ec61d42379c16901c21bcc058483b8df21a4a3b2c4dd10751aee21d86ba8ea71d4c3b248438cbe16da1e8c04d077611d420283d080d301a403582d88d331c3434c40a18d3a02aa04fc09f002602823b6c3bb08ea01641e841f380c61e620f5c2bb0b821db437d401983e600640f5483f834a0b6241dc4db0bb920e637086c68d831e0c360483780560452419c3bb07a1207e05284e50352207a415cc851aa605c468c4085842e0212414c6930d3b1e0c34e4825877e1092411c3bb00b20f4a3dac033100d1d2605387b483c70a340f1471f8e921d8c38f4821873e206a40fc15f003e033240ec6330cd1206e0198217015a379413f47f3961e2bf43398b128db31fcc36c481784921bc2409c0670092025a407c80f02f605cc63b480f991605bc68f480d941e281c3398a0a86270a34189480b8582098a376c70d0dd91b3600986cc900f085c6e6480582a2002c119480381ca045a3fdc02103d91b3601081e8810f1d5c3664085810e000404246b38ee21aca3fbc0e102a11afe35f87f38f021c623a1c7790e8514d60ff8262893f127c29a4311851a0c423f7c0a500ce0364066473980ce0354067430986121ce23f5c62f06211f8e1e085dc8fbb101c22647d98a8213e2151c2a302291f5606b8e008e171d8c38546a58e1a1a923e9c6e704f51f3e36c87810dc91f1e10b80808f87028c03380d501991efe05380e51c151ed607284e502bd1ebe01980ac8f57185430885328f4f)))) (q (q (ReplayFast.packedGroup 6 0x6e444e4e218372156c7104ef7884a1f8e1df87e29bc7035c1fd8e351bc61e741028e4e90bb062426f80a30872393400b801b10b93bd620088469de701cc3ab4e139c260f22204c2110472017c01b840901011f1e1f987c69de3014c23a88329ddf0fac5c34eed809e02f2204c6911b721a4c36d84089dd7134c6de4ee987e2226209dc0670fde04ec392435186a21cea773c0e502b920ae31286448bdf17bc156480f901e20aa772c51519253b8e07c84f11cf53b8619d81c905310bbe1778b229dbf11e4157422580f2089276ec2f90ed518fe08e82e70c7e2e0a76dc5ed05593b662ff8e18911b33141838cba85c7179c1714525871a0c5a118c525111905466ef8db7046208b4207800b02a13aae2198eaa8b7b189c33144898b7a122276bc2f30c0607841584ed585ee0aba769c2f70bf23862385c70b0d41002600480c2922708f4489413b872604ea768c27b1bca02c2206c0db0819140e02485029d9f17d430e47618b721d8428d4ecd86b60eba765c1931d6d3b260c480bc9d8f06e46e54ec58cae1772761c4d9086e151429c4ec1830237fa75dc8b504ba3aea443c431110d3afe12c8ebd8ef23aee3d082789d6f014475b4eb980a209346f04eb7849a02f271fc5971c7d3ad612c82789d670bd4155413d809604f2117c597037209042da8ea3045d232e21d88ca9d573aac0614eb180da026a757c41d00613ab609f809e91ab235403f4b638cee2d8a3fdc0130ff53aae35787530b6d3aa601083b307cd3a9e21583de912310ac44883de9d4b16d4751c6e30ecd3a8621a83fd1d3f01b41f34e8f8a9e15ca6f3c24112f236fc4524dcd886a3a3a392c067057110360238de08817018c1f887251b9902be12e8de7015d0036205800d081a3a7c18386c70dc208ca74fc30702e6054274ec2f305553a6e15281e89d33086c0dd81e88b67165c2d94e978aca157c2ee4e7384a602ea5c3c5471ce523ae203804701b610d45c388ea890336dc6ef814f045a067c2404e95807e0f1a41dc3f300be20ea749c41f0b3e1432748c4350a923a3e1fd844c87bf018c1ef4e8d8a8a11323b1c1670ec53a2e318877a9d13171c2424e879b8a38ca475c3fd01b6113227cc4f911d61d2a3abc3bd07ee1d5a742c07308d30ef43ab446388d216f423147cd85c21f32649c1210e990b8e171861880eb01d46494e8385a6089a740c08f05fe051273fc435086e126a2d9c65f0b650f5e02983d6824f049c26243dd88560f7241bc055106e07c273dc44f08c9152e1c48e7a83d7152c0f54e7d80e610f41f24e7b85f60eb273cc9ab0b16266a73bc047016d39d61fb83ce9ce710dc2264e718d3e1c74473c04511cd39be01581ee9cdb0c744fa48878342221a597c24b01612cae21c80cc964b06440894b238bca1862294c529072e19aa58fc19301792c7658e8b2f16460c6c5954b1d963a2c941938b1e963b0c841988b1c888f14542234e6582163992735c03f015900166db8db908620012734c213052e074a5eac03f17a9399e09580308ee30edc3b84e658c0a0ac23c9c7350f25398e34685c09cc31a343c64e5f836e1e1272ec03f0e020f1a72dc05f0101396603a83e6986f015408748fb807223ea3b4cc371b6a1da21f0c49b07c2133a292c05f0a49395e0bb8e471cab376427b4e538df2245a728c4a107c9393e1c982629c9b035c05b413b8132026c0ff813a9c9710e422648d789aa235a724c6c90e951c7e38f84f69c8f00ec0bb80aa9c8b00fc0554e4385b607a235ac11f05c204cc35a86b71c1a253424485bd0559198627281608c5b00c439f820505b118ae315862d08490e0e1c186609c83004c01081f09c7f096c1184e3b8c4e1e4271cc5eb09ea191271bc357075938d6039843d019d38ce2f582e706620a6a5c3c06d07ca12a404c4b8386ee0e8a353c3650d4d2e0608e87cc95d32e045768aeb0afa2ba25c0cb830b1616145c04b83970e16045c147d989a61f62718c7650c9a141a2c8c5910d0a1caa717c4170e6f1cdc715c533072e1dea6f7cdef02bd38a6027818f0179389e26f816291ab2354348448184ae0342238c59b0b32120423885dc9c4b36ec47f469584821a52710c215048236c23d0cdb90dc904f609e87a09c3f06e4022855b1b9237441e44e1b8dba1b4c6e44e17803e027270ac4e50369380e23785dc8e9306a43a44c418c06380a0e7c1b9039d227601c8c408dff227437f4cfd84ae33f2189c62f062524b60dc80451259384e6e881ce9c1f153c2ee4e0b89c613846ed44118e521042704c49907c9380e0f28e188aa711f42a94e01887e06ac3e140c584ba03126fec06d077a0ffc3ab4dcf8866373a6fcc25d10e21aac39488989bef36e46f9c25f10e1349e1698262925b24b46e88dc890bb349c42e4df18a1614242fe862b0bb90e4631a83910ef537be1c78162922f010c48b4ded887e06a43e14de980ee15d41f14ddd89d2139c6edc55d0ac61772392c6910e4a2262361c5b50ea61aba2a9c3f71065081e39486c2837f081c2a981be8287150c283413b828604ec16c4dbd885e1bf26d6c2f5055d36a61c683109b4f11cc4c44d878d361c9435186e11132001c6e54d2f830a03940b14d27834e33fe21281630c6e0c4267ec19f01a50a8e0ec8030828305041514cfb8b2e08ba67cc06f00e20b6241fc1a7107d33964c48424888f) (q (ReplayFast.packedGroup 6 0x21272ac4d308be05dc72a88a49f930e543bd4fc7802e007c04d4fc59f56098a7e1c3931e212da6336867316d123be01f88ef079509d612c82750ef111f6200847d10653f0603b8f889f7f08247c44fbd84a62c7a7ddc01300ee240c1e94fb9830e1c5a7dbc18d1bfd3a3621b8e8c9f6b011c7804fb3806602c26c7c1871d6d0a7617080f7053935e66bc8249048e35fa6bccd8f049635e27d8c56710d93ebe02a82a503e139463368a0c91b7288c51345558b321552094c4b71ca1040609481530202236a7d6c3ed1bf13eae067839301993ea60b880aa900b05bc12480b08257115c09580ec8d931b2437188049e53019c16482c71e52098c20980ce9f4f01cc21e83e69f4b1b040a646578ada195a7d1c2c9057a089c1474fa18006372a7cdc2151f350a3e147828b00a209440f44f9f847a243a7cec55b17ed2e9e1098ba69f37084c5d441ef851e0a2c2b381ee9f330ce42674f979b96096c3e7c7cf04f13e5611e824117ed29f60528a7c9f23096c7c847a184262fe213ac7a104e93e4e0ab819a9f2309645e84f8f80b2093c7b249f593ea27f41938a0c83a303dc4fc4041837201040e84f8d8486243a7b2c28f0516159c0f8416589ca059253ec0671ec929be53e832714dd3e2e2f6882a9f1315442ba4e8f84523a3c1d981ec9f0f18bc32d47378352034a247c4170a86123c39b4ee980c63ba27c2c7530b653cce0728f329d4f00dc10a840a91c7018c47145918b223a9a7c1c9891ef13dee2b78ea49ecb0eec026873e965f00f459747f790721fda762c40702751d5636487549d4b165c7528cfa9d670134201813a90e721940e3887283a30a5c0e84ca7847e329a639ceb3013d1a3e2e4868e923b064463946d98db2247235cc6591ec919463288ec4881f156c35c414f9ef6332a005c14b029e002c20782329c2b38540b14f8180ca238a46ac43311a93dfe1fd84689147137c23c88a29df301b41fe8ef88927124c22d400582e200127bec06d07fe027430e84ce9ef705ec6624dd9807e05ec6ec87d88d7b1af409947d98c821f62487c597121d1aee2a386ba8e1709043854d29848234a27bcc6590b591dde3bb8c509d2719647494f0580da3c127bbced30229057e0c1815e921f00fc4874f7585160a3c0f44ead880e3ab2758c3fd1d613dce2038b869eaf0a2c7ab4a238cba203433a867714453dc61f983ed18cd3dbe36981ce8db31b6467d4f6d87f60f9a35cc8a50d72228237ec4310df93dae32f8eaa919f233c48b48d580be23527a4c2a51e923a6a7b4c55717c1243e219825f0f0f1e1c0564151860e05bc0a8890e8ec71a7437c87629ecf141c230c47708c13c8601f85070a1611740b38f209ecb137c0c5850a9e5f0a947974f63860a34ba7b0c30702a13d7e0c8850e9e87038c7a14f5d87de07ca0a0c05502813d6e10b840a9e4b3c943514f59827e11e42674f5785e20b627aac073087a0f9c7a9ce350412393a724c3071c7d0aa623f82a9022913de27b8e4911ad13de26a845f02da13da7a8c6150c2214da37fc5970dfd1cbe397875c9e9f3c34319877a9e9b183c2664f4b842a073a79ecdcb0f9e3cf27a4c02b186d3d1e1c5866a98b711bc62d4b2588f22c927a2c63706293d0e07281b098b7039c62d42ef85de164a7a0c6930df2239a79fc1bd0aa93cf612d823b04f5387e11c8e1e9a4f0b3c6934f3b85160a3c0f74f3983b60bcc1b082aa923b011448e4f378ade195a79ac2cd0361087610e821b05b13cce0c181629e63049416c4f258ea6195e2cb8656964b0a945924bed887a3c920b2c43f03522fb40b2470384b616da341c7030d053cbe0728183186d3cb626f81609e2f139478b4e4f8f3a393c71a465784b616d2284cf2b0a12195c3b24f2b8a16143c23b87649a5f137c6974f29814a019c025873e8edf1dbc79481771a3d3ca63b78ce08547079c1514f2785160a3c0f84dd99bb202c2792c6130c2a01cc1f44e939d2616b2675cf2502f605dc6754f259aa605d46784f239aae05ec6b7471f88be1c7c48b4f2181621ae41e34d858482090c6c246bf922e1afc46b4dbf8ab606e47094cfb837233ea6dec4d30b2e36f2385cd3902e2345219fc0b10e160cfa5f6c01f01990046008822c97cf2f9c6df859717d93c7e072818300aa0a9408b495189d2254278ec3c90d7225526dfc285050e00fc11e8dbf12a93c6e20f85ac9e33006c01781e8853f0a7c00c4f1781ca059278ac4170b593c4e2e285d30ad53c4630a812d05b1210e21788429e1f0a9400c4e13808a384a734c0411cd13b8e2f88ee28b6710bc2d946f389ae1bca5c0c2e11701238e02288e2924b08f44924ee18bd23b82006c00f001938de1788e36926b0edc49a48a18086228274cc04b1d3116f61bf85bc9c770dfc71d4c5b89c2316a2a9c0570aa53c3621f81ab072a034a392c0d90e49399617a8e648d4f17fc3534f0b945e283c33d8a3091330fb444c4dbf9b7e08ca0dac12503691476269851c9e1301241de80a701ca3aa40184f078a9e1e9a782c3ff19c53a6e02a8e9a987b00fc61e8e468ec73a543b18e448a770edc29d47bf830a1efa436c40310d93c0e2a48e4a828713640a14f0184a6378209dc0d902751d2e3a586a51c8d3bfe1f68bd49bf301946fc4efd81b21fbc72787249df700fc4aa4ef9886a0f9236ec0db1ced1b4e36986dc913b) (ReplayFast.packedGroup 6 0x292a22dcaf515fa13c452a44238cf219bc5a14421937a29321eac9e513a6278c2f0882a845b108c75741d58842106c018416d95b208ac5684095845a0ec2047c21b151102361d7835506ae0d6478d808d1d2612d4285408d875e0d5c1aa845b012a023c0464095808e02f2047c2f5075e0d641a0835706aa3c6c18f8160811b075414582f5075e0d641a0835706aa26e436b8f1b1e2a0c6404a808d011e266450f89b1134226ac4d989a90c4a0df42f4866f0c861e4c331408f811a0ebc22d8091011e0d5c16d8a18811b0ebc1ac83551372116c16d808d011e02445488f890b5902361d7835906aa26e436b81d505160bd478a8f1b011a02561c48f110a6606c2046c3af06b20d041ab835513721b5c22d81d505b614e409f876f011a0254256816d136a31fa0eac3af06b20d54260834106ae26e436b845b096a14fc78d8f15027e12a41ea8b23071205843f7853d081a112c2d68f8903aa1dbc4d789ab0afa26b20eacc7718da322c6468c71190e068427b408d875e0d641aa82db08b60d041ab89b91e3605847398b99171e277c02589ff011a0754018812b01da114c26249ff80961fec04d49df85ea399411089de8a2f145c526445b93720ebc17a8145054a087c1ac835502160a9c07f828b05b62c8c1688f1b0b5a3e244c48a91095a116a4efc62702da277c6948c7c93730b3459149b79c3e339a316c0710c59189e3138eec82db26e44db816d1cf126ee085814482db26ec0b8816d18e926ee65981691a2126de4db89bb029226a433c89b09377280c33c89fe936f26dc33c89ba937326bc50081491371328633c89ae9927328411c8c989733108c2d6462d859a0b543164b8f883a16b2316c0a50c5a033a5aec071019914e678a8f1b0a712c8e17a83b086170df41854a37865620aa4d3c9a70bca26ba065c0670195145e52b8517146d2bce4d889b30cda26ba574c26d13352a663c785bc950b162c5784a5385da2c8a527c6790cde2a7a50cc969143129265248a5292d3293c2c68968949f2a642c78a4e93bf275c4f1858913bd28862bd8a90943f26a44cc8517136528665748a848c4f059c50c8626937b2bcc27a8afc936b287c51089bd0a2626d2510c5150a2e28820a8c24302a12c261c481b096030bd407f8b00954319cc5504a9595262a543368a9695af05bc68d4a89837607b2543c51919252a0e546866d1511287e5138a1f0a3226da540ca81151613bc5414a3d871228f2528c53714723552524ca490b06163c5284a49949216145434a9b96ba161456b46d78c220e2c7ab421985da086436b8618947b28f40d64a539512294c2c38a9a960719b457f4ae99492162c5444a9195222ba2580c2af0b9203b2548ca910afe16342c48b0895232a442c1858716052a46580858f17312a3e3378b10947b38540ae4a1989ea13cc50c4a3b89ea13cc5c74a39947228ec5478519152d28ee28b8515152128e651d8a390a2628f2595c07116553bb631389a909de269a313c9b1143613c45124201895a0f9c24d41fd840207f21c1c6270f1e096c1c14ed98ab608547094eb380ca0fb408c4e0b89be09d26e4c04701aa37825f9c1db1db107f60fe8030913b18c4332483983223a4a3e3c45f1cad074e2a08e56839b074c00181cc8ef31de46be821718b91de6109821518c112062ec85d309d50ea601b8f4a84eb0ef421a842484670634776422d859a0afc10f400d9a9a1f1c6ba800d18ae036c4258ec11f6e35c46ac84d31a4a103411b86dd02ce036c5f98bf5017234fc1d481b9045a334475984390902358c3678dc8845b068412c8838801b1f1c6ba804f1a9a00346b8884b1c523ef406b823704a235646688d3f0862017c12c81b9042200dc3bc82750d521b4436d81cb063608b2006c7c71aea013c269889d1a7e382c6688e4d01ae10e40b3818d030237846ac8d25046e0ea40dc800d1dee08cc36f86c51152067c3ce80d11ad6095c21488b89def165c6bb4e0b8f8e35d444e8d3f1a9a0844218805f1bc7096411c8ebc913b02e462180d702ce06340c08cd11ab2349444381a10d521b041d488a88f8f015c6b18d4d1b6a315c02787c71bc202e411b889d1a7d1f1e06b8cd10f8e1a446dc88b51aed1f1e06b8cd100be00e43e348918b2e2242672c3bb1c1633926dac0db1ee51936326859f0ca63bda43bc4e51e2e057c43b4981809e378a3aac9811b6a221a28ec8d70eaa14727e1c401170d11de23b81429ddb094c7764839915220e41164f419e82396a76cc2f31db1192e0ff8fc28c8f191c2dd864a9dbf0bdc76f43a9860e34921d2c28b05e60b6215ac3a9056a0e927efc5411aa52d4e19d832916a52d5618e8335065a2d5273bc0d51ced0fe602683f900da027262cc217042631625b4c67516d13e2e1938f8a9fbb0b9c5c142a980aa0aa2763c2391d8d3f6e17e83389bdf03946f741ef80b207ba7b2c0591ec90a762f8829c9f0b29f47594cff814e33fa3b0c42f0ec137c620f8df08823165c2088ee88e573ba42b78f850e553f6631884248edb10043b64fd795862ae428b8aa29fab017c47d4fd381c205b43b44fd181ae38d44288fa68a070ffc2814fcf81ae212a742c3fb1d0922462b7825b11213f362d388469f97127473e4df784ba1e5a494c25d125111f601f80ab1bee1a6a02bc05708f9031621980c49de31004778408587e6))) (q (ReplayFast.packedGroup 6 0x3e4416482c704d2036c27885d109d23a8422d82c70bae0a3c3bd8c1717f21e8413b44f18ade27b2192c5d109d23a8422d82c9058e09a45e78f9117a215bc5658b1904262f2c2d3832489d3174422d82c9058e09a42eb85cb057a13a45cf82170ef60ce45e9846315a2108456684450ce62b1a274c5d108b60b2416382690b960af427482170672118c2108449138113a62e882c9058e09a42eb85cb057a2eb412e877b06722ebc25fc421088a11244f589ef0ce627c222dc2bd0592089c203845a895b30342b78c0688b70b24163826908b6118e7c88c0d04be2f3222dc5d10b961874210c42108b62c5c5a485a70afa2d1222dc57f0b062c6c2d38b4e88432d1c58c8b510b4e16245a643d584ba10cc75e438190523d72192c04b1e750bb65698ad5064e2b8a13bc2c9058e096c7638263155e2b446ef85a90dca2b3c338827685470fd4423422d8f92086633a87c0840327344e5857d1391079e2038549089907662c1896a8367085c5d3415d93f20c6c50141478a620e5c09686690baa126a085c381023a1f8205ac56319c9023617a83af06b20d5c1aa808d0c0626840a38089036602d40a2810b054a025411980570ad6153c224815d135a1de4084cabd1566160c55f40b5875e0d541ab808905ea051408480b5054a03fc08580ef0366051c4d0834106b20c64145862703ce18b44d689d9133a27944e989e303b217943bb8a370f161c3422d8463095a0fcc4eb41e78c2a18446048bc117f6091c1ea41d993ca1e4c4f141b38112051c1d7835706b20bd44dd850e82c301ac04d415d884213c4524858f0b0e28ec29e4089811a0ebc1aa8357064a079c05e8088812300fc38083ca81130864044809105ea06cc1d78325054a051c4d0808d0c060d5c1a0835905160ec4168838902ba076428784c50cc6115c0b08661088613a410041d988a608b4076415d83ce07640ae81d50a16198a10cc1b3075e0c9415289b5028e02341aa835706820a2c3f38b2305a20e2410c801f02ba2524331421983ce101c04d41b385ea0ebc192808d03ce26d40a3835506ae0d0410c84a3097206cc065809b1f8e28f403586d70a6e28e41d883871a92267c574899c83670bd41d78325054a086404681e703b226d40a3860306aa0d5c1ac81f501120bb40ea838305461ff440087ff04da06ca1c1c3bf0776142c24242ed86820a9430183570516114c07683b1045b0b441c48f2d02c21214274856884330bd41d78325054a051c4d0808d0c060d541ab834106b20a2c10c81f501220224262861507620e241c587b7045a04ac22b866102c213a473f82019c1e0802116c1e703b2180c14582a3045a0754176421985ea07d41d78325038226d403c814713420d541ab83590431032e06583b08433267c4cd89b1134e26bc4d4899d04da07dc33c8218864b023417a813f1c590bb631d87e2828f0bd4046814703c20c920a3c3af06ae0d0417a84f7097e1a0c17a83af096a13dc0848233054a0d04046870907060bb40a38603106615ac1d883890a9e15242c785850e162a6c55581490b791c260a383af06820bd40fa844b138608ac4e047058cda27422decc79047231ea27bc2f505da0ebc1ab8341028a1b7425f85490b7a198a1c1c383028e26841d78341089613da341c31f1dcd16f618f815d08963f1a27bc9ef045628021c1c2f503e90bb617a81f5075e0d5c1768a41070612fc5314383875e0d5c4d0858f14c90bb60a389a1075e0d5c1a0835905ea12fc1d8838b070609b417643839a9a0e0c27b8a550cda295a27bc4f70b1e2a0a27bc58f15150e0e1158a7085db08ac5224147896a26841d7835506ae0d041ac82f5028e07d452c8a3f14b6297c52e83b1071629843368d4d07061dcc2de41f5870e0ec20a3c9a1075e0d541ac814715822d042c784bf1669051e4d083af06aa1a0c0a381f509522cfa0fac9a1075e0d5417a8341165218943b58319063e2d0c553830b0e0a1d0c54341478d060ebc1aa834105ea051c55881f50ed62cb20fac3af096a0d6418c866d0c4226e20a3c6830bd613d41d7835506820c6417a862503ea1dac561866d09ee38e43c281b70f1e051a0fac625050a181c2f584f5075e0d5418c82ed137a0df418587050e121e3451b866d0b1e276c36b84a903ea1bec09084bf1661276e1d78355097e2cda4dec4b5075e0d541ac831905ea277c4de89da93bf0bd43b549db863e2aa24dec6250cda26e64de8e388d0712d44d083af06aa0d041ac831905ea2ad459d8b2705da18943418b3d0cda26e4185831f154926e64dc87048d0712d41d7834106aa2c9c14289a11676181c18c82f50dae12a418f81f516722a941be830b02421a0a4dec78b1373199c2de44f7956213dc55149b5811a04fc76b45bd85da12fc30c85e50bc2163c5ba41479c7616f40a38511161126b6649823d048235f23bbc777184d26ae05e80dc934302343018fda8edf019444c45398a72321a331c76f0cc6322a4ccc43f16b9023e025808e8fcf014405a47938cf22772278c4f1150118b67738f33147a20fc20a841b0c59198e3f38c7089e3198c27a84f116f9198e5ba84f316e514f65c984f1172114e66ae817719d9032e1c48387019513de312830b1cbe28da1eac9db13ca274c4ee842307aa279c3c285131531116e333870d14a639ec1118ab68843116c21084f309de) (q (ReplayFast.packedGroup 6 0x1b5e1dd8cc7077a0fb4664460799a2331466183af073e23d22e0c41d17922f1c1198187196e00f41be85ad0aae010e0218cce86fb193c32a87e280870ef4664842b09aa0eec663845f00860ed41e589450e31073e11b8f688347156c0e7408786fa1e440d180870e0d0e9e303820f0fc21c3c10b83a68a9b17a4311854d0b811a1e26986fc84ef23fc35787530b2e097c21982770b69087e0ff821e8d0710dc212466186b60eb2239c8870342135c0708fa50d51064624383e281cf039c02a8191054a11cc08b462d886e138421245db88022572216c3e714f629fc3398a7687cf0f9c54f867715250f9e33a867f152d00f668b803d047a31dc11d8d190466338411b840d188a00d411c8d150172035c65d8051163e347c10b842d1cb60f9c3498d1d0df2245c68d83f512b910b668b803d047234541f583f30bb500f6691842d197618b468e803d1bf2345a316c42d1976345c3168dfd0cc23112316c43507f634941de803d085a32ec68b8d211a46097432f862d11062c5c5a585a10cca18cc212462d885a099201ec42d197600f468d8d1707d60fcc4628c45086a3a7c4758dfd0ada31dc6908d25007e02b435187531a4616ee218825d0cbe16e2216c03d1a3610e421683eb07e6231473e8c4500e61fbc06c8dfd0932154e7d581b0885b00f468d8d170aa6035c21645539a2e31dc2a98c45042e1ebc34f82610f32001c7cb8d228aa7345c01e8d1b1c3e34545ee8bdb00963b12216c0b91c3e34521f3ce5b092e18b201ecd17085a31dc5ee803d1f0a311410b84391a4613dc68e83f50b760f9c1f2895d04461a0c77984990aa6240c42882cd036221f22a9c5531cea11d40948663032e25a2341cbdd007a3e1468b842d18ee311469184f71a3a0fd44ae82230872085c2dd89c71566112c2d485a715ce34945778e750cf204a4576403d9a2e32ec691803d1a2a25741f583f51bf2347201ec4331a2e09742168c77042600f475d8ebd04f2311400386e710da1b44464442d8802014c423842d1976035c2d38de0885b1a0c68e86d7188a018c3438d17085a3afa36bc8470b4e1032343cd170426257468a468391d631141fa88471fa232ec68b866180be085c1ea8d228c8b15bc12d8ea48c5b1e0468b46279e4a25522f2cea31b95176e4ae8d1a8b7f1f3c76345bd80be396c24b8dce8b77345c02e807307aa32ea2b4c8ff0d0e3ba22a7c23d1f422552256c051016d0e4e1c98f3088cb17b4198829888c70a744a087cc88b716ec2df846488470d9449e44218bf23b52187c155061d0ac62fc82f7056104be0978e66826b047c09a4353823e113c07b848b10b204d2189c35306250dee2f582ad0dea1a3439e878d08ca16fc3224369847638fa15ec1931ce508060888115054a066a0d9c59708560dea0b6c2411b7d0426084816d047a042411b816d1f2a090c16482c7057a0a341458d410366089c00c85a507620da20d9c5d102da042411b8f951eca301401f804b1d423dd47938c07095a08342ab83ed0eb505b61008109084208ec0b681b3177110860848237176e2fdc2068fa282db0b1c164820104c617440d98bc3176a3e3c5dd816d1d421c945de8fad176505b610081b31786096c5da8bc5057a172c19c82c70bae1dec08482370592098c146828b044e2e7400c82170b4a05b4566866d159d06ce15e85cb06720b1c2eb877b021208dc1648263051a10341138fa317fe30040d9825b02da2b3432f867317fa151c56342018402042411c823f1805080615e82c7021208dc16482630ba20704110828d05160ec41b485a5084208042314421851610840e281c9158908062e882bd0592070411085cb06722a4422482c704c61c947cd820084ef00e41f988ff0d521aac37c826104ee0f22208c3b908561042210c2bd0b960ce45648b4f0b0a2d32192c25f1ef509a64bc8db311fd07be3c487ae821307bc0848bee83df17441348fa70892153c71a4109857a0b240848449058e172c19c85d103de098c12d842082130b1c1348439059215a416382690592116c15e85cb067217440f782c9044e0c940d9810908460802084c1ef057a0b2411383250366172c19c85d10b7a169c08445bd8bb60b24510459184c603422b4c01304c6033a211c2bd0592089c22283eb0b960ce416385d70ef607bc2d385a515722b042118568864b0c9479d4569982e22445d7454f85920b1c131453d9c0a1fcc338867b0cfa2e5227bc0331eb513a62b783f115d512fe33688f883df09a416482c708b609a40f78bb701ae0b245d484bf1f46393c5fb8f9b09d112fe2e582c9057a3e8c2e88227067212fc5fb41ef84d20b2416381ef08b7098c39241ef9752116c13482c9057a174411381ef17ee3e6c27484f187f63e9a274cc0d180e12b41f8859083df00cc0f78c0507e62f8222dc2690b960b2416382bd0aae174419c845b044e2a4422484bf17ee3cec0098263057112fe2ab8a910ab61004602445b81b229f47948f9d18090e060198381015909de2c08e5a84d309dc16482c704d2175c2e582bd0ba21dec6a6833908c612fa192c5a71ee909de16482c704d2175c2e582bd0ba23e4413b877b067212fc60e427788b617442748ea1064a3e4416482c704d2172c15e827709e22ef419c8421121e100c60a44f18b960af42b78acb1632169c19c8b4d0b162d4213bc5d109d2) (ReplayFast.packedGroup 6 0x145429b85f5170a04dc5a581c71dc23b3459b41c7852a3554766826a824b186c092831f16c904962fb8b7704da04942f98b8d0bf22d642fa8b8505ba0cc423285ef038e03bc5788e81142d09b609284af16f217cc5c684c116fe13bc30d85f5170a17e45ac85cb0c1e1bd4346873d0f1a3b8c546827104da2d2c36b84bf17121604578426d84da09c62fc8b590be62e341c4838f16ca2d7c03d8f8a84db186c2fc8b590be62e341368b65066201ec323426d8a961984135c3450e022cda107c5f916b20a0c2fa8b85171a17ac51a80f705c20ab437786f50d1a3834711873d0f1a083c10f84a716fe13bc22d8648843f28d42f5845d12322de4263860d089e047c3a6848b1cf614fc2a6842909a6259428f420f8bf22e045ac415585b62d6417082830242067c1bb815516ee17dc25984a10c3a2dfc5bc853715e2183428a821f171a0cc433e8fdd0c7e1c4c10786fa843f0b8410f86b51aaa03cc5468367166e070c13983a10e2613fc3a184890531087e18c832f06362a345af85051f0d055616d8b5905c217c423187cd0d6e253414d8e33065a2e3459b868b15e216ac0e38b84824304740908a35095e2de209bc38702670bf41d8407b860613041358b7f0cfa2e32008cb8b16ca0b8c5ac801105ea01ec59b8133063231045c28137171a0cdc54681051e722a1209bc2f5063231045c2830f150904ce03d8b3705c62d6400882f5171604cc18783630e122bc2099c07b166e2e2c1718b590bc61dd439a8b6516fe19fc5c685e11ab20d241b08b5f151a13cc415407b80222e2c1718b590bc61dfc38a87750e6a2d945bf867f05d201ec0998b8d0bc2356409b8a8d06962d7c3128642826f13cc323413380f60bd41458b8307460ad4556837506e609cc5a58b5f15e212fc1a68bea80f70cd41998b8d0d4e2a32008cb8b0bc61dfc38a8b6516fe19fc174821f15e20adc0088b3704e605546d58aac80230adc10f8af116fe2d9451a8b8b05c62d642f1877d1c4619fc6a6839d04da2d2c008811d155a01ec5af832106a901ee1a88271171a0cdc5464011846e0ba448c8137026600d41d3807b050e0a141448010856f087c5788b7f16ca2e2c1718b590bc61dfc38a867f05d20e8c15a837304e62d7c59b83491ab1087e5bf8b65146a2e2c1718b590bc61dfc38a877d1c460a2c33f82e905e6087c0ed8b37056e0e8c7ee8375155a2d2c32584cc856f0ba418c833502aa2e3455685ff023a1f44157421f85c62d641798b7f16ca28d45c585e30efe1c543be8e230cfe0ba410f83191c321814267421f87460adc1ba8137169601e410f45e396ca2dfc33f82e90c32178c5c285e10b4a2e32171cb8b16fe2d9433f82e317162d945bf870d146a1c2c2f3867f05d21dd43bf894d0e2a0a6415680ef17062ab450b81251d022bc437e81c3170a169c59b470d8e16179c33f82e905c61dd43be877f129a388c38a8299056a0adc0e0813700f208441118af08e170cb41988b3706ab16a45c64155866a05545c64313823e118a0aac31d06662d7c5468155071e0c4a187c36317e509c61a7830e84db09b41388b3716ca0d5417887099882162c5c2470184562d7a37ec58b171514ae2fa8fda891b17dc7ed42bb8c1a0aec3a2848c82ff009400a810e82fb05f40b4817e810f0524043450199f2034a1c1cf4707160eac1d7835b06ba371c1d882f905fa112428083830a56112c26643839d160e0c2e2877a8a03007400a809d0a010e0e22584490d0600b400d84cf021e0e0a372cced02d2321a1d5c2f106aa0eaa36bc61304120b62328c4011c9506160c288a2892f125c72d4607873e08ec79e45c19ede3b1a0d1c72503fe3bf2022c0450345168e02688328a1b18547a64509882a113225fc1ff07250cee109833a867f093c7c1420b8af221a410582b8867b3cac284846b0ca10cee12c8dea83c7185430983e282d305a401e41cf972a2e5c33d8b6a831b168c2124189831a3ada021c189008631b41de8cc90782330c6678573047a15bc43a85a712cd06261dd8cc70aae073c5c78189049e0cea0e7c1cf17922f1c1be83ae80870eec663804304a2330c66086d71c3d010e00d80bd17922f1c0f18b1f067e08cc0c38ccb0aae32dc021803c83c70ebc0e7c1cf1982078c11c8cc283c7078c2cb8cce83c70cf436b83bb198e073c660804507921c8437081b91c26078c469827119850cfe1be8253171d0cf61dd8cc7039e0cee2ad8cc0839f0eec66383bd19920cec19e825118da0fb41dd8cc7007e073a19ec1e30dae0cec2ab83bb198e0cf4636803f07921c8c352895519850cf600d80bd19a2330c1cf8cc51d961704665433b83c62f1c5e48329198a330c1cf8cd086530df41278b8e83cb093c7d741e39986333c132825b110106263038189198a3344661839f075e0c9c45f83bb198e0ef4664881f11f219bc33688e511e20fb425e88d88313334466286070c82332c0f18cc3073e0ebc19488bf065620240c4889b04aa22340f281db1a5e23a442284210b1623c20c4c18911190ca66628cd119860e7c1d7889b03c608dc303864119960eec663841b07820efc182832918da00fc19f816702ea143465b84831dbe387425f432984a23b4c40f84be83c733146688cc3073e0ebc3038641199621ac11e833d06760ca46368809113622fc0c48e290842078c25fc4bf11e1))))) (q (q (q (ReplayFast.packedGroup 6 0x19f41d3814703d60ccc7e485c50c3a118a0f5c147074e00a4259831b097a0d2422d84a7072a3f24294866b0b8a187c31a8511098218740f583c706ee0aec426892b0fbe247c14288c685770f1442a89670fd224fc466828585ca07e408f83db050a0aea0f5c84911fa24243ed89011186243417281f90bd6047c306844f050a0dcc0f54147874e00a42238147096614a425e831b08b7246c4b983c5126d051e006867d00520f041de83331116051c1ba893b0c1a118c76782db0c3a15dc4a988a70bee255c14182dd124607ec1e2890509861f9408f8e86888f0e9c006867d088e222c416845b08c7118c4a9831b8b4e0c6a231c853053616044ab445b86ea003433e802907820ef476782db0c3a15dc4a988a70bee255c14182dd1246182c0fd83c5120a130c22d87e4888f0e9c223823706362e3a22dce33023a371218dcecf0635111e1d384bd088e112c3d84447896600a4225879f0f660f142d387ba878f20bc1e28826874f003433d83a700190ed619988f911ea19bc47243a781f2112c3e04329865219ec33a898a8743184431481090fc50e760a4803c86af206440a867910210d5642f89150b1a25ba1a5c34b06aa258c336895e86ab19cc33c898a8697260c4c3866f12b50d261e083bd109d071643981c3038a22aa199c333131619dc4af43338cfa19c44b140f981f2260c33f895e8653261c3388982843f087c12f825b19ad09366a7839f1a8503e633d867d12b5024e31d8e97065100a61e083bd069603e41a4809306ae00a42c58589121a15dc424409387820ef42b9897680530d242d285a902120d2c20e83c1005e006c0148413077a0d5c2c5824d0c2218a4412837d127a07c42b983bb0036215c43a82230666024c6f0424d821200341ce86750ce609341aa83c1077a184c2bd837d058237ea1cec3c1077a25fc2bb8862849b0f041de824d11d90d5e2d283c1077a15cc4b3434981f20d2c1e083bd069215cc1ab437b8b1a163c4b54367859a1e521abc00d12ee25ec2c78679121a0d562228956869303e41a5800d053625dc0e5897b10ae19b417c876b12fd0a6e1e083bd0ae504861e083bd12ce15dc42a40f987820ef42b982db0c1e04241a583bb005e006c45780f90b52169434585f306fa07b443a88571fb6070c1a488ec81f30b6c1a588af001a0eec00d802d077a25ec2f680f912fe19bc4ab84c1096612f425387ed022a24ac486894305c203dc68683f1024103e61a5897b083a03e4476852b0b5a0e0c3de40f985b622bc2f6800d05ba19f41988957098212cc3f6892b05361bd471180f9094e250a1a8c6110c521f8a1a6c8f10afa23a2187c2dd08c9076618781d912110c3e2bf830e86970eec1de8d5b0ade35821a4c32d1afd0cde11588d0866735e46528c9d048a325218ec911122a19b448d42b7856e217a18dc3c1077600bc00d8e430bea15aa187c57d12210ba6115888e8397072c4bd42b7908a19ec42d41cb92ee19ec47641c79306161442f409592221614486404391b2244433d8914801b0eec6b18d4d012a00340218c290072072c7ad8cb480870ef404a8f711a9a0adc02181c710de11243cf42b7812a304408481cb00860ba45c782b706fa13dc60f42e9807e155c78e4095877a35ac1878407008602546a6823d07da21ba005c3070015010e6a6800d19220eec6b18109039608dc00d803f1cd61a8c34d869f0dd636e4130871d05d20f245fa8043063604ec3da8c56863708dc1e08023077a112415c825704f2213c2c087bc8087010c3f58d7685d30fb40e5424d8aee21120e5c3bd1ad50256648800d861e0ef418d800d063a020c06b8d4d08923dc41268095077a212410b82e88107006c6f08ecd016d003618d830f076a0ef4199823704a2094c6a68d591ad6315c0068d3f00c600e41f78211052e06e40e586cf0daa1a0434b8721010603c41e34333803637846a680d706360c3c1de8d6b18ae010c01c83ef066609bc139849710e10cce1f7844910dd0c7618d830f00360ef47b888d906660c6c1288d4d04460c74422433388923782126c3af1d6e09341ab8f1905f20f341d8409585f2025218ec2170426317a18dc01b01b60c6c7808d588637103412886dd1a9a036c18783c1077634fc0068297063615ac30187a4801b003467b431b81de084c2ad831b1e72215218dc2970ab622aa187c3bb1ac50c26184886b0646226a184c31d0636219217ac58117a90ba66338c351bf231aa171c2170b790ade5d8832918bd0ad61308806855b08541f98f4085330b0c38d429594de0c6c1988a72851305d4597428788be3f52138c23d120d09b63a584fa84d7138c74b421f9b2a096466e420f8c1e13120e3cd59049235320bcc23d190d05562158894826f0bfc25f413599d604d46388179191504d66758c84824b0e241c380d08243113c09a830908cd01ee03d8fda81f3047c3e6407b8bf22d642fb8b770be62e3430d807b01f22d941078319064e2d7c1c283ac81f317e45ac807b146a0b842fb8b7701ee0a0c2fa8b850be62e340aa83311c661bbc37a868d1c1a1cf410f84a716fe13bc33e837a80f717e45ac85f716ee17cc5c684c1095e2dfc5bc8125155a3b943a3871501f22d9416e8377066201ec1d140f98bee2ddc2fc8b59024a2ab42f98b8d09822dfc27784af16f2177c090844701f22a347728741129a) (q (ReplayFast.packedGroup 6 0x236297881c805f10d41fa83e51f760f8a016c3fb1cf900a6198809c8047045c25c810e801b0034014401b8c2a083a006c00d01f2008c049801a80470034011401b80360232006c08d001a006e224802c801b00bc00d83bd0c1e07dc0fc800d021216a42d2868b023e0b6c1be8e43022207241f68d8083f3112404641f7851a18bc30785f30fc5072618488bf048a225a04ec5ed061e3984321402d813a00b42d280228243097401f8ba0805b0034084802d013a0a6c090897b0b06260a090c5fb06a10276006837b05360482006c109039202740fc800d03ee03e2006c09d0392236448289110cfe00320fcc8d9120a246c33b800c839302740e481f90716371c08483510bfa17cc26741f983920274482891b001a19cc08f8910839300b448a409d889602360fc808d013a1ecc08481c90bfa0d44141822d00190236259808c813b0a0c006809d0636086204ec1f9088a117404e4219843207242fd822a848b0cb443341f983f2003412287b883f307242f987c10f7200340fc867f0f590a0e0fc87ac848b07e43d681c90cee08ae1d087c883f307241d7834706ba1ea43cf810903f20ec41c3822b0f4507e6162837c83ef17cc1a841eb86be0eba0ecc2fb07250236014831b097a02320e5cd85047e326a0e4c02d0f89071e1618e8282430764090890d0b1225da07cc0f9005a23d2011c02d0046262a043c4db010d071620f8e2e838708ec72441b7877e18b20d9c3b9036505f61f8889082c70cd45a94149807e0f220a3c4351ed9048e0918b00823f17cc7ed40958806168a016c63d0059021e2ea848e81073f346fa4043848a39a2016c00d010e02541a5804307161dac1608263005a3b741e083bd072215ec08f867910a616144ab402d80860034043809506960e2c20d801b005a3b341c183ab0ed60ebc1ab850b01060bec1a1810f02c6198a08fc8d105d221e204ac445010e010c011800d07820ef404a8edd0aee261c18e858312fd0256043829b012a216c424858310ad025614d80950536163c2c38976813b02340144087810e12f404e4111838a215442081c91079027604384b30086008c01483bd013a044403d845b126e22ec7678379094e1304431897f129e1fe416f8146813b010c0438fdb0b8a151c430408d8f761ec41e287b2810f010c011841b003600b4043808d0526024c4b1807b098612dc3fc8507126e045407b84ef19e1024e17e876a811b010c17e808d00460b6c45d408d8ed6010a043c04300463f6c1f5831b05fa00a42fb876b08b5010e07c8043011a0274043404381f223c4006867911ca111404980428217068401e409d85b603e4006802311f20274301829b069a072a04ec61105161f8c478829b03960d341dd8f1303c2161415b409385360aea046c31b11d200a425d88dd078a130c46c408791360c6c47480290fae021c46e83c511b212ac470855b0625021e18d88e90bee12dc30e88d90b1a2112011c0f9001a197404e834b012619b44788087001a19b40118385116600bc00d802d075e0ec41a1834505f20bec43c881510b607a43f8810f03861e6a011c00d0cda22cc310860908360f040118413005a0ef4468837f075e02341ad881502c6042c42d82f90aee07d41d88977111e0e242d8883501a605246968259197d042e14c832705be05f444781f702160ec41c4839d1069042e14182bf05f61fc40798edb0dde042c08f87e082fb0b7c1938283070e0d240fa897705f607e43f880f31db61bbc0db87e10616047e08f88350a4e251a046c00d0cda0234447811d870e202c0fa408d801a19b419b8878810f027407c800d012619b4478865d06961a24178817d001a19b4468841b005a20540b183b105320e2404688350fe20474043417d85e20e141a083ac810f1884195830b0292021c38385190d96251c0be84f5093a24ba049c0f911ea071c1b38092838f07ac4bd809d038d024e07c88f50cba042420e841b077e0be411083b1075e0b441c2809283d703e447a83c1077a0d9c2bd411189660a2c088414780fa0f6c1a9409d813a051c26184bd096e1fd4255895f05b624cc4a588b70a26047c07b82e10e9a1af43a34147863602740f58914813b0c6c08481470cba0034337828512a612cc08884c1063622ac25e84b3003600b408a84b3124e1fa407b82e1121200a4253893f013a04841ed83f306a502761dd801b00460ef4106809d1c790a16310800d0cde182401485e9053a130c25e84b70fca12ac16d892312760a14453429d801a19bc0a3829d05ba0b94246892285cb12cc1e083bd0b1a21342bb857f12550b7648284b311f90a76310800d0cde182401483c5053a2412088c60f083a106c00d802d098217e43f1863b070a0d0471b811108410a7601483c50bd2130416d84a70fb6227c4808285889e0a0c2ad85591cc60a720a3c65d01f200a400683b50966237418d84bd11d20f1446c40f9805200341cd80f90cba19c41da8329097a12cc18d891512660f144b740f9828e0a144c1800d073603e402182dd0b1e0ada16ec983001a010c1e083bd0aee0aee2c181ca81f30a14006844501f10a1618d814713160a6c4bd860b05b622dc14182dd03d6245425b8933050a187425584c30b8a252c3fa8fc9023e224c3e6837503f6370a142c96f0b02217a0f5c96f00520fac1e289330bee18741aa4147801a) (ReplayFast.packedGroup 6 0x39ac11e80928aa7365c69580051b31150e09f80490a8611e47bb8f588a9f059c22e88ee88130fcc204454d876e22b22a5c23b0a961a42122cf45048a0aea2a5c2591ec114de0cf800a8a5f112c57d452b814e137c15d4413807a33b46af8413111114a637382788a4f029c70543a984820ea2253cc49094e3132263cd5b1aa2131c69b451f9a8a34c47c08d42808333bc0208d508a3310d41fe806d1e110efe579844b077d12e62d389be87af10dc25c434b9ef20d2c41c42b3930a0acc30283d6816b10dc0db80b484f7092413d41038306040a004c4330011002e0b7800a8a2b10ac79b441b804a106a192c4330649144e08c8da28a0700046a244ff84d231420f7c25f03dd13ee6988ea71a8913d60cf87bf02150b8e01c83f305c5118e215846289df0b4c2ba8e58845b08b4354427b873e09ea08cc065023110ee21d84d9057513860008d42851b0a344f444d7895e350a263c55b008107ee0fd86fa81672c8453580b313ed01060208292898b12bc6c440418da60102257c213095d130e7d78f071d3512fe03e898c8973139415d44af837208e47cb44ab9e36141a253cf9f1859122e1cf848a894b028c21f81b303523ee40b28da901a10fde693839c87d31364187843f0a860c2404387ab13110f561208d3a876b0b4c79a401b8aba158c23a801b1c62376a1a2cf5307d10cd62cd88f706690c9e0bb8c38801336e412f80091b790c460f181b482bf18dc0af41b58ac606d20e1c3110c6e0ed20dac98906e501de1fb8757108e232c03b890282bf18e415d4103836a057a06ac43f00ce029406a8ded1c021ce473b832704c614d44098205020505ae0b581c309ae0f5210ec04b043a025a156c4db0559048e0918344892f3e7c68742898cbe0a22247c55711dd122e124803b02ea3b42190c3e51d520c82196c2a706590f5618387f6800309742198597047a0a743c386a90001091e123821307a912266438ad71a9d06d66f781b51e5d00060008dce825f133c09784cc88a33f4c01e412f88a204ba0b0c23d1d69045e43d811702c1106e015841a8397072c6c28ca8890b096c11e829d0fa5002e121800a890722743328633057511de37081c28513096c144411f885e047a1d0c247074111ce217865f04ba0a262cb84731d8d073614b82891b5e0732239cea30b6d10963208424847f10cc0dc859704be08fc45c44678be60f321dac3b51c0e029c15d44658cd6199415f85c50671024e054809283970c640e544638472191220dc01708350eb621e83ac8683157c1a0445b88f23d7a100c0550401115e084864c889f0edc467444787e63b62212c17b09f110762e385d30cb50f1e16282d5044d004600883c716f62d8433a80108113171c19c406980960b4c160821b1d320224034441b88ae04ba20cc86915210dbe1b78a14825f04bc24d44138f96357a135c4e104d50a3e17c828e80eb078c03a43f98fe619bc33c8b1087eb203451188db0cfe28ba1edc9b1135219f44d143cd85b6187400c43c9994226c203ac0751c120b621e3c67316c50c860958030852b0a545338a6d064229a207ccf0b01f2394450543c5939e1c144e643c18fe62c0c57d4397872e02721dfca95149e2a8454e436f942619b450b432d88fe044a0e7c1cf16d22e4c3388b6686470cb41918e6c865b27cc19689fc82bb27d40ae8321066227ca0b1c36f163a058c5ab832316b50dbe1cd8b5516390db61b7836d05e238b2021c55b00850ef61f9891687770fcc70f43b58c720c4210cc21704310eb60398fa7094a0fa21d3c3a715b90eae6a08297197106061fb8e7c817b013c0c080bc874f2bf43388afe874339c43d7439d8aa60332021c04311410e4e036850286ef01241bb43918722325c1218d808723090465343878492376214fc1770a82134c38f428f849e0a7a045c0510172028c1478fa301160b82021cdd100850e1611e80908707379410c437f9f5200f21bec3ed12690dee12782a5106d07c60e383cd03e10de62ea85c509090dde05380e500610dce0538ddd05750d5e62c8d4086ab116407641f1874a07c21a9cf491a810d464c482ba869b3f14067434b8906369a1a4ce97049e3de21a3c95d0962242a1a2c0171cdd0d0e72987268367166c0d943418b323cfa19bc5970e050cd66ed83ce86671ae46a0432b81ca0452194c4db0a0d0ad60bd87d8806b00d43c082b50d550c9e02380d51e02066405b41b389c60aea0b9c17303650c7621f87368637093c78743138b320b92187c0a30617136421f82ba835b0b5c16881ad1ea10c26329847685bb03946f782dc831b005c70b400d801a0632174c00d0d0504be006812e83fb00340fe42e5801a25b2170c00d0e7d0b7e006862a85bb003467f41d7801a075a15dc00d0849040e006810280630034018417182e200f215bc93100790ab674b8f1a853b1a7436d854e8537070c1b48f6300790a4e11f88b0851b3a7463942859ac6387c69f42839a9e387c69942458c720c52116c6db1d8d06ce2cb84d5060e1b240d9422b82d611ca01bc0370559010611f804084330e7c13f420f833e06a446b803c83f319e457741f784b6084411c85be8393197c2438760823f165c12d872f1085045e101887a8183068421881710181044677c8ea110da025478384a307f103e6338867514590276006881d1fb219a2049c4190079))) (q (ReplayFast.packedGroup 6 0xfc1e183cb01221c8c3528efb0a3e03ea032c10f0a9e0452012c407045215e40358ce2800b01b40138ea1037e0ddc77c83931e0a080c21a80df00ca37f409f80490152088461d87a71f120c0417987590b8e174c03a818b0902156415d8025022a1274140803d1ae200146ba4075880e09542d6844b1eb2196a013c0bf004e01b41ff8dfd01423c1409e8265043614647508065086a15d40d785d10766079403a85d3075e0c5433283988143037c00480a119d1009e01380df001205fc4ac849682ff00246858eb31a0d03ae148802501d625441a8402781be009c7cf817592b235a2013c0271a9605866a08f8d01bd009e025824f01be0a947478341027e02a4203816118b6151c084817508ba11fc0d0802702fe3ebc0b3848e82eb04fc5928f2f06f6080426785650c3a06320b0c175080e037c09f8b251e5e093c054816108ba0dec1008565031a106c30e84ca82c30a940b08faf0aae0e120b0c13f0056008461b8ce302ce083472286a30dd605820bac4070096093c06f8e8f068204fc5928f2f0212024c0ba81e506f6009c22e846f08fe14ec722869b03420fb42a941a1886e151c0d981cc82eb04fc7978b2501be155c0498eff1a89040e75084351d52130a07dc23d1a9502867cf80a081bf002401180010012358402b886d1f62342c2ab8c2b1a0101967828f071d41008e67480571a85002e00585db00ae0024673806504d2037a005c02300150376712837e8047037c13b80648017002c01e80df00ca10cc0f780df0066019407d8175001202a405f81670342074c68280e500aa0a947978f1f0046040c25a80dd0a11074e06f806504d234d20d0c2431a9d05d6032833301bd002e06f803300ca05d40058d55034222d46dd8804834305d40058d5502de037c03284330012342402b8d931c8a1a6c6dc88848017019406f8175110e1aa436d86c103420ccc0058d4082eb037c0328e2502e9073628685dc82eb05d406f80331f52073402b8d5d1df6351a0e6c00919e105d605480bf01ba3a440c5834f02e9062e2a480c082eb037c032800902ea341427b8d0c82eb002477d8ce881f7389405540df81be0f0c03280bf094d037e626800900ae30e2060c65908b501960328d6f1ae6315405084310a92061423c84f50462059c287803d02de19646ab40a1801233d2032c00919ea01946b080a1007a037c1fd8c551ae600cc05f80c100aa134c6bb8541084a355c0c18f1f1e5e093c08184b51356142206fcd6900ca091a060c83b1a79028662a803300be03046b940658012015c67a401d88d20074174404581ba2e1a01dc55b0d2900a66f483e4801300a401d80450142002405480bf189203746a48fc304ee350a004c045005200ec0508065015202fc06e8e911a8e391c004869a814301941fd80a9017e08f419980dd188e176c7488dcd170e3134628853f1caa314a01dc0fb00ca10d406f85491d42174477c84911bfa0fec0f180291f3e352412f856d0866019401d81750a4e16542a88df10b6a059c050875c82eb00f4070822e81f7019406f85491bfa044407780bf1a86087c11e8d630916140c20940df80ca044401484e100ca0edc750856d1bfa00a421980df1a92351c269825f0dfd037e7cf8029808a019421a803b01de34f41fd8ea90bb635841db81751bfa01b40258d4b1ae608f477d86f30d461a6c34f803d0dd61acc053803101be062c6b78177126a117c61e84d30f8e1a1c2c6826d01f61504311802904fd062e77c849100963a8421a83fb1d522fc45f785490a4e15447c48df10f4e0b040c585a112f905d60228d3d0bb6358403280a9017e31541f989351ade048606e8e90808b0194090804502ea044462a417580ca01140888065086a02a405f8de7089a13fa022c12100ca01146268d611d4210cc12f82410ada3a92022c12100ca156c0228c551bfa05d46a540458866097c4bc86d3008905d611e82131df6073461e8df71b621a6c6ab8d6f1ae6001c6dc85490d720ada090c269107601946b0802f092a12446b98755007a029c1fd8bf117de10d419a81b51aee149c13a8e751ade134422e81d280cb04846b480651272352a090c065066635142b4806580ca313c62a80a9017e312409087eb189a1aa41a7869d1c8e3142032c06502ea35a4436824682eb019443681751d6613820bacd5b1f3e3512032c43b00ca091c2ab806508d605d40908d470a92092c23e4175807603bc0548d5d1a8615243f5823d0d521a7405886e502ea140e35c8d4e88d730f47238d611252350a090c23d0241091e6a589591ac101961e880650bb6091c0bb8e470d3636e46f989131a95091e6b78d39048e351a21dc5031ad100562008014869f15242268475080210541e783438b4a141a117c1690ed200f2022c2410db201142c3822e85d3232c2348fc10875005626c8475079e20cc00a859d05d109261248820828f007c23586151cfe106c230852b0aa2051a199c05f1b9e1abc375821702c10cc66348c5d095e3182136c17704d90cbe44c83ed0685092e0b48175066507362ad824b039909e6197833114a9099e1298dc882cb0d3c0b281968007085c13380031f2d099e12d821704f23e5c374800704cd003e11e8033085e134c4b88955001e2482246c7f316262bf4246867715c5113620083d10a9203742264543923a150a2acc69b1c8a) (q (ReplayFast.packedGroup 6 0x3a6045807700a2094405c80db0a92310c7658e291d920ebc06f80bd08c213f432985dd021603a4249410b84a2042c2d28466821701dc1288c430172036c76585491c520144764808b075e037c05e84610216043e22484ce82173a042d2801881bf185416b82c505a2170c2e6860f055e051418b84c90a0a058a05ac0bf0a92350405a8bd717be06b41158c0a816b02f405a80dd8baa1714062c44305c902f61a081bd0abe3a3c2b881f103d902d62a480a188c2028425580af89fa110c22b40a18a9215943b2834280ef009c6a380b901b6009c628806d0bb6009c1718d5c80db009c6b74009886a0fec0f14005800a009c0008c8a800b0094004800119220004002801d1911001600280011912012c2038549086a3a840368ef903c63aa424c80af016a028419080771e0e041a05ac1090a92029c26f852b08ae00c42cd81470a0d02be0368479027e338c7be85c70f4d0286754812b032a0c840ea811b0a1501de21a85490316196435c824f17320c82002c025000a176c00080bf00ee048461240918bb2171c2af833e80ef00047598c22800b000464780790bb600042cb807701220b8c0028cac8123097c2cb805f0002328c7b58d4c80ef01e400080bf003a01141f58119191101ae285836d1e3501060008c8100823bc40138d38808334f469880411a6a0b8c623404191d634dc69a8fad1a6100de0e28533006b138c31882ba804f010401b803500d609dc013843507f6353408480350866350c011805307a620cc2368077005e0c446a48487007a042c2a0851c80d700dc6a280410ad200d2020c0370082312201bc0350866010401b806b0bb631340488c5301421ac400540a18082009c2ed8c4d0122314c01a825d08660314061810b000e363c625860718ad024601a825d0866010404880c30fd601747bf8c4e812300d402084330d5e1aac3a987290ede313c1fd809080d700d445a86ad0ea21aac39486af0ea600dc21982e31dd2176c6ad83fb1ac601ac6af80918cae232a01bc03504ba010401380a3006e311c5f18be5116a0b8c3558d350e52014c02b840107a620cc2368ee919ce23dc69b80b5086a0c442288d3a810708b445a40758cbe15044e8844b15fd00de25780348017002c6264035804e00dc69e807519ea06246ab804118aa352c01a8d610072094462180bd02ce00f410b83f30a96396a03acd4b006a3584020828718a900de01a8d61008200dc62a40359a96010462a802700be085c01a8d6900ee01d42ed8d3c80eb35cc2188de2806b010462a8057006a33d2020c02701b610344758407046e01046b482511a7a352c49680831ac10106013840701b60104041809080830104013840d04a223ac1e18fad0a3d0106013840d04a6094421980751b6a23ac6b38d371aa201042cb829300ae1b8c2a6809080eb101c0138db511d610342ab884700ea02bc0508d6704a2094c2698d37047e3542057c027080e155c4238091081a09442ad8d3c8143009c2038557108e0244475840d1f5a094428f4091804e10344758d5b1ac2094469a84631a8501d61db83b91ab501ae26984350866197c2dd85410ada064428d4027804e01ac0008c8c80d70094032c06507d6100420383fb000201ac0008df9184a0b8c655406b993e0026219856f001101960128001017e01146fe80650ade3222032c025000202fc0228dfd086600246444005800232bc611865f0009009e0008c83004a01940138001190e320476386e10db61abc3ae88b51842044428a8c8880cb009c00085db190d009e01380011905009e1db800109a6047c64840258002323a005c5970a99002612f85970d8637ca002c05f04ba3aaa000c027004a019400480570002002c2a38437000a02a405f8045035a0fac1fd806b09b21c4403a811b0232369203ac4d908ad01ae1fd83eb00ca002402b851300090096032800900ae00040058437000a02a405f80a7030a13940d98045004a0fac28940278002002c0048c5b004e00cc2a38437000a10cc05480bf00d6029c27283d710ee1eac022819f07d608c446a8167021204c416e832d131101ae013803301ba0012004c0010016001400480a9017e01141f5840107f6019408c8d0c80cb009c13b8004804f00040058005001202a405f8027008a0fac1fd8119187d009e000800b015202fc013803b87f60112013c027000200147598c4e804f015c0008c650002002c00280a9017e01141f58118804b10dc24a85471c561aea002c00500023152002c0050002002c1fd80a9017e011200ec3fb003900166a587831ad100060508005004e037c012820d00020fb401d81191a7900ee1f6816c800300ec6c680011af5009605480df004e00140128407027e01247568ce31c220634010805d00d601941c88e6b0d3636e403a8d9b0676363203acdcf02c10196203813f031a009c06f8049000a02a40128ead1c22338c01080650a8609541f680751bf2058203ac0a903963c8c55982f51665019605480751da6043c08a806502ce11742ad853b07da35ec0ba858d072202ba03ac44b025d01ae09e806b00ea1174237847f0122043c0b381831c8a14ec34d8db9056e04240d083ed0ab6362a048c28b054206842258339025d01d608a82a1054e01d2035c06500d60a841538090827b171c2aa855700ca0a84035809188ba01d62258f9880d7) (ReplayFast.packedGroup 6 0x36c08c805f0b36028c21c82bb01aa043a08cc59b0002094c32785ad00be3c4a06dc06b0ba617142eb85d50b9a0004051843905c9020e2928317071e034a035c00100d6035c21c81e70002017c03580d7057a020c6a0885d022e01cc06d8d50822f10e408b40838002035c15e805f0872028c187854509b23a342cf82230a0e00dc6ac83af06ae128424f85310a7901ae041806b0002017c087cd411a9e312c1f9828281b7355c2318d3280d70004051804700ce0b845f5806a81670e5406840838002035c04184171ce63c040c3801305720fdc0008e850106000406b8f010026105c0668e73030e099c119805f021e3bbc0cf80b3025d020e00080a308720aec06d81b709ce04640418d5508aa139c2ec85c90002017c06b84390d1e356406a866504460d5c2b58541027a1114014820b15220ce416082bf027504f61e08fdb074d04ee1a6806f0362164208cc00101ae10e47808013022f0e7416984390699020e051800101b606dc02f8d551b0635046ac80831b41036e051800108720aec06a81170002017c06d80d51a8204647428d9f18c60eec6c0411981b6000406b84eb02321e746a841198002035c21c8157016e004c15c834d041213c46a840d58002035c21c87c30dba019c39c80d502ae0fda08bc0a3000210e415d80db00be355c6a78d3311c6312a06dc00100be035c21c82331f6a39cc7808187002613ac066819f0a4614b472583eb01b6045c08c812f807a350c35f8ce8823336746cb8d7d1b22238c63041178002035c72583eb0167067c000805f007a043c0598ced1ab63584626820f040e3ba2087cd5d18a234e46b788e31ac9036e00080d708720d12059c00100be1afc4db405180ae0312000c0c300a2046404780db00da01441328001081a084411c8223155d014606d80b300da014411980bd0476000a028c00104ca01b40878ecb022e014406d80b3007201b4051810b00ca00f42cb845f07e6085c205844f11f6025c213805d025d046612d806c822f363c000806d04ca043e1d780bd0196096c11d839f162903b6572866f15c5036e000840d01b902ce059806d095e023a059c5db01890006087800111d609440478463012d000608788eb0142094c12880df01b6011c11b80ed016a100c4368117080a036c06f88eb014203b405a856f0dba059c00082b3016503b60dc8d410ab603b41f680011ba5043e09e810f02323a9c0508147027602d20a3c1b9046e111a09ec4af023104ee2d382a282330944047400387e6000a076c84b1d8204640b980ec825f0fec190412b8a2a025a073c5d91d110246048834b01ce15941724123814a0c2a000c0010755047e000814e8237000463641198002336a087c001185d042e0008cb681ff000465c40ed800232f2074c0011861037e0008cd281bb000461640cb80023342062c001198d030e0008cce817f000466f40bd8002331205cc00119b902d60008cd6815f000466640a18002336204bc0011991023e0008cc08117000466a4083885e0a2203bc3eb1b0d01b60008cc2808301046a3406b808e3b12034c23d0bca1452020cc5100820194033843901b21c940d18fab1a4e098c1048ea100d201ac4f0856f098901ae2d3872500ce036421c8fab04c6082475081a3098a15bc4e58a290b1a101c50840698e4a082410282c905aa019c06c84391f561fbc052804b043a0d040188069049e01ac2d082ba80d708740ac8459024603b41358f4280d3012c16482d503d2023c2ce860301fe0aec4a8835480cb0004665405f81ae02e2020c05f008209cc03282371b9208f45df8bc101b21c94034804b02760ff465888690ade068c4e54069846e01946e489ac80cb000411b806480bf000411b804100be0196206823d18dd017e11e81a300ce08dc6e4843901b23eac5e087250fde2efc02f89c5135a012c03481d9012d017e033840d01b21c941098c990096025c7588cb110d215bc50482fb0195010611b823d184e000461987d5066100de01b82ba804f061401e4005883e16642cd859f1ecd0006032825f0b2e00140dc8027038215242198041000201b4624805f01861aa436d88b1052608d411b8d41060a38a40c9865900d501b60368065000a06e476382391c3501b60008027000a019477884d680cb01040138001000a3bc462a8d610812352a020c027000200140e080bf01b63ed442582650082355c6a58cf5080e096414b828c8083009c00088eb081a08dc06d884b1f6a00140e08ef1064a131c677402780020014013804111d6351c03684631ac90106020802718a1010603680271a8e020c002402585ae0b140a2850c8003009403280250002320c6468c9108e6001602080050146014405c82511886022c06d80771d9615247148ec9075e031405080b5017a02bc07440b581be2eaa057c0a300ee02e40578c42810f021c0db40a1814602e4128808b00ee031476580511c52152476485db1886036c05a80dd021602f405040e988c20ca4074410b98260b8c60740e988c23a5c25540c58b9a17542e285d30189037603b8ecb04a2022c1d7854900a238a476480b901b6310c05180df017a037402882510172036c03b854918863b2c7148ec901160ebc06f80bd08c203a4156850681d3022c03b805104a202e406d854918863b2c7148ec9075e037c05e84610ca603a42108dad021d)))) (q (q (ReplayFast.packedGroup 6 0x23e00082c3059e0694280408b934a12fc4cd406f800201bc0d280cc810f0b0418f40778ace088a036c015000201dc06b843f00d601b418c8199075e0914726815d0026021a03bc00101ae12b400084a500ee0662043c0db055501b600084a500d60c640cc85a90175019610b8c8280a3323c64181f7190100fe00080d7094900ee0008015087e13642a287ab010d00be742800080533f3c000401d8002090c0914015814a0002003c3fd00150006017806d047a001c01f80010186023c2ad82130b810006003803f076e00740148407000204fc27680c30196005408f80bd01620e1c35180af0ea637f40954015818600a4000824f1e5e040c01e80970256165c26a842b0e5d001e0288001800e019400a80010236042c03680c3007608f41ec88a50d461d4c0954015802a00760038064802b02bc00a810b0002046c00e80b9016a391c351869b0dc2087c2cb8dbd047a230200ec0010236117c0504015815e001c03280150052044404b4015803a00bc200808b07a6001c2b3801508ba0286269810b1cae15040654015802a037a045c007009a01640058029002b0054061401d800e02540058029017e10044198059002b3a9c0454007800e00540888ef1024100560618007002a002c04b876d014100561e88007818a001c00580010242043c04b4007802a001c04b8ea10ada01b40578001023600fc061842f0c4d001e000811b00da0fb400380c2802b007400a80c4803b000408d801d1bfa01b477d86a30ea604ac06140df808202fa050cea7011d007600e802f8002046a00ec02900ca030c005801d012e13dc0364029805e002c06180010236052c0a8842f09a600a4111824f014210d41fd8ea902aa150432f800f016a165c1db83f3053e04bc07f848709860f8a014c029049e028421a83fb1d523a6c0658511020e120c0a780b501fe0fcc14f4029885e134c28880a1086a0fec06585410cbe00a408384870906146c0a7874f01be02d4368855b075100a621a851107c600a42b685d30cca053c06f8771016900be00580c30002046c0a585db00ae088c0508435005e121c0a98155801e35320a9c42f09a614442a0865f020e146c241874f029e1a7406f897501fd0286269841101410546000811b0296030c005800f006602f40bd824301621a846eb82b51a99053e10b80748297052c02280ae8297043c00540c98872029406680c90571001e2cb825b0ade001a053c0a707ad051e16f8dd48287029421c82ba8277070c0d3838d01a1048e01f80b102a21a8c34d82570dc236dc29b80d0823308f412d811881d302941eb8fbf0639037610a82171a61011606e804500763a146a28d6904e2322206ec03b0a8e3a1405180d700be392c1f58d371a8a387c6ad40458076151c06e81468077011401d8dfd012d00ee000803b01d1011603c8001008a0fec04b4119853a14a2043c309021210dc26c82bb010e0c4a076c60b03f5038617c83a502c5037621c80d90fb902de076867d0cee2c4a034cbed0aba214427785750ba221f416683730361006e169806f0699002e00d84490015006e0348c5318aa037421c801b18ae197c05284831b9a313c105856f1455006e222800b98aa037405b8c4f0016392c624856f0231002e62a80dd0872029405b8c4f174a2e8c06b8c491842002c11e8c5101c2001415d84db003631340a98efa803711d400d83ce81c3315406e80d71842002c2a48c50816f02dc7aa80dc816f315462b806918a6197c06e8fa70ada39f42438073085e10e40528ba51746035c6248c21001631442488549000a0aec26880b7189a3bec351869b0ea61cc42dc8cfd0a4102de2a48475003639d2034cc5501ba02dc06b8c2100d231440918439014a2e945d181b30b32118406e80b71892315406b8c2100d2314412d823d01c2313473586a30dd6050c32c8c5704f6312a070cc5501ba02dc06b8c2100d231440918c49174a2e8c238890b095e311a05bc0e1189a315405b8c2100d2314474683eb0a8a136406e81230b3e312411e8f2081c3315405b8c2100d231442008e8c816f315406e8439094a00f407080bb1bfe02dc25682371872004c62380cd019e067c12b8cfb0dbe1b1446b8c510b42048a070c16701ba129401e8c550276067c0a78c4b060e05540c78c3901c2052c36386e106d231220aac03d18960c1c0b38c5518a222a436384771891053e18c806a82770374252803d08720344066879d1332004c6278de1046e098c1ca8ec318a2094c62a8173189501de06b8eb880d3002c03b814e800f01a4003815480ef312411e80dd0276002c7228e85170e01dc627414f9f863132059c77b035602ca005c0dd08720294624800b029e314c62b84830bb6311c111821300e9002e6248c4d1df61a940ac8c53085e002a0acc0dd18923bec11e8e85189e054e1f68d86829f037409d8c49089225744928c46828f3a14627413b82ce05c43a48326825f259428d4119888a112c62b854718a6046422080dd014a120c0978c550cbe313c5c483ed189a0d1c1118c4704262c32097c20b01b904662a48c510a8e314c2698c5701ba112c29f83ad1c6a00b42b68c5504ae0722050c00f0141043e03680011272046a06dc2c10699032669380c9073a0d340a98205006101ae03580a38002035c0518df481ab0e5404e40a38b4e3bd2035c00100d6) (q (ReplayFast.packedGroup 6 0x24c6a3893519d202447108d3081233c7c2518f2e80ff059c00e802d0922043c01b805919060024084854900fe149c01e816902de33a40608d4080ff15446f8406d990635040bd8d4680c70ebc07c4037803a0fec066401d803a017c057401f803e038c07d4027802a02ca00ecc8300da33a401b818517d200dc0138053023e042401e80af012235040b7801c806f3514031811f07de00e44b08d311a96029c205402780da33a408f8039004e35142058d4a804f351408f803707de009c05380dc806f0164641402780da35146748027023e0fbc03180371a9210a402c8c8300720484349872700fe02041ef813101ba16045928bd502de3502090c11f00b2320c34e86f91c8a39ac74a814902de08dc22e85571072350201bc0591906047c2a284d90ec61c9c6a583dd090e00da036c1211a8e01b401d8d4880db35146a6872b1a9500fe01f806c8243047c6a28063065e352a08fc0231a8503260ce819b00aa0caa05bc0b7074d00060648000822f045c000411b82760002074c0e9000102ce059800082230d34000410f89e2000201ac1430001005600a803480bf017c000410b82ca0002083c0150489040e1f480008203005419040ff802a120a07dc39d000103863ea8000813b005404e402d805a0002006c0150019037e092800081b700540db40d9802a07f206bcb2b000103564c0800081a73e9c00040d19f560002067ce7d000103367aa8000819720fc00040c790fa0002062cf0d0001030e42e8000817f392c00040bd802a0b7a05cc717000102d60678000815b034c000407180e20002055c0150575028e06c800080cf019c0004031802a00c2045c0d1000101de066800080eb0ae4000407383520002034c0c70001016606b800080af10f4000405388720002028c073000101366a68d1303ee340a012c993140a01f44e24023800200940058023009a035c2ed8050809b100400080250016008c03a804d0026014c02c82b900ca088c4288fa700ad0136012807500ee01d42b38001009a01cc03a807110f60094005802301ba028c02b404d800201d441982b910a201342ed80a30002009400580dd1f4e008c02bcc8907e22bac2b78c8e809b000400a8439019a3eac03a8601021200940058023078e021c11181df03c2071c11381d70ac237d417c8453020217740a3837102be0384642402588060132011c02300f202a42ed80dd00d208f400080750ac6157403b80570802042421c844b0b4e1674012814306e61d940cb8663147d01a600085db00ea158c21c840102122fa40578fa703023a14248898900d1008e04580230bb60372045c07900ee01d2011c001015610047818d470786008c0bb8be90ca2015c08480a900ea10e4056883308da12d404581b5032d02b600080ab015a00b46a2840100ea004c15c885109d2352a056c001002a100478180ab1a8e0f0c0118177170e194403c8075087212742548833002601640668223025a022c1ce81570b3a0aea055c075042e08f403c80770971029e019820d042e029c6a58d451dd2018c393872d0d3a1a6405580ad00fe059c0bd823702620d4a057c4fb1a95029e6b78d6509ee351a007cce919e633c40078cf4812f003c6b4409580022a243fd834c8037006c0004087800201c40ff82b881070054000839701aa034203ac015000210041e98013079e015c084886d0872025c225802511ee050c03a8f4f090501d6000810908020f3c4368057012e112c01288f7028610e4236847b07a6004c6e0808300ea1d5c27185dd023a155406980870af101d62008109079e21b402b80970896009447b8083014e11ec7ed839b1046088c23a8ef5001601d42d4805101ba02d41e087f3077e13cc05c407588020f3c436808308f63f6c1cd8823044611d477a800b00a2037404a80b500ea02ba05acd4d090a35da053c3af1d9a0d7c2d640838002042420083cf10da015c04b844b004a23dc0a18823087211d423d83d30026370477a8083032e029c0ab895101a6155412b8869025202d46a68c910f2e34fa05ac19702ae088c00580b10b52014406e80951fae01d64d6807501f502561ea80ae8107000400a810908020f3c4368057012e112c01288f7028610e423a846d08f60f4c0098dc110463bd404180b5012a0f9c25084bb056204a419c82c305820afc2bc855511e625440d0815f05be06c414a836b14a102d6111800b0cc6029c02880dd017205dc05a8cf2817334e46a381f71add02d60bb807519e9020e0848401079e21b402b80970896009447b84751dea002c0418663014e35d405a8c9102ee35c2041c0010802208c436800b0872353410b8109079e015c04b844b004a23dc0a1822307a6004c77a80950172031c04182b1143102e66a685171aea324449c8044810700540008a431a9a034c520826f147e16a413c8d5906d6057c0ad8082816b353463a8d13001e3442058c1cf016219e4339867f16e102c605886770cfa2e6a058cb6d0cde2dba047cd27011d02be55f8ab30b122aea04bc00108020f3c328809709660f4c00982b9104621b41118418812b10041e7882310da002c53a809514f612ec519807d0446291a04ac40114ea162453c404d8002013403380d9012a392c25a8098814b0fcc6ad40a182f2350a048c015049e024201bc001002a10e42a284d9006d025e00084b11f95) (ReplayFast.packedGroup 6 0x9c01e84c1007500f600080530016001404d8027007a013409b85a9014212cc16d800100a6007c0058037022604540b380131f6601d43518257117900f60268547007716a40504005804e01342d48004801f0d741d740058002002c084805306de03e406f83670076019409c80050789002e090800a800300f402980830002018c02980f9014e019417d83c500fe001e090809e800b01f40024001800600f4031804d007e094c029860f013602e400380dd0142012426084bd09660d8400080d100ce015c0128137001e022c3388a1b03a22652000c00300a6094c0cb806f0212008c16c8071010e027c000824f00b5022e4fd899701ee2872003c03d00a6020c02980b90136183c03181090142130425e8007025e027c0438220800f000c029804d007e094c331806f02ce02e404d860f00c604240038087019a032c16c836b071a022a003c00300a6026c031804d007e094c33181670172183c01e8137000e0b6c1b54007800600dc029806f02120c3416c800f00e205dc03a8d6d1ade095c32f80068173000c029809b007a018c026803f04a6008c180830305ee02e40b3853906d61bdc05084bd013e0fcc03f89c68173000c17b82bf0582014c04d803d00c6013401f82530172065c2d080ab04c6055c04540dd80a600f404140b986d61bdc024409b85fa029a01ec00300c6013401f825300a6151c01e80b90cc6026c4d480a705fa0f22031c5a9009900fe02685a90006014c03180dd007e020a06ec00300c60ebc0298135033a020c04dc54707b5018e00183af00c604d40ce804880c70ebc031842100ae026c01b805300d60e7c07d821705d9026e023809a8187000c7ef8d54816f008c01c8d60814302845078a0d0cde281a050c0a1146219f451340a18ce219dc51240499366268c33889b08017042c024800a80af021c084860f060204c40978220809b009c4f3805713aa19c433b867513ca27744f1868b098211140264057804e279c02980a700ca0bec17e804d13c619cc22289dc809b26444df89d700fa027a013c053004d00f6001810080770b1416883b0805308f409b400580ca01fc4c740038a9204b400186110c1e0b441628029027e0ec4002844907ea024c0608c1e800b000c004860f0b9e00ec03c8479024d000e01d8029027e030c20a812d01fe00f40b384fd009a00b411e8e450d461a7c375871d0006026406e827f073602dc4738d3e800700a409f803d02ce0134096802d1c8a1a8c37086eb047a030c26f84db09ba04240028349032a000c14d82191aed0136011812d007a059c02680c309fa00ec20a80ff09be136c26e8109000a00a40ca80a11ac2358c6af83490cbe01fc04c8ac306b602da026c029027e047c0c580a11ac6353c7d9807f070500f601d80c3082a03fc0118029007a013402b80a11ac2358c6768d5f0cbe11e453085a90a1d015e014803d0046030c26f86e50052062c244404d825a00a409f803b0186137c20a80ff007a03bc0b48023014235846b18d5f0182197c03f8d5b14c2295c02883fb0132077402b403d825a030c26f84d1082a00a409f804d02d200b4722869b0d3e36dc13083f3010a14ec078823d007a05340cf805c809b04b4016812d005204fc081803b0186105407f84db09ba042400280030cb2116c19e83490a1e01342e38099042e123405b813d0cf23f6c5474003847a000c6ab4103825a00b4014813f025a205c12d82491aed030e0848005006900a602c82bd0186014c01380290212040c2a48e91025a007402f82170132016403583af022e004c04885a9016e33dc01e8d7702d635d209fc549026e04b209dc217078904de0118045190d038e0608d6a816701c40338e410ff60bcc091405d80fe03943cc825700ba02b2053c0df076101b603f80b680cb037c0364045991e01140598c88808b0fec0168c8f04b6165c01c8c8d085e0fcc0328053015e034c2b684af000616d4640823704761d743af8767190a1be439986ed0986164c13e8c710c2e0e6c1de8c8b01fe324432c8549016100e60228039191e038c0178c88808b00b477d869f04c2029c0224131810e048a03cc2d7058a01e4286412f80a6019c05180b50242012c0928076825b028c09080be81eb0b1417f81410552380a079c3f30a71033617981db0449005e10183010245001e11e80ef02ce05dc003807913ce27444cb80f501e601f450e89fb142e181425b82af06c603e2003c5970082026c00b8e27060a38fc36d875d066e210c2158d67000e033204dc121013504ae16082bf04c502d60298067014602d2094c067009201dc05a8125813604dc005407980f2051202dc07900b5048e03c8226813301e4111400b8132002a04dc09b0015027e04f800a8243101c005410b827e002a023c04700150126024800a8147028c005404b8096002a033c06700150406085819c80af015c080411b902e00b2001c0030059041e40d802c81cb1bc4016401f81ca007a013c02701fd023e165808e81f7046c0834085810a00b2071c07f0815030627b802c816705f401640af80ae3aa2053c7b50059026603380988137019c04d4015886e0052049c0091831024602c8de080ff085c016406d85f20ec2016c11f006e016400e8c83005e043c6a4856d005a391435187531a9616cc6a6402d803a00dc08f8059190600b41f9807f00da))) (q (ReplayFast.packedGroup 6 0x8e00280a28043019c002c011001a008411e80050043011402c805f006e00441dd8012803f0424092401d821204ba000c0011921000e00080031ae1006e0018001183500660008cf6802f00045ec40158002024a009c0011a7d003e0008bf48017014c03b4005800a041a004c0a30015001600283190012003c0358136801f00440048001001a08f4735869f04c21a8c3428033000a0c641f9807f01ca02145f38e5d01020dd4173806107461c4c33380ed05dd0026000810900a6003403380a3016a01dc004823d002204840078bf5024a04a40258cf7081e34fa008c0010046358a007c003008235ba004c0a302420022006c0011a9900160008d4d001a001400180011aee008c6b183b71ae2014c0078c9100723bec6ba80ff0d363bac2ca80350002000c64880231ac635c477d869f04c21a6c1db80391aea3bac0bd823d00a6038c1f9811b00ba0fec2d78f931519003e00080231ac6017c1dd8d3e801b028c00281210006000403380530046042405a807717ea35c46b18129024a33dc02580431a7d0026000806700a6042405a807717ea32440238124800f0004011805f050900166ac8001800200142248006800b000c004800500a602f446f893d0002028c01680250066008c054863d049a0e7c1f980391aaa030c6a98c1109a613e40068d32800f000c002800900a602f432d85f31062000405183af00fe003c001800900020094054800500a602f449e88df01460264006865b0be60ebc084841d0b52112c003842d033a032407e8014801f2b7c570858915b500360018167101e04d402a88028013001400483590026093c006828f1c82005a006c5a50009002600285a50006004c12780070002028c01180050caa0c6403583cd08961124008800900320c6c1b280f308590026009824f000e001432a83cd00020034225844901460424327800904520d0400781e50056005602a80d901ea048a007c0010146042400e807912a100260018001001a004c12784490896001432a83cd0166001c051802300a6002405780d3019e07943d3820308aa039c00e8123011e03a417f83e0801b00142cf8034800f0004051810900a6001430882eb10fe001c00787fb04d60032009c001014600b403f80050026005400d801f004e000402c8023026e008432f8d3d07423582013c5a9158500860008059026e04646b9401f80020164014401780a6005a00ec003000201640cb86630859006e017800100b2008c09b80b7007203046ad4017863e07d40564015800a0bac43f80c5059a014401080150af216942aa4015800a21fc1758611058e18a432a85dd0b3e036a009c09900290016002801305f20ec40078014802700040518013003a01640118005041a04dc11e87af0d3e098400b8d5b07e207ca00bc0170002028c02c81370026007411e8005041a00e41c080971acd005e00180010146004c00e8059004600141068137047a35941c08d5c802700040518053000a014400b8013000f03fc0628006802f005c087400f859a0afc09140058002028c002800f000201fc00d801f161e19fc2258afc803f000433d867d0a5d006e007800115c22b8c33c844b15b9004e000844b01610016000844b00a6004c00a801f0036003c10b8004803f007c00a4025802a000402c8136803f007408e80c680370e2c003401581460002009c00100d202d4000844b00fe003c0028013002a11240004015801e2bb40fc8ae68027000c1c4808d063e0bec14c83af07d6008c00980730dee19a47998379099d004e1f581b10a621332007c0010896003c1668013023a0e2c1c480c70002028c00e8fdb0af217d410b8449003600545828b0b0afe2bba00dcaf915ee15fc57340159fb617d4337807b161a15fc5834013801e000405184490026034c00e801508ca085c00d8aef15b619f4573401b8002028c02c8023026e029406080b6802b000403680a280270afc16680890ae9003e00080a30266014c003806d08960002003c09d002a1dea000c0530002019c05a80d10a6a003c00384c10259003e000801b0169000601b8027001e014c0008065013604ea000c037004e003c00080f9014212f42608099042e00944e7867113a100060188001002601d400dc00f00a6009c09580a701f1000600d8001046e014c04a8087003d00c600d8001046e015c16d80188037014c2b280270076006c0098075022204ac1b38339006100ee013800f00a6021c30e811100ce04c417c80f88037014c00082370036044436682db00760bc4053403b804e00c600780f88037014c2af856500e20b540dd803101d6035c16a810900a60ed4135859d0155003e000823700a6003c01d80870036169404a401b8002006c11b800f01c204dc025403b80a6000411b800f0b4a007e05981108037000400d823d006d006e0078001021208f45f4812e801f0004007801b19060904698401b847a08e4640400f8006014c00080bd046e024405d806b002607ac211831900ea1cec191400587f20f02000c04d0b5200140138001001600dc026805300ca026c007813a800b001400d84bd004e028200dc02701f10016000804d00a6001406a8b871bfe007c082810d0b420b6c055801b0996115424d401f800a02fc0298b870106000400f804d04a616a41d7804f01f213042598114800b013402980050136) (q (ReplayFast.packedGroup 1 0x1a001c00500220024001801d002a006c1be801680070024008800d000608f400c8012801300140044019881e0062005c0210046002a012c0050169) (ReplayFast.packedGroup 0 0x12800b0046001400680030002003c023801f07d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23569 : (runProg 6 (evenMask 217) (s23569,get4 s23569 0) p23569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h80 h85 h104 h108 h118 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u118 (R u104 (R u101 Z1934 101) 104) 118)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u118 (R u104 Z2888 104) 118) 120)
  have u128 := (R u120 (R u118 (R u104 Z2899 104) 118) 120)
  have u88 := (R u120 (R u118 (R u104 Z2901 104) 118) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s23569 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4134,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z970 91),(R Z4846 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z6398 u128 128),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z164 u8 8),Z4380,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1254,Z5148,Z1254,Z1254⟩,⟨Z2160,(R (R Z6932 u16 16) u80 80),Z2160,Z2160⟩,Z3317⟩,⟨⟨Z492,Z4560,Z492,Z492⟩,⟨(R u91 Z1429 91),Z5403,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2368,(R Z7213 u119 119),Z2368,Z2368⟩,Z3589⟩,⟨⟨Z702,Z4722,Z702,Z702⟩,⟨(R u27 Z1570 27),Z5774,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2651 52),Z7513,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4210,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z4882 u8 8),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z1902 101),(R (R Z6716 u16 16) u80 80),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z193,Z4434,Z193,Z193⟩,⟨Z1345,Z5192,Z1345,Z1345⟩,⟨(R u108 Z2252 108),(R Z6976 u88 88),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3376⟩,⟨⟨(R u27 Z531 27),Z4594,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1504,Z5438,Z1504,Z1504⟩,⟨Z2408,(R (R Z7302 u16 16) u80 80),Z2408,Z2408⟩,Z3639⟩,⟨⟨Z739,(R Z4756 u8 8),Z739,Z739⟩,⟨(R Z1627 u16 16),Z5963,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u120 (R u118 Z2783 118) 120),(R Z7721 u119 119),(R u120 (R u118 Z2783 118) 120),(R u120 (R u118 Z2783 118) 120)⟩,(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4264,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1101 21),Z5074,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z6758,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,Z3174⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4474,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1380 91),Z5325,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2268 108),(R (R Z7068 u16 16) u80 80),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3443⟩,⟨⟨(R u108 Z607 108),Z4630,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1527,Z5506,Z1527,Z1527⟩,⟨Z2438,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2438,Z2438⟩,Z3718⟩,⟨⟨Z883,(R Z4785 u8 8),Z883,Z883⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6080,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2929 57),(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4310,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5101,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2138 u44 44),(R Z6823 u88 88),(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z3233⟩,⟨⟨(R u1 Z411 1),Z4524,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1397 27),Z5370,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),(R (R Z7173 u16 16) u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3524⟩,⟨⟨Z668,Z4670,Z668,Z668⟩,⟨Z1543,Z5710,Z1543,Z1543⟩,⟨Z2577,(R (R (R Z7451 u16 16) u80 80) u119 119),Z2577,Z2577⟩,Z3822⟩,⟨⟨Z924,(R Z4808 u8 8),Z924,Z924⟩,⟨Z1799,Z6276,Z1799,Z1799⟩,(R u57 Z2947 57),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4148,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z980 91),(R Z4854 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1880 37),(R Z6472 u88 88),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z172,Z4394,Z172,Z172⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5154,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2193 u44 44),(R (R Z6937 u16 16) u80 80),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3333⟩,⟨⟨Z499,Z4568,Z499,Z499⟩,⟨(R u21 Z1461 21),Z5409,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2377 u102 102),(R Z7233 u88 88),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3596⟩,⟨⟨Z706,Z4730,Z706,Z706⟩,⟨(R u91 Z1585 91),Z5782,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2661 52),Z7533,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4222,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z4889 u8 8),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u37 Z1969 37),(R Z6730 u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z247,Z4446,Z247,Z247⟩,⟨Z1353,Z5221,Z1353,Z1353⟩,⟨(R u108 Z2256 108),(R Z6990 u119 119),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3384⟩,⟨⟨(R u91 Z550 91),Z4602,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1509,Z5451,Z1509,Z1509⟩,⟨Z2418,Z7314,Z2418,Z2418⟩,Z3645⟩,⟨⟨Z765,(R Z4761 u8 8),Z765,Z765⟩,⟨(R Z1632 u16 16),(R Z5982 u88 88),(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u120 (R u118 Z2794 118) 120),(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4276,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1109,Z5078,Z1109,Z1109⟩,⟨(R u120 (R u104 Z2056 104) 120),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u120 (R u104 Z2056 104) 120),(R u120 (R u104 Z2056 104) 120)⟩,(R Z3183 u54 54)⟩,⟨⟨Z343,Z4482,Z343,Z343⟩,⟨(R u91 Z1384 91),Z5334,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2272 108),(R (R Z7073 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3449⟩,⟨⟨Z621,Z4642,Z621,Z621⟩,⟨Z1531,Z5548,Z1531,Z1531⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3746⟩,⟨⟨Z901,(R Z4793 u8 8),Z901,Z901⟩,⟨(R Z1735 u38 38),(R (R Z6112 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2933 121),(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4326,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1199 u88 88) u119 119),Z5116,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨(R Z2143 u44 44),(R Z6872 u119 119),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z447 65),Z4532,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1401 27),Z5376,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3547⟩,⟨⟨Z676,Z4682,Z676,Z676⟩,⟨Z1548,Z5736,Z1548,Z1548⟩,⟨Z2587,(R (R (R Z7459 u16 16) u80 80) u119 119),Z2587,Z2587⟩,Z3830⟩,⟨⟨Z930,(R Z4813 u8 8),Z930,Z930⟩,⟨Z1817,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1817,Z1817⟩,(R u57 Z2951 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4164,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1001,(R Z4863 u8 8),Z1001,Z1001⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6516,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z185,Z4414,Z185,Z185⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5171,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2198 108),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3351⟩,⟨⟨Z507,Z4580,Z507,Z507⟩,⟨(R Z1495 u85 85),Z5416,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2382,(R Z7282 u128 128),Z2382,Z2382⟩,Z3615⟩,⟨⟨Z716,(R Z4736 u8 8),Z716,Z716⟩,⟨(R u91 Z1592 91),Z5814,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z7646 u88 88),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4234,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4903 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1973 37),Z6739,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4458,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1357,Z5315,Z1357,Z1357⟩,⟨(R u108 Z2260 108),Z7003,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3390⟩,⟨⟨Z565,Z4614,Z565,Z565⟩,⟨Z1513,Z5465,Z1513,Z1513⟩,⟨Z2427,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2427,Z2427⟩,Z3663⟩,⟨⟨(R Z773 u80 80),(R Z4766 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z6028 u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,Z2824,(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4286,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u118 Z1140 118),Z5083,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u121 Z2093 121),(R (R Z6787 u16 16) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3194⟩,⟨⟨Z350,Z4504,Z350,Z350⟩,⟨(R u91 Z1389 91),Z5339,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2276,Z2276⟩,Z3489⟩,⟨⟨(R Z643 u5 5),Z4650,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1535,Z5578,Z1535,Z1535⟩,⟨(R u121 Z2525 121),(R (R Z7435 u16 16) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3754⟩,⟨⟨Z908,(R Z4798 u8 8),Z908,Z908⟩,⟨(R Z1760 u102 102),(R Z6162 u119 119),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u121 Z2938 121),Z4062⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4342,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1206,Z5135,Z1206,Z1206⟩,⟨Z2148,(R (R Z6902 u16 16) u80 80),Z2148,Z2148⟩,Z3268⟩,⟨⟨Z463,Z4544,Z463,Z463⟩,⟨(R u91 Z1421 91),Z5381,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,(R (R Z7196 u16 16) u80 80),Z2342,Z2342⟩,Z3564⟩,⟨⟨Z680,Z4690,Z680,Z680⟩,⟨Z1552,Z5752,Z1552,Z1552⟩,⟨Z2636,(R (R (R Z7478 u16 16) u80 80) u128 128),Z2636,Z2636⟩,Z3854⟩,⟨⟨Z934,(R Z4825 u8 8),Z934,Z934⟩,⟨(R u52 Z1828 52),(R (R (R Z6344 u16 16) u80 80) u119 119),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u57 Z2956 57),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4184,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1010,(R Z4869 u8 8),Z1010,Z1010⟩,⟨(R u101 Z1897 101),(R Z6600 u128 128),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R Z3075 u44 44)⟩,⟨⟨Z189,Z4426,Z189,Z189⟩,⟨Z1329,Z5180,Z1329,Z1329⟩,⟨(R u108 Z2205 108),Z6953,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3359⟩,⟨⟨Z511,Z4587,Z511,Z511⟩,⟨Z1500,Z5426,Z1500,Z1500⟩,⟨Z2401,(R (R Z7296 u16 16) u80 80),Z2401,Z2401⟩,Z3632⟩,⟨⟨(R Z720 u80 80),(R Z4751 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1603,Z5854,Z1603,Z1603⟩,⟨(R u118 (R u101 Z2732 101) 118),(R Z7655 u88 88),(R u118 (R u101 Z2732 101) 118),(R u118 (R u101 Z2732 101) 118)⟩,(R Z3982 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4250,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1096 21),Z5065,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6749 u16 16) u80 80),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z296 u102 102),Z4466,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u27 Z1372 27),Z5320,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2264 108),(R Z7041 u88 88),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3434⟩,⟨⟨(R u108 Z595 108),Z4622,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1517,Z5473,Z1517,Z1517⟩,⟨Z2432,(R (R Z7405 u16 16) u80 80),Z2432,Z2432⟩,Z3708⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4781 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6058,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2831 u56 56),(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4302,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1151 21),Z5088,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2109 121),Z6795,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u118 Z3204 118)⟩,⟨⟨(R u104 Z386 104),Z4516,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u91 Z1393 91),Z5362,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2304 101),(R Z7109 u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3517⟩,⟨⟨Z657,Z4662,Z657,Z657⟩,⟨Z1539,Z5616,Z1539,Z1539⟩,⟨(R u52 Z2544 52),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3795⟩,⟨⟨Z918,(R Z4804 u8 8),Z918,Z918⟩,⟨Z1765,(R Z6232 u128 128),Z1765,Z1765⟩,(R u121 Z2942 121),Z4082⟩⟩,⟨⟨⟨Z141,Z4360,Z141,Z141⟩,⟨(R (R Z1224 u8 8) u56 56),Z5142,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2156 108),Z6918,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3276⟩,⟨⟨Z478,Z4552,Z478,Z478⟩,⟨(R u91 Z1425 91),Z5398,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2353 u38 38),(R Z7203 u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3572⟩,⟨⟨Z690,Z4702,Z690,Z690⟩,⟨(R u27 Z1560 27),Z5767,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2645 u116 116) u119 119),(R Z7502 u88 88),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,Z3861⟩,⟨⟨(R u27 Z945 27),(R Z4836 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1848,Z6366,Z1848,Z1848⟩,(R u121 Z2976 121),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4138,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z971 91),(R Z4847 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 Z1857 104),(R Z6450 u88 88),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u121 Z2981 121)⟩,⟨⟨Z165,Z4382,Z165,Z165⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5150,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2162,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2162,Z2162⟩,Z3325⟩,⟨⟨Z496,Z4562,Z496,Z496⟩,⟨(R u91 Z1430 91),Z5405,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2371,(R Z7214 u128 128),Z2371,Z2371⟩,Z3591⟩,⟨⟨Z703,Z4724,Z703,Z703⟩,⟨(R u27 Z1571 27),Z5776,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2655 52),Z7516,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4214,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z4886 u8 8),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u101 Z1903 101),Z6721,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4438,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1347,Z5193,Z1347,Z1347⟩,⟨(R u108 Z2253 108),(R Z6977 u88 88),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3378⟩,⟨⟨(R u91 Z541 91),Z4596,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1505,Z5441,Z1505,Z1505⟩,⟨Z2412,(R (R (R Z7305 u16 16) u80 80) u119 119),Z2412,Z2412⟩,Z3641⟩,⟨⟨(R Z747 u16 16),(R Z4757 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1629 u16 16),(R (R Z5970 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u118 Z2784 118),Z7735,(R u118 Z2784 118),(R u118 Z2784 118)⟩,(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4270,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1103 21),Z5075,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u120 (R u104 Z2047 104) 120),Z6759,(R u120 (R u104 Z2047 104) 120),(R u120 (R u104 Z2047 104) 120)⟩,(R Z3180 u54 54)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4476,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1381 91),Z5326,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2269 108),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3445⟩,⟨⟨(R u108 Z611 108),Z4632,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1528,Z5507,Z1528,Z1528⟩,⟨(R u108 Z2462 108),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3719⟩,⟨⟨Z894,(R Z4787 u8 8),Z894,Z894⟩,⟨Z1712,(R Z6094 u119 119),Z1712,Z1712⟩,(R u121 Z2930 121),(R Z4042 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4312,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u119 119),Z5105,(R (R (R Z1196 u85 85) u88 88) u119 119),(R (R (R Z1196 u85 85) u88 88) u119 119)⟩,⟨(R Z2139 u44 44),Z6830,(R Z2139 u44 44),(R Z2139 u44 44)⟩,Z3234⟩,⟨⟨(R u65 Z434 65),Z4526,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1398 27),Z5371,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),Z7174,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3525⟩,⟨⟨Z669,Z4672,Z669,Z669⟩,⟨Z1544,Z5714,Z1544,Z1544⟩,⟨(R u118 Z2584 118),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u118 Z2584 118),(R u118 Z2584 118)⟩,Z3823⟩,⟨⟨Z925,(R Z4810 u8 8),Z925,Z925⟩,⟨Z1812,(R (R Z6294 u16 16) u80 80),Z1812,Z1812⟩,(R u57 Z2948 57),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4150,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z982 91),(R Z4856 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1882 37),(R Z6476 u88 88),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z173,Z4396,Z173,Z173⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5155,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2194 u44 44),(R (R Z6940 u16 16) u80 80),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3337⟩,⟨⟨Z501,Z4570,Z501,Z501⟩,⟨Z1470,Z5410,Z1470,Z1470⟩,⟨(R Z2379 u102 102),(R (R Z7236 u88 88) u119 119),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3602⟩,⟨⟨Z707,Z4732,Z707,Z707⟩,⟨(R u91 Z1586 91),Z5787,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2662 52),Z7534,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4226,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1044 21),(R Z4897 u8 8),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1970 37),Z6731,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4448,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1354,Z5272,Z1354,Z1354⟩,⟨(R u108 Z2257 108),Z6992,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3385⟩,⟨⟨(R u91 Z554 91),Z4604,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1510,Z5452,Z1510,Z1510⟩,⟨Z2420,(R Z7334 u88 88),Z2420,Z2420⟩,Z3649⟩,⟨⟨Z770,(R Z4762 u8 8),Z770,Z770⟩,⟨(R (R Z1654 u88 88) u128 128),Z5988,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u118 Z2797 118),(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4278,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1112,Z5079,Z1112,Z1112⟩,⟨(R u120 (R u104 Z2057 104) 120),(R (R Z6782 u16 16) u80 80),(R u120 (R u104 Z2057 104) 120),(R u120 (R u104 Z2057 104) 120)⟩,(R Z3184 u54 54)⟩,⟨⟨Z347,Z4486,Z347,Z347⟩,⟨(R u91 Z1385 91),Z5335,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2273 108),(R (R Z7076 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3456⟩,⟨⟨(R Z639 u5 5),Z4644,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1532,Z5550,Z1532,Z1532⟩,⟨(R u57 Z2490 57),(R (R (R (R Z7432 u16 16) u80 80) u88 88) u119 119),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3749⟩,⟨⟨Z904,(R Z4794 u8 8),Z904,Z904⟩,⟨(R Z1737 u38 38),Z6114,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2934 121),Z4050⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4328,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5122,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u108 Z2144 108),(R (R Z6883 u119 119) u128 128),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4534,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1402 27),Z5377,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2325,(R (R Z7191 u16 16) u80 80),Z2325,Z2325⟩,Z3550⟩,⟨⟨Z677,Z4684,Z677,Z677⟩,⟨Z1549,Z5737,Z1549,Z1549⟩,⟨(R Z2591 u116 116),(R (R (R Z7460 u16 16) u80 80) u128 128),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3833⟩,⟨⟨Z931,(R Z4819 u8 8),Z931,Z931⟩,⟨Z1818,(R (R Z6308 u16 16) u80 80),Z1818,Z1818⟩,(R u57 Z2952 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4178,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 Z1002 52),(R Z4865 u8 8),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1894 101),(R Z6528 u119 119),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z186,Z4416,Z186,Z186⟩,⟨Z1307,Z5175,Z1307,Z1307⟩,⟨(R u108 Z2200 108),Z6948,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3352⟩,⟨⟨Z508,Z4582,Z508,Z508⟩,⟨Z1496,Z5417,Z1496,Z1496⟩,⟨Z2388,(R (R Z7292 u119 119) u128 128),Z2388,Z2388⟩,Z3616⟩,⟨⟨Z717,(R Z4740 u8 8),Z717,Z717⟩,⟨(R u91 Z1596 91),Z5850,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z7647 u88 88),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4242,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4910,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1974 37),Z6742,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z3143 121)⟩,⟨⟨Z287,Z4460,Z287,Z287⟩,⟨Z1358,Z5317,Z1358,Z1358⟩,⟨(R u108 Z2261 108),(R Z7026 u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3415⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4616,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1514,Z5468,Z1514,Z1514⟩,⟨Z2429,(R (R Z7400 u16 16) u80 80),Z2429,Z2429⟩,Z3665⟩,⟨⟨(R Z774 u80 80),(R Z4767 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6030,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,(R Z2827 u56 56),(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4288,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u118 Z1141 118),Z5085,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u121 Z2100 121),(R (R Z6788 u16 16) u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u118 Z3201 118)⟩,⟨⟨Z352,Z4506,Z352,Z352⟩,⟨(R u91 Z1390 91),Z5341,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),(R Z7083 u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3491⟩,⟨⟨Z645,Z4652,Z645,Z645⟩,⟨Z1536,Z5587,Z1536,Z1536⟩,⟨(R u121 Z2529 121),(R (R Z7438 u16 16) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3756⟩,⟨⟨Z909,(R Z4801 u8 8),Z909,Z909⟩,⟨(R Z1761 u102 102),(R Z6166 u128 128),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2939 121),Z4070⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4348,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1212,Z5136,Z1212,Z1212⟩,⟨Z2150,Z6903,Z2150,Z2150⟩,Z3270⟩,⟨⟨Z471,Z4546,Z471,Z471⟩,⟨(R u91 Z1422 91),Z5383,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,(R (R Z7197 u16 16) u80 80),Z2345,Z2345⟩,Z3566⟩,⟨⟨Z681,Z4692,Z681,Z681⟩,⟨(R u27 Z1554 27),Z5754,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2641 u116 116) u119 119),(R (R (R Z7481 u16 16) u80 80) u119 119),(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩,Z3858⟩,⟨⟨Z935,(R Z4826 u8 8),Z935,Z935⟩,⟨(R u52 Z1834 52),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u121 Z2973 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4186,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,(R Z4874 u8 8),Z1018,Z1018⟩,⟨(R u101 Z1898 101),(R Z6672 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u108 Z3094 108)⟩,⟨⟨Z190,Z4428,Z190,Z190⟩,⟨Z1330,Z5184,Z1330,Z1330⟩,⟨Z2222,(R Z6957 u119 119),Z2222,Z2222⟩,Z3372⟩,⟨⟨Z512,Z4588,Z512,Z512⟩,⟨Z1501,Z5428,Z1501,Z1501⟩,⟨Z2403,(R (R Z7297 u16 16) u80 80),Z2403,Z2403⟩,Z3633⟩,⟨⟨(R Z721 u80 80),(R Z4752 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1606,Z5872,Z1606,Z1606⟩,⟨(R u118 (R u101 Z2734 101) 118),(R (R Z7658 u88 88) u119 119),(R u118 (R u101 Z2734 101) 118),(R u118 (R u101 Z2734 101) 118)⟩,(R Z3986 u8 8)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4254,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1097 21),Z5066,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1995 101),Z6750,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z3155⟩,⟨⟨(R Z297 u102 102),Z4468,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u27 Z1377 27),Z5321,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2265 108),(R (R Z7053 u16 16) u80 80),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3437⟩,⟨⟨(R u108 Z600 108),Z4624,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1518,Z5478,Z1518,Z1518⟩,⟨Z2433,(R (R Z7406 u16 16) u80 80),Z2433,Z2433⟩,Z3710⟩,⟨⟨(R u65 Z859 65),(R Z4782 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6062,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z2915 57),(R Z4028 u8 8)⟩⟩,⟨⟨⟨Z87,Z4304,Z87,Z87⟩,⟨(R u21 Z1152 21),Z5090,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2112,Z6796,Z2112,Z2112⟩,(R Z3207 u128 128)⟩,⟨⟨(R u104 Z392 104),Z4518,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1394,Z5363,Z1394,Z1394⟩,⟨(R u101 Z2307 101),(R Z7112 u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3519⟩,⟨⟨Z660,Z4664,Z660,Z660⟩,⟨Z1540,Z5661,Z1540,Z1540⟩,⟨(R u52 Z2557 52),(R (R Z7444 u16 16) u80 80),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3799⟩,⟨⟨Z920,(R Z4805 u8 8),Z920,Z920⟩,⟨Z1773,(R (R Z6234 u16 16) u80 80),Z1773,Z1773⟩,(R u121 Z2943 121),Z4084⟩⟩,⟨⟨⟨Z149,Z4362,Z149,Z149⟩,⟨(R (R Z1225 u8 8) u56 56),Z5145,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2157 108),(R Z6920 u88 88),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3277⟩,⟨⟨Z484,Z4554,Z484,Z484⟩,⟨(R u91 Z1426 91),Z5400,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2354 u38 38),Z7204,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3574⟩,⟨⟨Z691,Z4704,Z691,Z691⟩,⟨(R u27 Z1564 27),Z5771,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2646 u119 119),(R Z7503 u88 88),(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3862⟩,⟨⟨(R u27 Z954 27),(R Z4837 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6380,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,(R u121 Z2977 121),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4142,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z973 91),(R Z4849 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 Z1859 108),(R Z6454 u88 88),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z166 u8 8),Z4386,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5151,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2168,(R (R Z6935 u16 16) u80 80),Z2168,Z2168⟩,Z3326⟩,⟨⟨Z497,Z4564,Z497,Z497⟩,⟨Z1447,Z5406,Z1447,Z1447⟩,⟨Z2374,(R Z7228 u88 88),Z2374,Z2374⟩,Z3593⟩,⟨⟨Z704,Z4726,Z704,Z704⟩,⟨(R u91 Z1580 91),Z5778,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2656 52),(R Z7520 u119 119),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4218,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1039 u116 116),(R Z4887 u8 8),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R u101 Z1904 101) u102 102),Z6722,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4442,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1350,Z5213,Z1350,Z1350⟩,⟨(R u108 Z2254 108),Z6982,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3380⟩,⟨⟨(R u91 Z544 91),Z4598,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1506,Z5443,Z1506,Z1506⟩,⟨Z2414,(R (R (R Z7306 u16 16) u80 80) u128 128),Z2414,Z2414⟩,Z3642⟩,⟨⟨Z761,(R Z4758 u8 8),Z761,Z761⟩,⟨(R Z1630 u16 16),(R (R Z5972 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u120 (R u118 Z2790 118) 120),(R Z7740 u128 128),(R u120 (R u118 Z2790 118) 120),(R u120 (R u118 Z2790 118) 120)⟩,(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4272,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1106,Z5076,Z1106,Z1106⟩,⟨(R u120 (R u104 Z2054 104) 120),(R (R Z6764 u16 16) u80 80),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,Z3181⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4478,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1382 91),Z5327,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2270 108),(R (R Z7071 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3446⟩,⟨⟨(R Z612 u80 80),Z4638,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1529,Z5545,Z1529,Z1529⟩,⟨(R u104 Z2463 104),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3722⟩,⟨⟨Z896,(R Z4788 u8 8),Z896,Z896⟩,⟨Z1726,(R Z6098 u128 128),Z1726,Z1726⟩,(R u121 Z2931 121),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4320,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1197 u85 85) u88 88) u119 119),Z5112,(R (R (R Z1197 u85 85) u88 88) u119 119),(R (R (R Z1197 u85 85) u88 88) u119 119)⟩,⟨(R Z2140 u44 44),Z6839,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4528,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1399 27),Z5372,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),Z7182,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3545⟩,⟨⟨Z670,Z4674,Z670,Z670⟩,⟨Z1545,Z5716,Z1545,Z1545⟩,⟨(R u118 Z2585 118),(R (R Z7455 u16 16) u80 80),(R u118 Z2585 118),(R u118 Z2585 118)⟩,Z3824⟩,⟨⟨Z927,(R Z4811 u8 8),Z927,Z927⟩,⟨Z1813,(R (R Z6296 u16 16) u80 80),Z1813,Z1813⟩,(R u57 Z2949 57),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4154,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z989,(R Z4857 u8 8),Z989,Z989⟩,⟨(R u37 Z1883 37),(R (R Z6486 u88 88) u119 119),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z175,Z4410,Z175,Z175⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5156,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2195 u44 44),(R (R Z6941 u16 16) u80 80),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3339⟩,⟨⟨Z504,Z4572,Z504,Z504⟩,⟨Z1476,Z5411,Z1476,Z1476⟩,⟨(R Z2380 u102 102),Z7248,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3613⟩,⟨⟨Z714,(R Z4733 u8 8),Z714,Z714⟩,⟨(R u91 Z1590 91),Z5788,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2663 52),(R Z7537 u119 119),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4228,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4901 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1971 37),(R (R Z6733 u16 16) u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4450,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1355,Z5276,Z1355,Z1355⟩,⟨(R u108 Z2258 108),Z6996,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3386⟩,⟨⟨(R u91 Z557 91),Z4610,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1511,Z5453,Z1511,Z1511⟩,⟨Z2421,(R (R Z7341 u88 88) u119 119),Z2421,Z2421⟩,Z3651⟩,⟨⟨(R Z771 u80 80),(R Z4763 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6022 u119 119),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u118 (R Z2804 u102 102) 118),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4280,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,Z5081,Z1138,Z1138⟩,⟨(R u104 (R Z2059 u102 102) 104),(R (R Z6783 u16 16) u80 80),(R u104 (R Z2059 u102 102) 104),(R u104 (R Z2059 u102 102) 104)⟩,(R u118 Z3192 118)⟩,⟨⟨Z348,Z4492,Z348,Z348⟩,⟨(R u91 Z1387 91),Z5337,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2274 108),(R (R Z7077 u16 16) u80 80),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3465⟩,⟨⟨(R Z640 u5 5),Z4646,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1533,Z5572,Z1533,Z1533⟩,⟨(R u57 Z2493 57),(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3750⟩,⟨⟨Z905,(R Z4796 u8 8),Z905,Z905⟩,⟨Z1752,(R Z6122 u88 88),Z1752,Z1752⟩,(R u121 Z2935 121),Z4054⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4330,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1202,Z5125,Z1202,Z1202⟩,⟨(R u108 Z2145 108),(R (R Z6886 u16 16) u80 80),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3265⟩,⟨⟨Z455,Z4536,Z455,Z455⟩,⟨(R u27 Z1403 27),Z5379,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,(R (R Z7192 u16 16) u80 80),Z2329,Z2329⟩,Z3551⟩,⟨⟨Z678,Z4686,Z678,Z678⟩,⟨Z1550,Z5750,Z1550,Z1550⟩,⟨Z2594,(R (R Z7474 u16 16) u80 80),Z2594,Z2594⟩,Z3835⟩,⟨⟨Z932,(R Z4821 u8 8),Z932,Z932⟩,⟨(R u52 Z1821 52),(R (R (R Z6341 u16 16) u80 80) u119 119),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u57 Z2953 57),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4180,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 Z1005 52),(R Z4866 u8 8),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1895 101),Z6534,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z187,Z4422,Z187,Z187⟩,⟨Z1319,Z5176,Z1319,Z1319⟩,⟨(R u108 Z2201 108),Z6949,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3353⟩,⟨⟨Z509,Z4584,Z509,Z509⟩,⟨(R Z1498 u85 85),Z5420,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2389,(R (R Z7293 u16 16) u80 80),Z2389,Z2389⟩,Z3619⟩,⟨⟨(R Z718 u80 80),(R Z4749 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1597 91),Z5851,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2700,(R (R Z7650 u88 88) u119 119),Z2700,Z2700⟩,(R Z3974 u8 8)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4244,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5020,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z6747 u128 128),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u121 Z3144 121)⟩,⟨⟨Z294,Z4462,Z294,Z294⟩,⟨(R u27 Z1363 27),Z5318,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2262 108),(R (R Z7036 u119 119) u128 128),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3432⟩,⟨⟨(R Z589 u44 44),Z4618,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1515,Z5471,Z1515,Z1515⟩,⟨Z2430,(R (R Z7401 u16 16) u80 80),Z2430,Z2430⟩,Z3668⟩,⟨⟨(R Z775 u80 80),(R Z4776 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1659,Z6046,Z1659,Z1659⟩,(R Z2829 u56 56),(R Z4018 u8 8)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4292,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5086,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),(R (R (R Z6791 u16 16) u80 80) u119 119),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u118 Z3202 118)⟩,⟨⟨Z380,Z4510,Z380,Z380⟩,⟨(R u91 Z1391 91),Z5352,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2285 37),Z7089,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3495⟩,⟨⟨Z647,Z4654,Z647,Z647⟩,⟨Z1537,Z5596,Z1537,Z1537⟩,⟨Z2537,(R (R Z7439 u16 16) u80 80),Z2537,Z2537⟩,Z3757⟩,⟨⟨Z911,(R Z4802 u8 8),Z911,Z911⟩,⟨Z1762,(R Z6187 u88 88),Z1762,Z1762⟩,(R u121 Z2940 121),Z4078⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4352,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1222 u8 8),Z5138,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2154 108),(R Z6916 u128 128),(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3271⟩,⟨⟨Z472,Z4548,Z472,Z472⟩,⟨(R u91 Z1423 91),Z5388,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,(R (R (R Z7200 u16 16) u80 80) u119 119),Z2348,Z2348⟩,Z3569⟩,⟨⟨Z688,Z4698,Z688,Z688⟩,⟨(R u27 Z1558 27),Z5759,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2642 u116 116) u119 119),(R (R (R Z7482 u16 16) u80 80) u128 128),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,Z3859⟩,⟨⟨Z936,(R Z4827 u8 8),Z936,Z936⟩,⟨(R u104 Z1845 104),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u121 Z2974 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4190,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1029,(R Z4875 u8 8),Z1029,Z1029⟩,⟨(R u101 Z1899 101),(R (R Z6710 u119 119) u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R Z3100 u116 116) u128 128)⟩,⟨⟨Z191,Z4430,Z191,Z191⟩,⟨Z1331,Z5190,Z1331,Z1331⟩,⟨(R u108 Z2250 108),(R Z6972 u88 88),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3373⟩,⟨⟨(R u27 Z518 27),Z4590,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1502,Z5431,Z1502,Z1502⟩,⟨Z2404,(R (R Z7298 u16 16) u80 80),Z2404,Z2404⟩,Z3635⟩,⟨⟨(R Z723 u80 80),(R Z4753 u8 8),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1608,Z5954,Z1608,Z1608⟩,⟨(R u120 (R u118 Z2780 118) 120),(R (R Z7676 u88 88) u119 119),(R u120 (R u118 Z2780 118) 120),(R u120 (R u118 Z2780 118) 120)⟩,(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4256,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1098 21),Z5072,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1997 101),Z6754,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3158⟩,⟨⟨(R Z298 u102 102),Z4470,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1378 91),Z5322,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2266 108),(R Z7056 u88 88),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3439⟩,⟨⟨Z605,Z4626,Z605,Z605⟩,⟨Z1520,Z5480,Z1520,Z1520⟩,⟨Z2434,(R (R (R Z7409 u16 16) u80 80) u119 119),Z2434,Z2434⟩,Z3713⟩,⟨⟨(R u65 Z866 65),(R Z4783 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6066,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2917 57),(R Z4032 u8 8)⟩⟩,⟨⟨⟨Z88,Z4306,Z88,Z88⟩,⟨Z1158,Z5099,Z1158,Z1158⟩,⟨Z2117,Z6800,Z2117,Z2117⟩,Z3211⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4520,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u27 Z1395 27),Z5366,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),(R Z7135 u119 119),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3521⟩,⟨⟨Z665,Z4666,Z665,Z665⟩,⟨Z1541,Z5667,Z1541,Z1541⟩,⟨(R u118 Z2573 118),(R (R Z7447 u16 16) u80 80),(R u118 Z2573 118),(R u118 Z2573 118)⟩,Z3820⟩,⟨⟨Z921,(R Z4806 u8 8),Z921,Z921⟩,⟨Z1787,(R (R Z6236 u16 16) u80 80),Z1787,Z1787⟩,(R u121 Z2945 121),Z4086⟩⟩,⟨⟨⟨Z161,Z4366,Z161,Z161⟩,⟨(R (R Z1226 u8 8) u56 56),Z5146,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2158 108),Z6926,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3280⟩,⟨⟨Z486,Z4556,Z486,Z486⟩,⟨(R u91 Z1427 91),Z5401,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2365,Z7205,Z2365,Z2365⟩,Z3575⟩,⟨⟨(R Z694 u16 16),Z4706,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u27 Z1565 27),Z5772,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2649 52),(R Z7506 u88 88),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3863⟩,⟨⟨(R u91 Z964 91),(R Z4838 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u104 Z1851 104),Z6382,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u121 Z2978 121),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4146,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z977 91),(R Z4852 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z6458 u88 88),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z167 u8 8),Z4390,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5152,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2170,(R (R Z6936 u16 16) u80 80),Z2170,Z2170⟩,Z3331⟩,⟨⟨Z498,Z4566,Z498,Z498⟩,⟨(R u21 Z1455 21),Z5407,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2376 u102 102),(R Z7229 u88 88),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3595⟩,⟨⟨Z705,Z4728,Z705,Z705⟩,⟨(R u91 Z1584 91),Z5780,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2657 52),Z7525,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4220,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z4888 u8 8),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1958,Z6725,Z1958,Z1958⟩,(R u57 Z3118 57)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4444,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1352,Z5219,Z1352,Z1352⟩,⟨(R u108 Z2255 108),Z6983,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3382⟩,⟨⟨(R u91 Z548 91),Z4600,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1507,Z5445,Z1507,Z1507⟩,⟨Z2415,Z7309,Z2415,Z2415⟩,Z3644⟩,⟨⟨Z764,(R Z4759 u8 8),Z764,Z764⟩,⟨(R Z1631 u16 16),Z5974,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u120 (R u118 Z2792 118) 120),(R Z4002 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4274,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1107,Z5077,Z1107,Z1107⟩,⟨(R u104 Z2055 104),(R (R Z6779 u16 16) u80 80),(R u104 Z2055 104),(R u104 Z2055 104)⟩,(R Z3182 u54 54)⟩,⟨⟨Z334,Z4480,Z334,Z334⟩,⟨(R u91 Z1383 91),Z5333,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2271 108),(R (R Z7072 u16 16) u80 80),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3447⟩,⟨⟨Z618,Z4640,Z618,Z618⟩,⟨Z1530,Z5546,Z1530,Z1530⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3724⟩,⟨⟨Z898,(R Z4789 u8 8),Z898,Z898⟩,⟨(R Z1734 u38 38),(R (R Z6110 u16 16) u80 80),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2932 121),(R Z4046 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4324,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u119 119),Z5115,(R (R (R Z1198 u85 85) u88 88) u119 119),(R (R (R Z1198 u85 85) u88 88) u119 119)⟩,⟨(R Z2141 u44 44),(R Z6855 u128 128),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4530,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1400 27),Z5375,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),(R (R Z7188 u16 16) u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3546⟩,⟨⟨Z671,Z4676,Z671,Z671⟩,⟨Z1546,Z5735,Z1546,Z1546⟩,⟨(R u118 Z2586 118),(R (R Z7456 u16 16) u80 80),(R u118 Z2586 118),(R u118 Z2586 118)⟩,Z3825⟩,⟨⟨Z929,(R Z4812 u8 8),Z929,Z929⟩,⟨Z1814,(R (R (R Z6301 u16 16) u80 80) u88 88),Z1814,Z1814⟩,(R u57 Z2950 57),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4162,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 Z999 52),(R Z4858 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1885 37),Z6496,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z184,Z4412,Z184,Z184⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5165,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2197 108),(R (R (R Z6944 u16 16) u80 80) u119 119),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3341⟩,⟨⟨Z506,Z4578,Z506,Z506⟩,⟨(R Z1494 u85 85),Z5415,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2381 u102 102),(R Z7263 u119 119),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3614⟩,⟨⟨Z715,(R Z4735 u8 8),Z715,Z715⟩,⟨(R u91 Z1591 91),Z5797,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2667 52),(R Z7633 u88 88),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4232,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4902 u8 8),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1972 37),(R Z6736 u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4452,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1356,Z5313,Z1356,Z1356⟩,⟨(R u108 Z2259 108),(R Z7000 u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3388⟩,⟨⟨(R u91 Z558 91),Z4612,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1512,Z5462,Z1512,Z1512⟩,⟨Z2424,Z7348,Z2424,Z2424⟩,Z3661⟩,⟨⟨(R Z772 u80 80),(R Z4765 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z6026 u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,Z2821,(R Z4010 u8 8)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4282,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u118 Z1139 118),Z5082,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u57 Z2067 57),(R (R Z6784 u16 16) u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u118 Z3193 118)⟩,⟨⟨Z349,Z4502,Z349,Z349⟩,⟨(R u91 Z1388 91),Z5338,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2275 108),(R (R (R Z7080 u16 16) u80 80) u119 119),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3488⟩,⟨⟨(R Z642 u5 5),Z4648,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1534,Z5574,Z1534,Z1534⟩,⟨(R u121 Z2516 121),(R (R Z7434 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3752⟩,⟨⟨Z906,(R Z4797 u8 8),Z906,Z906⟩,⟨(R Z1759 u102 102),Z6134,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u121 Z2937 121),Z4058⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4332,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1203,Z5127,Z1203,Z1203⟩,⟨(R u108 Z2147 108),Z6895,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3267⟩,⟨⟨Z459,Z4542,Z459,Z459⟩,⟨(R u27 Z1404 27),Z5380,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,(R (R Z7193 u16 16) u80 80),Z2341,Z2341⟩,Z3563⟩,⟨⟨Z679,Z4688,Z679,Z679⟩,⟨Z1551,Z5751,Z1551,Z1551⟩,⟨(R u52 Z2600 52),(R (R (R Z7477 u16 16) u80 80) u119 119),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3841⟩,⟨⟨Z933,(R Z4823 u8 8),Z933,Z933⟩,⟨Z1822,(R (R (R Z6342 u16 16) u80 80) u119 119),Z1822,Z1822⟩,(R u57 Z2955 57),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4182,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z1008 52),(R Z4867 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1896 101),(R Z6598 u128 128),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z3052⟩,⟨⟨Z188,Z4424,Z188,Z188⟩,⟨Z1324,Z5177,Z1324,Z1324⟩,⟨(R u108 Z2203 108),Z6950,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3357⟩,⟨⟨Z510,Z4586,Z510,Z510⟩,⟨(R Z1499 u85 85),Z5421,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2392,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2392,Z2392⟩,Z3620⟩,⟨⟨(R Z719 u80 80),(R Z4750 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u91 Z1598 91),Z5852,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7654 u88 88),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,(R Z3978 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4246,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z5057,Z1095,Z1095⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6748,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z295 u102 102),Z4464,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u27 Z1365 27),Z5319,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2263 108),(R (R Z7038 u16 16) u80 80),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3433⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4620,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1516,Z5472,Z1516,Z1516⟩,⟨Z2431,(R (R Z7402 u16 16) u80 80),Z2431,Z2431⟩,Z3670⟩,⟨⟨Z776,(R Z4777 u8 8),Z776,Z776⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6054 u88 88),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2830 u56 56),(R Z4022 u8 8)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4296,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,Z5087,Z1148,Z1148⟩,⟨(R u121 Z2106 121),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3203⟩,⟨⟨(R u104 Z383 104),Z4514,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u91 Z1392 91),Z5353,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),(R Z7108 u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3512⟩,⟨⟨Z648,Z4656,Z648,Z648⟩,⟨Z1538,Z5606,Z1538,Z1538⟩,⟨Z2541,(R (R (R Z7442 u16 16) u80 80) u119 119),Z2541,Z2541⟩,Z3763⟩,⟨⟨Z913,(R Z4803 u8 8),Z913,Z913⟩,⟨(R Z1763 u102 102),(R Z6188 u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2941 121),Z4080⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4358,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1223 u56 56),Z5141,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u108 Z2155 108),(R (R Z6917 u16 16) u80 80),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3274⟩,⟨⟨Z475,Z4550,Z475,Z475⟩,⟨(R u91 Z1424 91),Z5397,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2351 u38 38),(R (R (R Z7201 u16 16) u80 80) u128 128),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3570⟩,⟨⟨Z689,Z4700,Z689,Z689⟩,⟨(R u27 Z1559 27),Z5760,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2644 u116 116),(R (R (R (R Z7488 u16 16) u80 80) u119 119) u128 128),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3860⟩,⟨⟨(R u27 Z941 27),(R Z4833 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1846 108),(R Z6354 u88 88),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2975 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4202,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1036 u88 88),(R Z4876 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1901 101),(R (R Z6712 u119 119) u128 128),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3105⟩,⟨⟨Z192,Z4432,Z192,Z192⟩,⟨Z1344,Z5191,Z1344,Z1344⟩,⟨(R u108 Z2251 108),(R Z6973 u88 88),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3375⟩,⟨⟨(R u27 Z522 27),Z4592,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1503,Z5432,Z1503,Z1503⟩,⟨Z2406,(R (R Z7301 u16 16) u80 80),Z2406,Z2406⟩,Z3637⟩,⟨⟨Z724,(R Z4754 u8 8),Z724,Z724⟩,⟨Z1621,Z5958,Z1621,Z1621⟩,⟨(R u120 (R u118 Z2781 118) 120),Z7688,(R u120 (R u118 Z2781 118) 120),(R u120 (R u118 Z2781 118) 120)⟩,(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4262,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1100 21),Z5073,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1999 101),Z6755,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z3161⟩,⟨⟨Z300,Z4472,Z300,Z300⟩,⟨(R u91 Z1379 91),Z5324,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2267 108),(R Z7066 u119 119),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3441⟩,⟨⟨(R u108 Z606 108),Z4628,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1521,Z5485,Z1521,Z1521⟩,⟨Z2435,(R (R (R Z7410 u16 16) u80 80) u128 128),Z2435,Z2435⟩,Z3716⟩,⟨⟨(R Z878 u85 85),(R Z4784 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6078,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2924 57),(R Z4038 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4308,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1164 21),Z5100,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2135,(R Z6805 u128 128),Z2135,Z2135⟩,Z3219⟩,⟨⟨Z406,Z4522,Z406,Z406⟩,⟨(R u27 Z1396 27),Z5367,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),(R Z7161 u119 119),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3522⟩,⟨⟨Z666,Z4668,Z666,Z666⟩,⟨Z1542,Z5671,Z1542,Z1542⟩,⟨(R u118 Z2574 118),(R (R Z7448 u16 16) u80 80),(R u118 Z2574 118),(R u118 Z2574 118)⟩,Z3821⟩,⟨⟨Z922,(R Z4807 u8 8),Z922,Z922⟩,⟨Z1788,(R Z6248 u88 88),Z1788,Z1788⟩,Z2946,Z4088⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4378,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5147,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2159 108),Z6927,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3283⟩,⟨⟨Z488,Z4558,Z488,Z488⟩,⟨(R u91 Z1428 91),Z5402,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2367,Z7209,Z2367,Z2367⟩,Z3578⟩,⟨⟨(R Z695 u16 16),Z4708,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u27 Z1566 27),Z5773,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2650 52),Z7512,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3864⟩,⟨⟨(R u91 Z967 91),(R Z4842 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1853 108),(R Z6394 u119 119),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2979 121),Z4130⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23569 ok23569)
